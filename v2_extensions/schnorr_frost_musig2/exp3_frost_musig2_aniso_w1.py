#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Cephe 3C — Gerçek 256-Bit FROST (2-of-3 & 3-of-5, RFC 9591) ve MuSig2 (BIP-327)
Eşik / Çok-Taraflı İmza Kısmi-Nonce (`s_i` Pay Kurtarma & Tam Grup Anahtarı Lagrange İnşası)
Canlı `Aniso-W1` + 8-Çekirdek C11 BDD Saldırı Suiti

Kritik Protokol Keşfi (FROST / MuSig2 vs Tek-İmzacı BIP-340):
  Tek-imzacı BIP-340 Schnorr'da `even-y` negasyonu (eps in {+1,-1}) gizli olduğu için
  recentering kaybı (~2.5 bit/imza -> ~6.4x havuz büyümesi) oluşurken,
  FROST (RFC 9591) ve MuSig2 (BIP-327) protokollerinde grup taahhüdü
    R = sum_j (D_j + rho_j * E_j)
  AĞDA %100 KAMUSALDIR! Dolayısıyla BIP-340 `even-y` negasyon biti eps = (-1 if odd(R.y) else +1)
  her gözlemci tarafından BİLİNİR ve `Aniso-W1` TAM İŞARETLİ GÜCÜYLE (sıfır `even-y` kaybıyla!)
  doğrudan ağdaki kamusal kısmi imzalardan (`z_i`) tek tek imzacı paylarını (`s_i`) kurtarır!

Yürütülen Canlı 256-Bit Deneyler (%100 assert s_i*G == Y_i ve s_group*G == Y_group):
  1) FROST 2-of-3 (2.0-Bit, N_pool=624) — 2 bağımsız grup (4 sızdıran imzacı + 2 TAM GRUP ANAHTARI!)
     * İmzacı 3: %100 sabit-zamanlı (0 bit sızıntı).
     * İmzacı 1 ve 2: kısmi imzaları `z_1, z_2` üzerinden bağımsız kurtarılır,
       ardından Lagrange interpolasyonuyla `s_group = 2*s_1 - s_2 (mod n)` TAM KURTARILIR!
  2) FROST 2-of-3 (1.5-Bit, N_pool=566) — 2 bağımsız grup (4 sızdıran imzacı + 2 TAM GRUP ANAHTARI!)
  3) FROST 3-of-5 (2.0-Bit, N_pool=624) — 1 tam 3-of-5 grubu (İmzacı 4 & 5 %100 güvenli;
     İmzacı 1, 2, 3 bağımsız kurtarılır + 3-noktalı Lagrange ile TAM 3-of-5 GRUP ANAHTARI!)
  4) MuSig2 (BIP-327) 2-of-2 (2.0-Bit N=624 ve 1.5-Bit N=566) — 2 tam grup (4 anahtar + 2 P_agg!)

Çalıştırma:
  "/Users/roottoor/.local/bin/sage" -python exp3_frost_musig2_aniso_w1.py
"""

from __future__ import annotations

import ctypes
import hashlib
import json
import math
import multiprocessing as mp
import random
import struct
import sys
import time
from pathlib import Path

from fpylll import BKZ, GSO, IntegerMatrix, LLL
from fpylll.algorithms.bkz2 import BKZReduction

WALL1_DIR = Path(__file__).resolve().parents[2] / "final_walls_lab" / "wall1_2bit_secp256k1_xpub_floor"
sys.path.insert(0, str(WALL1_DIR))

from run_25bit_and_2bit_floor import (  # noqa: E402
    BRIDGE_PATH,
    Secp256k1Curve,
    run_c11_bdd_check,
    sector_annulus_stats,
)

OUT_DIR = Path(__file__).resolve().parent
OUT_JSON = OUT_DIR / "exp3_frost_musig2_results.json"

CURVE_GLOBAL: Secp256k1Curve | None = None
LIB_GLOBAL = None


# ============================================================================
# 1. Gerçek FROST (RFC 9591) & MuSig2 (BIP-327) Primitifleri
# ============================================================================

def hash_mod_n(tag: bytes, data: bytes, n: int) -> int:
    th = hashlib.sha256(tag).digest()
    return int.from_bytes(hashlib.sha256(th + th + data).digest(), "big") % n


def lagrange_coeff(i: int, quorum: list[int], n: int) -> int:
    num = 1
    den = 1
    for j in quorum:
        if j == i:
            continue
        num = (num * j) % n
        den = (den * (j - i)) % n
    return (num * pow(den, -1, n)) % n


def frost_keygen(curve: Secp256k1Curve, t: int, n_part: int, tag: str):
    """Gerçek Shamir / Feldman VSS (t-of-n) + BIP-340 even-y grup anahtarı."""
    coeffs = []
    for k in range(t):
        c_k = int.from_bytes(hashlib.sha256(f"frost-poly-{tag}-{k}".encode()).digest(), "big") % (curve.n - 1) + 1
        coeffs.append(c_k)
    s_group = coeffs[0]
    Y_group = curve.mul_G(s_group)
    if Y_group[1] & 1:
        coeffs[0] = (curve.n - coeffs[0]) % curve.n
        s_group = coeffs[0]
        Y_group = (Y_group[0], curve.p - Y_group[1])
    assert (Y_group[1] & 1) == 0 and curve.verify_key(s_group, Y_group)

    shares = {}
    pub_shares = {}
    for i in range(1, n_part + 1):
        val = 0
        xp = 1
        for c_k in coeffs:
            val = (val + c_k * xp) % curve.n
            xp = (xp * i) % curve.n
        shares[i] = val
        pub_shares[i] = curve.mul_G(val)
        assert curve.verify_key(val, pub_shares[i])

    # Lagrange doğrulaması
    q_chk = list(range(1, t + 1))
    rec_chk = sum(lagrange_coeff(i, q_chk, curve.n) * shares[i] for i in q_chk) % curve.n
    assert rec_chk == s_group
    return s_group, Y_group, shares, pub_shares


def simulate_frost_sessions(
    curve: Secp256k1Curve,
    Y_group,
    shares: dict[int, int],
    pub_shares: dict[int, tuple[int, int]],
    quorum: list[int],
    leaking_signers: list[int],
    N_rounds: int,
    seed: int,
):
    """
    Gerçek N_rounds FROST oturumu yürütür (RFC 9591):
      - Her oturumda tüm quorum imzacıları (d_j, e_j) nonce çifti üretir,
        (D_j, E_j) taahhütlerini yayınlar, gerçek SHA-256 rho_j bağlayıcı faktörleri,
        gerçek kamusal grup taahhüdü R = sum(D_j + rho_j*E_j), kamusal BIP-340 even-y
        negasyon biti eps, gerçek challenge c ve kamusal kısmi imzalar z_j üretilir!
      - İlk 3 oturumda hem tekil kısmi imzalar (`z_j*G == ...`) hem de birleştirilmiş
        grup imzası (`z*G == R_even + c*Y_group`) %100 doğrulanır!
      - Yalnızca `leaking_signers` içindeki imzacılar efektif nonce k_i = d_i + rho_i*e_i
        üzerinden GLV `(bn, s1_raw, s2_raw)` sızdırır; diğer tüm imzacılar 0 bit sızdırır!
    """
    rng = random.Random(int(seed))
    lams = {i: lagrange_coeff(i, quorum, curve.n) for i in quorum}
    # Her sızdıran imzacı için toplanan kamusal kısmi imza + yan-kanal kayıtları
    records: dict[int, list] = {i: [] for i in leaking_signers}

    # Not: Performans için d_j*G, e_j*G işlemlerini 2-adım pencere / doğrudan mul_G ile yürütüyoruz.
    # N_rounds <= 624, |quorum| <= 3 => ~1800-3600 mul_G (~1.5-3.0s).
    for r_idx in range(N_rounds):
        msg32 = hashlib.sha256(f"frost-msg-{seed}-{r_idx}".encode()).digest()
        d_n = {}
        e_n = {}
        D_pt = {}
        E_pt = {}
        bind_blob = bytearray()
        for j in quorum:
            dj = rng.randrange(1, curve.n)
            ej = rng.randrange(1, curve.n)
            d_n[j], e_n[j] = dj, ej
            Dj = curve.mul_G(dj)
            Ej = curve.mul_G(ej)
            D_pt[j], E_pt[j] = Dj, Ej
            bind_blob += struct.pack(">I", j) + curve.ser_compressed(Dj) + curve.ser_compressed(Ej)

        rho = {}
        R_grp = None
        for j in quorum:
            rho[j] = hash_mod_n(b"FROST-secp256k1-SHA256-v1/rho", struct.pack(">I", j) + msg32 + bytes(bind_blob), curve.n)
            # Hızlı efektif nokta: (d_j + rho_j * e_j) * G == D_j + rho_j * E_j
            kj_raw = (d_n[j] + rho[j] * e_n[j]) % curve.n
            Rj_eff = curve.mul_G(kj_raw)
            if r_idx < 2:
                # Cebirsel özdeşlik doğrulaması: (d_j + rho_j*e_j)*G == D_j + rho_j*E_j
                assert Rj_eff == curve.ec_add(D_pt[j], curve.mul_point(rho[j], E_pt[j]))
            R_grp = Rj_eff if R_grp is None else curve.ec_add(R_grp, Rj_eff)

        assert R_grp is not None
        # Kamusal BIP-340 even-y paritesi!
        flipped = bool(R_grp[1] & 1)
        R_even = (R_grp[0], curve.p - R_grp[1]) if flipped else R_grp
        eps = -1 if flipped else 1

        c = hash_mod_n(
            b"BIP0340/challenge",
            int(R_even[0]).to_bytes(32, "big") + int(Y_group[0]).to_bytes(32, "big") + msg32,
            curve.n,
        )

        z_part = {}
        for j in quorum:
            kj_raw = (d_n[j] + rho[j] * e_n[j]) % curve.n
            kj = (curve.n - kj_raw) % curve.n if flipped else kj_raw
            zj = (kj + lams[j] * c * shares[j]) % curve.n
            z_part[j] = zj

            if r_idx < 2:
                # Kamusal kısmi imza doğrulaması!
                Rj_eff = curve.mul_G(kj)
                lhs = curve.mul_G(zj)
                rhs = curve.ec_add(Rj_eff, curve.mul_point((lams[j] * c) % curve.n, pub_shares[j]))
                assert lhs == rhs, "FROST partial signature verification failed!"

            if j in records:
                # Yan-kanal: signer j'nin kj_raw GLV ayrışımı (bn, s1_raw, s2_raw)
                r1, r2 = curve.split_libsecp256k1(kj_raw)
                nm = r1 * r1 - r1 * r2 + r2 * r2
                bn = nm.bit_length()
                s1_raw = 1 if r1 >= 0 else -1
                s2_raw = 1 if r2 >= 0 else -1
                # Kamusal even-y paritesi eps bilindiği için efektif işaretler %100 kesin!
                s1_eff = eps * s1_raw
                s2_eff = eps * s2_raw
                # HNP denklemi: k_j = z_j + (-lam_j * c mod n) * s_j (mod n)
                u = zj
                a = (curve.n - (lams[j] * c) % curve.n) % curve.n
                records[j].append((nm, bn, s1_eff, s2_eff, u, a))

        if r_idx < 2:
            # Birleştirilmiş tam grup imzası doğrulaması!
            z_agg = sum(z_part[j] for j in quorum) % curve.n
            assert curve.mul_G(z_agg) == curve.ec_add(R_even, curve.mul_point(c, Y_group)), "FROST group sig verify failed!"

    return records


def simulate_musig2_sessions(
    curve: Secp256k1Curve,
    n_signers: int,
    N_rounds: int,
    tag: str,
    seed: int,
):
    """Gerçek MuSig2 (BIP-327) n-of-n anahtar birleştirme ve N_rounds oturum simülasyonu."""
    d_list = {}
    P_list = {}
    for i in range(1, n_signers + 1):
        di = int.from_bytes(hashlib.sha256(f"musig2-sk-{tag}-{i}".encode()).digest(), "big") % (curve.n - 1) + 1
        d_list[i] = di
        P_list[i] = curve.mul_G(di)
        assert curve.verify_key(di, P_list[i])

    L_bytes = b"".join(curve.ser_compressed(P_list[i]) for i in range(1, n_signers + 1))
    L_hash = hashlib.sha256(hashlib.sha256(b"KeyAgg list").digest() * 2 + L_bytes).digest()
    a_coef = {}
    P_agg = None
    d_agg = 0
    for i in range(1, n_signers + 1):
        ai = hash_mod_n(b"KeyAgg coefficient", L_hash + curve.ser_compressed(P_list[i]), curve.n)
        a_coef[i] = ai
        d_agg = (d_agg + ai * d_list[i]) % curve.n
        term = curve.mul_point(ai, P_list[i])
        P_agg = term if P_agg is None else curve.ec_add(P_agg, term)

    # BIP-340 even-y on P_agg (if odd, negate all a_coef effectively -> flip g_parity)
    g_neg = bool(P_agg[1] & 1)
    if g_neg:
        P_agg = (P_agg[0], curve.p - P_agg[1])
        d_agg = (curve.n - d_agg) % curve.n
        a_coef = {i: (curve.n - a_coef[i]) % curve.n for i in a_coef}
    assert (P_agg[1] & 1) == 0 and curve.verify_key(d_agg, P_agg)

    rng = random.Random(int(seed))
    records = {i: [] for i in range(1, n_signers + 1)}

    for r_idx in range(N_rounds):
        msg32 = hashlib.sha256(f"musig2-msg-{seed}-{r_idx}".encode()).digest()
        r1_n, r2_n = {}, {}
        R1_agg, R2_agg = None, None
        for i in range(1, n_signers + 1):
            r1i = rng.randrange(1, curve.n)
            r2i = rng.randrange(1, curve.n)
            r1_n[i], r2_n[i] = r1i, r2i
            R1i = curve.mul_G(r1i)
            R2i = curve.mul_G(r2i)
            R1_agg = R1i if R1_agg is None else curve.ec_add(R1_agg, R1i)
            R2_agg = R2i if R2_agg is None else curve.ec_add(R2_agg, R2i)

        b_coef = hash_mod_n(
            b"MuSig/noncecoef",
            curve.ser_compressed(R1_agg) + curve.ser_compressed(R2_agg) + int(P_agg[0]).to_bytes(32, "big") + msg32,
            curve.n,
        )
        R_grp = curve.ec_add(R1_agg, curve.mul_point(b_coef, R2_agg))
        flipped = bool(R_grp[1] & 1)
        R_even = (R_grp[0], curve.p - R_grp[1]) if flipped else R_grp
        eps = -1 if flipped else 1

        c = hash_mod_n(
            b"BIP0340/challenge",
            int(R_even[0]).to_bytes(32, "big") + int(P_agg[0]).to_bytes(32, "big") + msg32,
            curve.n,
        )

        s_parts = {}
        for i in range(1, n_signers + 1):
            ki_raw = (r1_n[i] + b_coef * r2_n[i]) % curve.n
            ki = (curve.n - ki_raw) % curve.n if flipped else ki_raw
            si = (ki + c * a_coef[i] * d_list[i]) % curve.n
            s_parts[i] = si

            r1v, r2v = curve.split_libsecp256k1(ki_raw)
            nm = r1v * r1v - r1v * r2v + r2v * r2v
            bn = nm.bit_length()
            s1_eff = eps * (1 if r1v >= 0 else -1)
            s2_eff = eps * (1 if r2v >= 0 else -1)
            u = si
            a = (curve.n - (c * a_coef[i]) % curve.n) % curve.n
            records[i].append((nm, bn, s1_eff, s2_eff, u, a))

        if r_idx < 2:
            s_agg = sum(s_parts.values()) % curve.n
            assert curve.mul_G(s_agg) == curve.ec_add(R_even, curve.mul_point(c, P_agg)), "MuSig2 verify failed!"

    return d_agg, P_agg, d_list, P_list, a_coef, records


# ============================================================================
# 2. Aniso-W1 + Progressive BKZ + 8c C11 BDD Pay Kurtarma Motoru
# ============================================================================

def solve_share_aniso_w1(
    curve: Secp256k1Curve, lib, Y_target, recs: list, b_limb: float, M_pool: int, M_use: int,
    bks, check_from_bs: int, r_tail_mid: int, r_tail_max: int, nodes_mid: int, nodes_max: int, n_threads: int,
):
    recs_sorted = sorted(recs, key=lambda x: x[0])[:M_pool]
    sig_d = float(curve.n) / math.sqrt(12.0)
    log2_sig_d = math.log2(sig_d)
    T_cut = (math.sqrt(3.0) / (2.0 * math.pi)) * float(curve.n) / (2.0 ** (2.0 * float(b_limb)))

    items = []
    for _nm, bn, s1, s2, u, a in recs_sorted:
        same = (s1 == s2)
        lo = float(1 << (bn - 1))
        hi = min(float(1 << bn), T_cut * 1.02)
        if hi <= lo:
            hi = float(1 << bn)
        mu_par, sig_par, sig_perp = sector_annulus_stats(lo, hi, same)
        if same:
            mu1 = int(round(s1 * mu_par))
            mu2 = mu1
            W1 = max(1, int(round(sig_d / (2.0 * sig_par))))
            W2 = max(1, int(round(sig_d * math.sqrt(3.0) / (2.0 * sig_perp))))
        else:
            mu1 = int(round(s1 * mu_par / math.sqrt(3.0)))
            mu2 = -mu1
            W1 = max(1, int(round(sig_d / (2.0 * sig_perp))))
            W2 = max(1, int(round(sig_d * math.sqrt(3.0) / (2.0 * sig_par))))
        u_eff = (u - (mu1 + mu2 * curve.lam)) % curve.n
        gain = math.log2((math.sqrt(3.0) / 2.0) * float(curve.n) / (sig_par * sig_perp))
        items.append((gain, u_eff, a, W1, W2))

    items.sort(key=lambda x: -x[0])
    sub = items[: min(M_use, len(items))]
    M = len(sub)
    D = 2 * M + 1
    avg_gain = sum(x[0] for x in sub) / M

    B0 = IntegerMatrix(D, D)
    t_vec = [0] * D
    for i, (_g, u_eff, a, W1, W2) in enumerate(sub):
        mv = lambda x, y, W1=W1, W2=W2: (int(W1 * (x + y)), int(W2 * (x - y)))
        B2 = IntegerMatrix(2, 2)
        B2[0, 0], B2[0, 1] = mv(curve.a1, curve.b1)
        B2[1, 0], B2[1, 1] = mv(curve.a2, curve.b2)
        LLL.reduction(B2)
        B0[2 * i, i], B0[2 * i, M + i] = B2[0, 0], B2[0, 1]
        B0[2 * i + 1, i], B0[2 * i + 1, M + i] = B2[1, 0], B2[1, 1]
        a1v, a2v = curve.split_voronoi_hex(a)
        u1v, u2v = curve.split_voronoi_hex((u_eff + a * curve.half_n) % curve.n)
        B0[2 * M, i], B0[2 * M, M + i] = mv(a1v, a2v)
        t_vec[i], t_vec[M + i] = mv(u1v, u2v)
    B0[2 * M, 2 * M] = 1

    t0 = time.perf_counter()
    LLL.reduction(B0)
    G = GSO.Mat(B0, float_type="dpe")
    G.update_gso()
    bkz = BKZReduction(G)

    c11_ms_tot = 0.0
    tot_nodes = 0
    tot_ec = 0
    last_rD1 = None

    for idx_b, (bs, ml) in enumerate(bks):
        bkz(BKZ.Param(block_size=int(bs), strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT, max_loops=int(ml)))
        G.update_gso()
        last_rD1 = round(0.5 * math.log2(float(G.get_r(D - 1, D - 1))) - log2_sig_d, 3)
        if int(bs) < int(check_from_bs):
            continue
        is_last = (idx_b == len(bks) - 1)
        cur_rt = r_tail_max if is_last else r_tail_mid
        cur_mn = nodes_max if is_last else nodes_mid
        ok, s_rec, st = run_c11_bdd_check(curve, lib, B0, t_vec, M, D, Y_target, cur_rt, cur_mn, n_threads)
        c11_ms_tot += st["c11_ms"]
        tot_nodes += st["nodes"]
        tot_ec += st["ec_checks"]
        if ok:
            assert curve.verify_key(s_rec, Y_target)
            return {
                "recovered": True,
                "s_rec": s_rec,
                "method": f"BKZ-{bs}+C11(code={st['code']},th={n_threads})",
                "bkz_hit": int(bs),
                "time_s": round(time.perf_counter() - t0, 2),
                "c11_ms": round(c11_ms_tot, 2),
                "c11_nodes": tot_nodes,
                "c11_ec_checks": tot_ec,
                "r_D1_bits": last_rD1,
                "avg_gain_bits": round(avg_gain, 3),
                "M_use": M,
                "D": D,
            }

    return {
        "recovered": False,
        "s_rec": 0,
        "method": f"FAIL@{bks[-1][0]}+r{r_tail_max}",
        "bkz_hit": None,
        "time_s": round(time.perf_counter() - t0, 2),
        "c11_ms": round(c11_ms_tot, 2),
        "c11_nodes": tot_nodes,
        "c11_ec_checks": tot_ec,
        "r_D1_bits": last_rD1,
        "avg_gain_bits": round(avg_gain, 3),
        "M_use": M,
        "D": D,
    }


def _init_worker():
    global LIB_GLOBAL
    LIB_GLOBAL = ctypes.CDLL(str(BRIDGE_PATH))


def _solve_share_worker(args):
    (label, signer_id, Y_target, s_true, recs, b_limb, M_pool, M_use, bks, n_threads) = args
    curve = CURVE_GLOBAL
    lib = LIB_GLOBAL
    res = solve_share_aniso_w1(
        curve, lib, Y_target, recs, b_limb, M_pool, M_use,
        bks, 34, 32, 40, 12_000_000, 32_000_000, n_threads,
    )
    if res["recovered"]:
        assert res["s_rec"] == s_true and curve.verify_key(res["s_rec"], Y_target), "SHARE KEY ASSERT FAILED!"
    print(
        f"    [{label:<24s} | İmzacı {signer_id}] "
        f"{'PAY KIRILDI' if res['recovered'] else 'DUVAR      '} | {res['method']:<26s} | "
        f"t={res['time_s']:6.2f}s (C11={res['c11_ms']:6.1f}ms, ec={res['c11_ec_checks']}) | "
        f"avg_g={res['avg_gain_bits']:.3f} rD1={res['r_D1_bits']:+.3f}",
        flush=True,
    )
    return signer_id, res


def main():
    global CURVE_GLOBAL
    t_all = time.perf_counter()
    print("=" * 116)
    print("CEPHE 3C — GERÇEK 256-BİT FROST (2-of-3 & 3-of-5) VE MuSig2 (BIP-327) CANLI PAY & GRUP ANAHTARI KURTARMA")
    print("=" * 116, flush=True)

    curve = Secp256k1Curve()
    CURVE_GLOBAL = curve
    bks_std = ((16, 4), (24, 5), (34, 5), (42, 5), (48, 5))

    ctx = mp.get_context("fork")
    all_groups = []

    # ------------------------------------------------------------------
    # 1) FROST 2-of-3 @ 2.0-Bit (N_pool=624, M_pool=156, M_use=88) — 2 grup
    # 2) FROST 2-of-3 @ 1.5-Bit (N_pool=566, M_pool=200, M_use=92) — 2 grup
    # 3) FROST 3-of-5 @ 2.0-Bit (N_pool=624, M_pool=156, M_use=88) — 1 tam grup
    # ------------------------------------------------------------------
    frost_specs = [
        ("FROST_2of3_2.0b_G0", 2, 3, [1, 2],    [1, 2],    1.00, 156, 624, 88, 959120),
        ("FROST_2of3_2.0b_G1", 2, 3, [1, 2],    [1, 2],    1.00, 156, 624, 88, 959121),
        ("FROST_2of3_1.5b_G0", 2, 3, [1, 2],    [1, 2],    0.75, 200, 566, 92, 959115),
        ("FROST_2of3_1.5b_G1", 2, 3, [1, 2],    [1, 2],    0.75, 200, 566, 92, 959116),
        ("FROST_3of5_2.0b_G0", 3, 5, [1, 2, 3], [1, 2, 3], 1.00, 156, 624, 88, 959135),
    ]

    with ctx.Pool(3, initializer=_init_worker) as pool:
        for label, t_thr, n_part, quorum, leakers, b_limb, M_pool, N_rounds, M_use, seed in frost_specs:
            print(
                f"\n▶ [{label}] {t_thr}-of-{n_part} FROST | b={2*b_limb:.2f}b | N_rounds={N_rounds} | "
                f"quorum={quorum} (Güvenli imzacılar: {[i for i in range(1, n_part+1) if i not in leakers]})",
                flush=True,
            )
            t_sim = time.perf_counter()
            s_group, Y_group, shares, pub_shares = frost_keygen(curve, t_thr, n_part, label)
            recs_by_signer = simulate_frost_sessions(curve, Y_group, shares, pub_shares, quorum, leakers, N_rounds, seed)
            sim_s = round(time.perf_counter() - t_sim, 2)

            jobs = [
                (label, sid, pub_shares[sid], shares[sid], recs_by_signer[sid], b_limb, M_pool, M_use, bks_std, 2)
                for sid in leakers
            ]
            t_atk = time.perf_counter()
            solved = pool.map(_solve_share_worker, jobs)
            atk_wall_s = round(time.perf_counter() - t_atk, 2)

            rec_shares = {}
            share_reports = []
            for sid, r in solved:
                if r["recovered"]:
                    rec_shares[sid] = r["s_rec"]
                share_reports.append({
                    "signer_id": sid,
                    "s_prefix": hex(shares[sid])[:14],
                    "verified_100pct": bool(r["recovered"]),
                    **{k: v for k, v in r.items() if k != "s_rec"},
                })

            group_recovered = False
            if len(rec_shares) >= t_thr:
                q_rec = sorted(rec_shares.keys())[:t_thr]
                s_group_rec = sum(lagrange_coeff(i, q_rec, curve.n) * rec_shares[i] for i in q_rec) % curve.n
                assert s_group_rec == s_group and curve.verify_key(s_group_rec, Y_group), "GROUP KEY LAGRANGE ASSERT FAILED!"
                group_recovered = True
                print(
                    f"    ✅ LAGRANGE TAM GRUP ANAHTARI KURTARILDI! s_group={hex(s_group_rec)[:14]}... "
                    f"(assert s_group*G == Y_group DOĞRULANDI! sim={sim_s}s, atk_wall={atk_wall_s}s)",
                    flush=True,
                )

            all_groups.append({
                "protocol": f"FROST-{t_thr}-of-{n_part}",
                "label": label,
                "threshold": t_thr,
                "participants": n_part,
                "b_limb": b_limb,
                "b_total": round(2.0 * b_limb, 2),
                "M_pool": M_pool,
                "N_rounds": N_rounds,
                "M_use": M_use,
                "sim_time_s": sim_s,
                "attack_wall_s": atk_wall_s,
                "shares_recovered": len(rec_shares),
                "shares_total_targeted": len(leakers),
                "group_key_recovered_100pct": group_recovered,
                "group_key_prefix": hex(s_group)[:14],
                "share_details": share_reports,
            })

        # ------------------------------------------------------------------
        # 4) MuSig2 (BIP-327) 2-of-2 @ 2.0-Bit (N=624) ve 1.5-Bit (N=566)
        # ------------------------------------------------------------------
        musig_specs = [
            ("MuSig2_2of2_2.0b_G0", 2, 1.00, 156, 624, 88, 327200),
            ("MuSig2_2of2_1.5b_G0", 2, 0.75, 200, 566, 92, 327150),
        ]
        for label, n_sig, b_limb, M_pool, N_rounds, M_use, seed in musig_specs:
            print(f"\n▶ [{label}] {n_sig}-of-{n_sig} MuSig2 (BIP-327) | b={2*b_limb:.2f}b | N_rounds={N_rounds}", flush=True)
            t_sim = time.perf_counter()
            d_agg, P_agg, d_list, P_list, a_coef, recs_m = simulate_musig2_sessions(curve, n_sig, N_rounds, label, seed)
            sim_s = round(time.perf_counter() - t_sim, 2)

            jobs = [
                (label, sid, P_list[sid], d_list[sid], recs_m[sid], b_limb, M_pool, M_use, bks_std, 2)
                for sid in range(1, n_sig + 1)
            ]
            t_atk = time.perf_counter()
            solved = pool.map(_solve_share_worker, jobs)
            atk_wall_s = round(time.perf_counter() - t_atk, 2)

            rec_d = {}
            share_reports = []
            for sid, r in solved:
                if r["recovered"]:
                    rec_d[sid] = r["s_rec"]
                share_reports.append({
                    "signer_id": sid,
                    "d_prefix": hex(d_list[sid])[:14],
                    "verified_100pct": bool(r["recovered"]),
                    **{k: v for k, v in r.items() if k != "s_rec"},
                })

            agg_recovered = False
            if len(rec_d) == n_sig:
                d_agg_rec = sum(a_coef[i] * rec_d[i] for i in range(1, n_sig + 1)) % curve.n
                assert d_agg_rec == d_agg and curve.verify_key(d_agg_rec, P_agg), "MUSIG2 AGG KEY ASSERT FAILED!"
                agg_recovered = True
                print(
                    f"    ✅ MuSig2 TAM BİRLEŞİK ANAHTAR KURTARILDI! d_agg={hex(d_agg_rec)[:14]}... "
                    f"(assert d_agg*G == P_agg DOĞRULANDI! sim={sim_s}s, atk_wall={atk_wall_s}s)",
                    flush=True,
                )

            all_groups.append({
                "protocol": f"MuSig2-{n_sig}-of-{n_sig}",
                "label": label,
                "threshold": n_sig,
                "participants": n_sig,
                "b_limb": b_limb,
                "b_total": round(2.0 * b_limb, 2),
                "M_pool": M_pool,
                "N_rounds": N_rounds,
                "M_use": M_use,
                "sim_time_s": sim_s,
                "attack_wall_s": atk_wall_s,
                "shares_recovered": len(rec_d),
                "shares_total_targeted": n_sig,
                "group_key_recovered_100pct": agg_recovered,
                "group_key_prefix": hex(d_agg)[:14],
                "share_details": share_reports,
            })

    print("\n" + "=" * 116)
    print("CEPHE 3C ÖZET TABLOSU — FROST (2-of-3, 3-of-5) & MuSig2 (BIP-327) CANLI 256-BİT KURTARMA")
    print("=" * 116)
    print(f"  {'Grup':<22s} | {'Protokol':<14s} | {'b_tot':>5s} | {'N_rnd':>5s} | {'Pay':>5s} | {'Grup Anahtarı':>14s} | {'Saldırı Duvar':>13s}")
    print("  " + "-" * 96)
    for g in all_groups:
        print(
            f"  {g['label']:<22s} | {g['protocol']:<14s} | {g['b_total']:4.2f}b | {g['N_rounds']:5d} | "
            f"{g['shares_recovered']}/{g['shares_total_targeted']:<3d} | "
            f"{'100% KURTARILDI' if g['group_key_recovered_100pct'] else 'BAŞARISIZ     ':>14s} | "
            f"{g['attack_wall_s']:11.2f} s"
        )

    total_wall = round(time.perf_counter() - t_all, 2)
    payload = {
        "experiment": "exp3_frost_musig2_aniso_w1",
        "wall_time_s": total_wall,
        "groups": all_groups,
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2, ensure_ascii=False))
    print(f"\nTamamlandı ({total_wall:.2f}s). Çıktı: {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
