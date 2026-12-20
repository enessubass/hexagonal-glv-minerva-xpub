#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Cephe 3B — Gerçek 256-Bit BIP-340 Schnorr (`even-y` Negasyonu!)
Üzerinde Aniso-W1 Teoremi, Kovaryans Analizi ve Canlı 256-Bit Kırılım Suiti

Teorem (BIP-340 `even-y` Altında `Aniso-W1` İnvariantlığı ve Kovaryans Ayrışımı):
  BIP-340 standardında R = k'*G noktasının y-koordinatı tek ise k = -k' (mod n)
  alınır ve s = k + e*d (mod n) (gerçek tagged_hash("BIP0340/challenge", ...)) üretilir.
  GLV ayrışımı (r1', r2') -> (-r1', -r2') altında:
    (i)  Eisenstein normu `bn` ve sektör sınıfı `same_sign = (s1 == s2)` (%100 DEĞİŞMEZ, 0 bit kayıp!).
    (ii) Ortak işaret eps in {+1, -1} rastgele takla attığı için radyal ortalama mu_par -> 0 olur
         (recentering kaybı: 120° sektörde -2.30 bit/imza, 60° sektörde -3.24 bit/imza).
    (iii)Buna karşın eksenler hala korelasyonsuzdur ve ANİZOTROPİ YÖN DEĞİŞTİREREK SÜRER:
         - 120° sektör: sigma_par / sigma_perp = 1.55x (+0.135 bit/imza bedava kazanç)
         -  60° sektör (çift-koni / papyon!): sigma_par / sigma_perp = 3.25x (+0.831 bit/imza!!)
         - Top-M_use kazanç sıralaması 60° papyon imzalarını otomatik seçer (~%45-50 oranında!),
           Iso-Sym'e göre canlıda ~+0.40 bit/imza bedava determinant kazancı sağlar!

Canlı 256-Bit BIP-340 Deneyleri (%100 assert d_found == d_true and d_found * G == P_pub):
  1) 3.0-Bit BIP-340 Kör `Aniso-W1-Sym` (N_pool=4000, M_pool=500,  M_use=88) — 4 anahtar
  2) 2.0-Bit BIP-340 Kör `Aniso-W1-Sym` (N_pool=4000, M_pool=1000, M_use=88) — 4 anahtar
  3) 1.5-Bit BIP-340 Kör `Aniso-W1-Sym` (N_pool=4000, M_pool=1414, M_use=88) — 4 anahtar
  4) 2.0-Bit BIP-340 Kör `Iso-Sym` Tabanı (N_pool=4000, M_pool=1000, M_use=88) — 2 anahtar (aynı tohum!)
  5) 2.0-Bit BIP-340 Kör `Aniso-W1-Sym` Dar-Havuz (N_pool=624, M_pool=156, M_use=88) — 2 anahtar (dürüst sınır!)
  6) 2.0-Bit BIP-340 İşaret-Bilinçli `Aniso-W1-Signed` (N_pool=624, M_pool=156, M_use=88) — 2 anahtar
     (eğer `if odd(R.y): k = n - k` dalı 1 bit sızdırırsa havuzun 6.4x küçüldüğünün canlı kanıtı!)

Çalıştırma:
  "/Users/roottoor/.local/bin/sage" -python exp2_bip340_schnorr_aniso_w1.py
"""

from __future__ import annotations

import ctypes
import hashlib
import json
import math
import multiprocessing as mp
import random
import sys
import time
from pathlib import Path

import numpy as np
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
OUT_JSON = OUT_DIR / "exp2_bip340_schnorr_results.json"

CURVE_GLOBAL: Secp256k1Curve | None = None
LIB_GLOBAL = None


# ============================================================================
# 1. Gerçek BIP-340 Schnorr Standart Primitifleri (tagged_hash + even-y)
# ============================================================================

_BIP340_CHALLENGE_TAG_HASH = hashlib.sha256(b"BIP0340/challenge").digest()


def bip340_challenge(R_x: int, P_x: int, msg32: bytes, n: int) -> int:
    h = hashlib.sha256(
        _BIP340_CHALLENGE_TAG_HASH
        + _BIP340_CHALLENGE_TAG_HASH
        + int(R_x).to_bytes(32, "big")
        + int(P_x).to_bytes(32, "big")
        + msg32
    ).digest()
    return int.from_bytes(h, "big") % n


def bip340_keygen(curve: Secp256k1Curve, tag: str):
    d = int.from_bytes(hashlib.sha256(f"h3b-bip340-sk-{tag}".encode()).digest(), "big") % (curve.n - 1) + 1
    P = curve.mul_G(d)
    if (P[1] & 1) == 1:
        d = curve.n - d
        P = (P[0], curve.p - P[1])
    assert (P[1] & 1) == 0 and curve.verify_key(d, P)
    return d, P


def bip340_sign(curve: Secp256k1Curve, d: int, P, k_raw: int, msg32: bytes):
    R = curve.mul_G(k_raw)
    assert R is not None
    flipped = bool(R[1] & 1)
    if flipped:
        k = (curve.n - k_raw) % curve.n
        R = (R[0], curve.p - R[1])
    else:
        k = k_raw % curve.n
    e = bip340_challenge(R[0], P[0], msg32, curve.n)
    s = (k + e * d) % curve.n
    return R[0], s, e, flipped


def bip340_verify(curve: Secp256k1Curve, P, msg32: bytes, R_x: int, s: int) -> bool:
    if not (0 <= R_x < curve.p and 0 <= s < curve.n):
        return False
    e = bip340_challenge(R_x, P[0], msg32, curve.n)
    R_chk = curve.ec_add(curve.mul_G(s), curve.mul_point((curve.n - e) % curve.n, P))
    return R_chk is not None and (R_chk[1] & 1) == 0 and R_chk[0] == R_x


# ============================================================================
# 2. Teorem Doğrulaması: even-y İnvariantlığı & Kovaryans Kazancı
# ============================================================================

def sector_annulus_stats_sym(lo: float, hi: float, same_sign: bool):
    e_nm = 0.5 * (lo + hi)
    alpha = (math.pi / 3.0) if same_sign else (math.pi / 6.0)
    var_par = max(1.0, e_nm * (0.5 + math.sin(2.0 * alpha) / (4.0 * alpha)))
    var_perp = max(1.0, e_nm * (0.5 - math.sin(2.0 * alpha) / (4.0 * alpha)))
    return math.sqrt(var_par), math.sqrt(var_perp)


def verify_bip340_even_y_theorem(curve: Secp256k1Curve, n_samples: int = 40000) -> dict:
    rng = random.Random(3402026)
    same_inv = 0
    bn_inv = 0
    T_int = (math.sqrt(3.0) / (2.0 * math.pi)) * float(curve.n) / 4.0  # b_total >= 2.0 iç Voronoi bölgesi

    # İstatistikleri iç Voronoi (b_total >= 2.0) bölgesinde ampirik ölç (sınır kesmesi yok!)
    z_sym = {True: ([], []), False: ([], [])}
    z_sgn = {True: ([], []), False: ([], [])}
    n_interior = 0

    for _ in range(n_samples):
        k = rng.randrange(1, curve.n)
        r1, r2 = curve.split_libsecp256k1(k)
        nm = r1 * r1 - r1 * r2 + r2 * r2
        bn = nm.bit_length()
        s1, s2 = (1 if r1 >= 0 else -1), (1 if r2 >= 0 else -1)
        same = (s1 == s2)

        nr1, nr2 = curve.split_libsecp256k1(curve.n - k)
        nnm = nr1 * nr1 - nr1 * nr2 + nr2 * nr2
        ns1, ns2 = (1 if nr1 >= 0 else -1), (1 if nr2 >= 0 else -1)
        if same == (ns1 == ns2):
            same_inv += 1
        if bn == nnm.bit_length():
            bn_inv += 1

        if nm <= T_int:
            n_interior += 1
            lo, hi = float(1 << (bn - 1)), min(float(1 << bn), T_int)
            if hi <= lo:
                hi = float(1 << bn)
            sp_sym, st_sym = sector_annulus_stats_sym(lo, hi, same)
            mu_s, sp_s, st_s = sector_annulus_stats(lo, hi, same)

            # Simetrik even-y takla (eps in {+1, -1})
            eps = 1 if rng.getrandbits(1) == 0 else -1
            er1, er2 = eps * r1, eps * r2
            if same:
                zp_sym = 0.5 * (er1 + er2)
                zt_sym = 0.5 * math.sqrt(3.0) * (er1 - er2)
                zp_sgn = 0.5 * (r1 + r2) - s1 * mu_s
                zt_sgn = 0.5 * math.sqrt(3.0) * (r1 - r2)
            else:
                zp_sym = 0.5 * math.sqrt(3.0) * (er1 - er2)
                zt_sym = 0.5 * (er1 + er2)
                zp_sgn = 0.5 * math.sqrt(3.0) * (r1 - r2) - s1 * mu_s
                zt_sgn = 0.5 * (r1 + r2)
            z_sym[same][0].append(zp_sym / sp_sym)
            z_sym[same][1].append(zt_sym / st_sym)
            z_sgn[same][0].append(zp_sgn / sp_s)
            z_sgn[same][1].append(zt_sgn / st_s)

    # Analitik değerler (1-bit bn kabuğu: hi = 2*lo, büyük ölçekli ki max(1.0, ...) kırpmasın!)
    lo0, hi0 = 1e12, 2e12
    e_nm0 = 1.5e12
    si0 = math.sqrt(0.5 * e_nm0)
    theory = {}
    empirical = {}
    for same, label in ((True, "120deg_same_sign"), (False, "60deg_diff_sign")):
        sp_sym, st_sym = sector_annulus_stats_sym(lo0, hi0, same)
        _mu, sp_sgn, st_sgn = sector_annulus_stats(lo0, hi0, same)
        gain_aniso_sym_vs_iso = math.log2((si0 * si0) / (sp_sym * st_sym))
        loss_even_y_vs_signed = math.log2((sp_sym * st_sym) / (sp_sgn * st_sgn))
        theory[label] = {
            "ratio_sym_par_over_perp": round(sp_sym / st_sym, 4),
            "ratio_signed_perp_over_par": round(st_sgn / sp_sgn, 4),
            "aniso_sym_vs_iso_sym_gain_bits": round(gain_aniso_sym_vs_iso, 4),
            "even_y_recentering_loss_bits": round(loss_even_y_vs_signed, 4),
        }
        a_sym, b_sym = np.array(z_sym[same][0]), np.array(z_sym[same][1])
        a_sgn, b_sgn = np.array(z_sgn[same][0]), np.array(z_sgn[same][1])
        empirical[label] = {
            "n_samples": int(len(a_sym)),
            "sym_whitened_var_par": round(float(np.var(a_sym)), 4),
            "sym_whitened_var_perp": round(float(np.var(b_sym)), 4),
            "sym_whitened_corr": round(float(np.corrcoef(a_sym, b_sym)[0, 1]), 4),
            "signed_whitened_var_par": round(float(np.var(a_sgn)), 4),
            "signed_whitened_var_perp": round(float(np.var(b_sgn)), 4),
            "signed_whitened_corr": round(float(np.corrcoef(a_sgn, b_sgn)[0, 1]), 4),
        }

    weighted_aniso_sym_gain = (2.0 / 3.0) * theory["120deg_same_sign"]["aniso_sym_vs_iso_sym_gain_bits"] + (
        1.0 / 3.0
    ) * theory["60deg_diff_sign"]["aniso_sym_vs_iso_sym_gain_bits"]
    weighted_even_y_loss = (2.0 / 3.0) * theory["120deg_same_sign"]["even_y_recentering_loss_bits"] + (
        1.0 / 3.0
    ) * theory["60deg_diff_sign"]["even_y_recentering_loss_bits"]

    return {
        "n_samples": n_samples,
        "n_interior_samples": n_interior,
        "same_sign_invariance_pct": round(100.0 * same_inv / n_samples, 6),
        "bn_invariance_pct": round(100.0 * bn_inv / n_samples, 6),
        "theory_1bit_shell": theory,
        "empirical_interior_whitening": empirical,
        "weighted_aniso_sym_vs_iso_bits": round(weighted_aniso_sym_gain, 4),
        "weighted_even_y_loss_bits": round(weighted_even_y_loss, 4),
        "pool_inflation_factor_2_to_loss": round(2.0 ** weighted_even_y_loss, 2),
    }


# ============================================================================
# 3. BIP-340 Kafes İnşası & Progressive BKZ + 8c C11 BDD Çözücüsü
# ============================================================================

def sample_bip340_pool_and_sign(
    curve: Secp256k1Curve, d: int, P, b_limb: float, M_pool: int, M_use: int, mode: str, seed: int
):
    """
    N_pool = round(M_pool * 2^(2*b_limb)) rastgele nonce üretir, b_limb süzgecinden geçen
    M_pool imzayı alır, kamusal bilgi kazancına göre en keskin M_use tanesini gerçek
    BIP-340 Schnorr (tagged_hash + even-y negasyonu + bip340_verify!) ile imzalar.

    Not: `bn` ve `same_sign` even-y altında %100 değişmez olduğundan, yalnızca top-M_use
    adayda `mul_G` çağırmak tüm M_pool'u imzalayıp sonra seçmekle BİREBİR özdeştir!
    """
    rng = random.Random(int(seed))
    N_pool = int(round(float(M_pool) * (2.0 ** (2.0 * float(b_limb)))))
    pool = []
    for idx in range(N_pool):
        k_raw = rng.randrange(1, curve.n)
        r1, r2 = curve.split_libsecp256k1(k_raw)
        nm = r1 * r1 - r1 * r2 + r2 * r2
        pool.append((nm, nm.bit_length(), idx, k_raw, 1 if r1 >= 0 else -1, 1 if r2 >= 0 else -1))
    pool.sort(key=lambda x: x[0])
    sel = pool[:M_pool]

    sig_d = float(curve.n) / math.sqrt(12.0)
    T_cut = (math.sqrt(3.0) / (2.0 * math.pi)) * float(curve.n) / (2.0 ** (2.0 * float(b_limb)))

    scored = []
    for _nm, bn, idx, k_raw, s1, s2 in sel:
        same = (s1 == s2)
        lo = float(1 << (bn - 1))
        hi = min(float(1 << bn), T_cut * 1.02)
        if hi <= lo:
            hi = float(1 << bn)

        if mode == "aniso_sym":
            sp, st = sector_annulus_stats_sym(lo, hi, same)
            if same:
                W1 = max(1, int(round(sig_d / (2.0 * sp))))
                W2 = max(1, int(round(sig_d * math.sqrt(3.0) / (2.0 * st))))
            else:
                W1 = max(1, int(round(sig_d / (2.0 * st))))
                W2 = max(1, int(round(sig_d * math.sqrt(3.0) / (2.0 * sp))))
            gain = math.log2((math.sqrt(3.0) / 2.0) * float(curve.n) / (sp * st))
            mu_par = 0.0
        elif mode == "iso_sym":
            e_nm = 0.5 * (lo + hi)
            si = math.sqrt(0.5 * e_nm)
            W1 = max(1, int(round(sig_d / (2.0 * si))))
            W2 = max(1, int(round(sig_d * math.sqrt(3.0) / (2.0 * si))))
            gain = math.log2((math.sqrt(3.0) / 2.0) * float(curve.n) / (si * si))
            mu_par = 0.0
        elif mode == "aniso_signed":
            mu_par, sp, st = sector_annulus_stats(lo, hi, same)
            if same:
                W1 = max(1, int(round(sig_d / (2.0 * sp))))
                W2 = max(1, int(round(sig_d * math.sqrt(3.0) / (2.0 * st))))
            else:
                W1 = max(1, int(round(sig_d / (2.0 * st))))
                W2 = max(1, int(round(sig_d * math.sqrt(3.0) / (2.0 * sp))))
            gain = math.log2((math.sqrt(3.0) / 2.0) * float(curve.n) / (sp * st))
        else:
            raise ValueError(f"Unknown mode: {mode}")

        scored.append((gain, idx, k_raw, bn, s1, s2, same, mu_par, W1, W2))

    scored.sort(key=lambda x: -x[0])
    chosen = scored[: min(M_use, len(scored))]

    # Gerçek BIP-340 Schnorr imzalama ve doğrulama!
    M = len(chosen)
    D = 2 * M + 1
    B0 = IntegerMatrix(D, D)
    t_vec = [0] * D
    n_flipped = 0
    n_60deg = 0

    for i, (_g, idx, k_raw, _bn, s1, s2, same, mu_par, W1, W2) in enumerate(chosen):
        msg32 = hashlib.sha256(f"bip340-msg-{seed}-{idx}".encode()).digest()
        R_x, s_sig, e, flipped = bip340_sign(curve, d, P, k_raw, msg32)
        if i < 3:
            assert bip340_verify(curve, P, msg32, R_x, s_sig), "BIP-340 verify failed!"
        if flipped:
            n_flipped += 1
        if not same:
            n_60deg += 1

        # HNP denklemi: k = s - e*d (mod n) => u = s, a = -e (mod n)
        u = s_sig
        a = (curve.n - e) % curve.n

        if mode == "aniso_signed":
            # Eğer even-y dalı 1 bit sızdırdıysa, saldırgan flipped bitini bilir => efektif işaret eps*s1!
            eff_s1 = (-s1) if flipped else s1
            if same:
                mu1 = int(round(eff_s1 * mu_par))
                mu2 = mu1
            else:
                mu1 = int(round(eff_s1 * mu_par / math.sqrt(3.0)))
                mu2 = -mu1
            u_eff = (u - (mu1 + mu2 * curve.lam)) % curve.n
        else:
            # Kör even-y (sıfır ortalama: mu = 0)
            u_eff = u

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
    avg_gain = sum(x[0] for x in chosen) / M
    return N_pool, B0, t_vec, M, D, avg_gain, n_flipped, n_60deg


def solve_bip340_lattice(
    curve: Secp256k1Curve, lib, P, B0, t_vec, M: int, D: int, avg_gain: float,
    bks, check_from_bs: int, r_tail_mid: int, r_tail_max: int, nodes_mid: int, nodes_max: int, n_threads: int,
):
    sig_d = float(curve.n) / math.sqrt(12.0)
    log2_sig_d = math.log2(sig_d)
    t0 = time.perf_counter()
    LLL.reduction(B0)
    G = GSO.Mat(B0, float_type="dpe")
    G.update_gso()
    bkz = BKZReduction(G)

    c11_ms_tot = 0.0
    tot_nodes = 0
    tot_ec = 0
    last_gap = None
    last_rD1 = None

    for idx_b, (bs, ml) in enumerate(bks):
        bkz(BKZ.Param(block_size=int(bs), strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT, max_loops=int(ml)))
        G.update_gso()
        g_val = 0.5 * math.log2(float(G.get_r(D - int(bs), D - int(bs))))
        last_gap = round(g_val - (log2_sig_d + 0.5 * math.log2(float(bs))), 3)
        last_rD1 = round(0.5 * math.log2(float(G.get_r(D - 1, D - 1))) - log2_sig_d, 3)

        if int(bs) < int(check_from_bs):
            continue
        is_last = (idx_b == len(bks) - 1)
        cur_rt = r_tail_max if is_last else r_tail_mid
        cur_mn = nodes_max if is_last else nodes_mid
        ok, d_rec, st = run_c11_bdd_check(curve, lib, B0, t_vec, M, D, P, cur_rt, cur_mn, n_threads)
        c11_ms_tot += st["c11_ms"]
        tot_nodes += st["nodes"]
        tot_ec += st["ec_checks"]
        if ok:
            assert curve.verify_key(d_rec, P)
            return {
                "recovered": True,
                "d_rec": d_rec,
                "method": f"BKZ-{bs}+C11(code={st['code']},th={n_threads})",
                "bkz_hit": int(bs),
                "time_s": round(time.perf_counter() - t0, 2),
                "c11_ms": round(c11_ms_tot, 2),
                "c11_nodes": tot_nodes,
                "c11_ec_checks": tot_ec,
                "gap": last_gap,
                "r_D1_bits": last_rD1,
                "M_use": M,
                "D": D,
                "avg_gain_bits": round(avg_gain, 3),
            }

    return {
        "recovered": False,
        "d_rec": 0,
        "method": f"FAIL@{bks[-1][0]}+r{r_tail_max}",
        "bkz_hit": None,
        "time_s": round(time.perf_counter() - t0, 2),
        "c11_ms": round(c11_ms_tot, 2),
        "c11_nodes": tot_nodes,
        "c11_ec_checks": tot_ec,
        "gap": last_gap,
        "r_D1_bits": last_rD1,
        "M_use": M,
        "D": D,
        "avg_gain_bits": round(avg_gain, 3),
    }


def _init_worker():
    global LIB_GLOBAL
    LIB_GLOBAL = ctypes.CDLL(str(BRIDGE_PATH))


def _worker_job(job):
    (
        group_id, mode, b_limb, M_pool, M_use, bks, check_from_bs,
        r_tail_mid, r_tail_max, nodes_mid, nodes_max, n_threads, trial, seed,
    ) = job
    curve = CURVE_GLOBAL
    lib = LIB_GLOBAL
    tag = f"{group_id}-t{trial}-s{seed}"
    d, P = bip340_keygen(curve, tag)
    N_pool, B0, t_vec, M, D, avg_gain, n_flipped, n_60deg = sample_bip340_pool_and_sign(
        curve, d, P, b_limb, M_pool, M_use, mode, seed
    )
    res = solve_bip340_lattice(
        curve, lib, P, B0, t_vec, M, D, avg_gain,
        bks, check_from_bs, r_tail_mid, r_tail_max, nodes_mid, nodes_max, n_threads,
    )
    if res["recovered"]:
        assert res["d_rec"] == d and curve.verify_key(res["d_rec"], P), "BIP-340 KEY ASSERT FAILED!"

    out = {
        "group": group_id,
        "mode": mode,
        "b_limb": float(b_limb),
        "b_total": round(2.0 * float(b_limb), 2),
        "M_pool": int(M_pool),
        "N_pool": int(N_pool),
        "trial": int(trial),
        "seed": int(seed),
        "d_prefix": hex(d)[:14],
        "even_y_flipped": int(n_flipped),
        "sector_60deg_count": int(n_60deg),
        "verified_100pct": bool(res["recovered"]),
        **{k: v for k, v in res.items() if k != "d_rec"},
    }
    print(
        f"  [{group_id:<22s} | {mode:<12s} | t={trial}] "
        f"{'KIRILDI' if out['recovered'] else 'DUVAR  '} | {out['method']:<26s} | "
        f"t={out['time_s']:6.2f}s | 60°={n_60deg:2d}/{M} flip={n_flipped:2d}/{M} | "
        f"avg_g={out['avg_gain_bits']:.3f} rD1={out['r_D1_bits']:+.3f}",
        flush=True,
    )
    return out


def summarize_group(rows: list[dict], title: str) -> dict:
    n = len(rows)
    wins = sum(1 for r in rows if r["recovered"])
    return {
        "title": title,
        "mode": rows[0]["mode"],
        "b_total": rows[0]["b_total"],
        "b_limb": rows[0]["b_limb"],
        "M_pool": rows[0]["M_pool"],
        "M_use": rows[0]["M_use"],
        "N_pool": rows[0]["N_pool"],
        "trials": n,
        "wins": wins,
        "rate_pct": round(100.0 * wins / n, 1),
        "avg_time_s": round(sum(r["time_s"] for r in rows) / n, 2),
        "avg_c11_ms": round(sum(r["c11_ms"] for r in rows) / n, 1),
        "avg_gain_bits": round(sum(r["avg_gain_bits"] for r in rows) / n, 3),
        "avg_rD1_bits": round(sum(r["r_D1_bits"] for r in rows) / n, 3),
        "avg_60deg_pct": round(100.0 * sum(r["sector_60deg_count"] for r in rows) / (n * rows[0]["M_use"]), 1),
        "avg_flip_pct": round(100.0 * sum(r["even_y_flipped"] for r in rows) / (n * rows[0]["M_use"]), 1),
        "methods": [r["method"] for r in rows],
        "trial_details": rows,
    }


def main():
    global CURVE_GLOBAL
    t_all = time.perf_counter()
    print("=" * 118)
    print("CEPHE 3B — GERÇEK 256-BİT BIP-340 SCHNORR (`even-y` NEGASYONU!) ANISO-W1 TEOREMİ & CANLI KIRILIM SUİTİ")
    print("=" * 118, flush=True)

    curve = Secp256k1Curve()
    CURVE_GLOBAL = curve

    thm = verify_bip340_even_y_theorem(curve, n_samples=40000)
    print(
        f"\n[TEOREM DOĞRULAMASI — {thm['n_samples']:,d} GERÇEK BIP-340 NONCE]\n"
        f"  same_sign değişmezliği = {thm['same_sign_invariance_pct']:.4f}% | bn değişmezliği = {thm['bn_invariance_pct']:.4f}%\n"
        f"  120° sektör: Aniso-W1-Sym vs Iso-Sym = +{thm['theory_1bit_shell']['120deg_same_sign']['aniso_sym_vs_iso_sym_gain_bits']:.4f} bit/imza "
        f"(oran={thm['theory_1bit_shell']['120deg_same_sign']['ratio_sym_par_over_perp']:.2f}x, even-y kaybı=-{thm['theory_1bit_shell']['120deg_same_sign']['even_y_recentering_loss_bits']:.3f} bit)\n"
        f"   60° sektör: Aniso-W1-Sym vs Iso-Sym = +{thm['theory_1bit_shell']['60deg_diff_sign']['aniso_sym_vs_iso_sym_gain_bits']:.4f} bit/imza "
        f"(oran={thm['theory_1bit_shell']['60deg_diff_sign']['ratio_sym_par_over_perp']:.2f}x PAPYON!, even-y kaybı=-{thm['theory_1bit_shell']['60deg_diff_sign']['even_y_recentering_loss_bits']:.3f} bit)\n"
        f"  Ağırlıklı ortalama: Aniso-W1-Sym kazancı = +{thm['weighted_aniso_sym_vs_iso_bits']:.4f} bit/imza | "
        f"even-y toplam kaybı = -{thm['weighted_even_y_loss_bits']:.4f} bit/imza (~{thm['pool_inflation_factor_2_to_loss']:.2f}x havuz artışı)\n",
        flush=True,
    )

    jobs = []
    # 1) 3.0-bit BIP-340 Kör Aniso-W1-Sym (N_pool=4000, M_pool=500, M_use=88) — 4 bağımsız anahtar
    for t in range(4):
        jobs.append((
            "S3B_3.0b_aniso_sym", "aniso_sym", 1.50, 500, 88,
            ((16, 4), (24, 5), (34, 5), (42, 5), (48, 5)),
            34, 32, 40, 12_000_000, 28_000_000, 2, t, 340300 + t,
        ))
    # 2) 2.0-bit BIP-340 Kör Aniso-W1-Sym (N_pool=4000, M_pool=1000, M_use=88) — 4 bağımsız anahtar
    for t in range(4):
        jobs.append((
            "S3B_2.0b_aniso_sym", "aniso_sym", 1.00, 1000, 88,
            ((16, 4), (24, 5), (34, 5), (42, 5), (48, 5)),
            34, 32, 40, 12_000_000, 28_000_000, 2, t, 340200 + t,
        ))
    # 3) 1.5-bit BIP-340 Kör Aniso-W1-Sym (N_pool=4000, M_pool=1414, M_use=88) — 4 bağımsız anahtar
    for t in range(4):
        jobs.append((
            "S3B_1.5b_aniso_sym", "aniso_sym", 0.75, 1414, 88,
            ((16, 4), (24, 5), (34, 5), (42, 5), (48, 5)),
            34, 32, 40, 12_000_000, 28_000_000, 2, t, 340150 + t,
        ))
    # 4) Kafa-kafaya Taban: 2.0-bit BIP-340 Kör Iso-Sym (aynı tohumlar 340200..340201, N_pool=4000) — 2 anahtar
    for t in range(2):
        jobs.append((
            "S3B_2.0b_iso_sym", "iso_sym", 1.00, 1000, 88,
            ((16, 4), (24, 5), (34, 5), (42, 5)),
            34, 28, 32, 4_000_000, 8_000_000, 2, t, 340200 + t,
        ))
    # 5) 2.0-bit BIP-340 İşaret-Bilinçli Aniso-W1-Signed (even-y dalı 1 bit sızarsa -> N_pool=624!) — 2 anahtar
    for t in range(2):
        jobs.append((
            "S3B_2.0b_signed_N624", "aniso_signed", 1.00, 156, 88,
            ((16, 4), (24, 5), (34, 5), (42, 5)),
            34, 32, 36, 12_000_000, 24_000_000, 2, t, 340624 + t,
        ))
    # 6) Dürüst Sınır: 2.0-bit BIP-340 Kör Aniso-W1-Sym ECDSA havuzunda (N_pool=624) — 2 anahtar
    for t in range(2):
        jobs.append((
            "S3B_2.0b_sym_N624", "aniso_sym", 1.00, 156, 88,
            ((16, 4), (24, 4), (34, 4)),
            34, 24, 28, 1_000_000, 2_000_000, 2, t, 340624 + t,
        ))

    ctx = mp.get_context("fork")
    with ctx.Pool(4, initializer=_init_worker) as pool:
        all_res = pool.map(_worker_job, jobs, chunksize=1)

    grouped = {}
    for r in all_res:
        grouped.setdefault(r["group"], []).append(r)
    for k in grouped:
        grouped[k].sort(key=lambda x: x["trial"])

    order = [
        ("S3B_3.0b_aniso_sym",   "3.0-Bit BIP-340 Kör Aniso-W1-Sym (N=4000)"),
        ("S3B_2.0b_aniso_sym",   "2.0-Bit BIP-340 Kör Aniso-W1-Sym (N=4000)"),
        ("S3B_1.5b_aniso_sym",   "1.5-Bit BIP-340 Kör Aniso-W1-Sym (N=4000)"),
        ("S3B_2.0b_iso_sym",     "2.0-Bit BIP-340 Kör Iso-Sym      (N=4000)"),
        ("S3B_2.0b_signed_N624", "2.0-Bit BIP-340 Dal-Sızıntılı    (N=624)"),
        ("S3B_2.0b_sym_N624",    "2.0-Bit BIP-340 Kör Aniso-W1-Sym (N=624)"),
    ]

    print("\n" + "=" * 118)
    print("CEPHE 3B ÖZET TABLOSU — GERÇEK 256-BİT BIP-340 SCHNORR (%100 ASSERT)")
    print("=" * 118)
    print(f"  {'Senaryo':<43s} | {'N_pool':>6s} | {'Başarı':>12s} | {'Ort. s':>7s} | {'60°%':>5s} | {'avg_g':>6s} | {'rD1':>6s}")
    print("  " + "-" * 106)
    summaries = {}
    for gid, title in order:
        if gid not in grouped:
            continue
        s = summarize_group(grouped[gid], title)
        summaries[gid] = s
        print(
            f"  {title:<43s} | {s['N_pool']:6d} | {s['wins']:2d}/{s['trials']:<2d} ({s['rate_pct']:5.1f}%) | "
            f"{s['avg_time_s']:6.2f}s | {s['avg_60deg_pct']:4.1f}% | {s['avg_gain_bits']:6.3f} | {s['avg_rD1_bits']:+6.3f}"
        )

    total_wall = round(time.perf_counter() - t_all, 2)
    payload = {
        "experiment": "exp2_bip340_schnorr_aniso_w1",
        "wall_time_s": total_wall,
        "even_y_theorem": thm,
        "summaries": summaries,
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2, ensure_ascii=False))
    print(f"\nTamamlandı ({total_wall:.2f}s). Çıktı: {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
