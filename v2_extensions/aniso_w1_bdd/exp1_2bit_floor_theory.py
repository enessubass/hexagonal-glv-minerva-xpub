#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Wall 1 — Gerçek 256-Bit secp256k1 + BIP-32 xpub (Sıfır Adres Tekrarı!)
Altıgen-Eisenstein Recentered GLV-Minerva Kafesi Teorik Taban Analizi
(b_total in {4.0, 3.5, 3.0, 2.5, 2.0, 1.5}, yani b_limb in {2.00..0.75})

İki temel kriptanalitik bileşeni birleştirir:
  1) Gerçek `libsecp256k1` (`secp256k1_scalar_split_lambda`) Monte Carlo ölçümü üzerinde
     4 farklı kafes modelinin imza başına kesin efektif bit kazancı (`b_eff`) ve
     aktif Z-shape tavanı (`L_top`):
       - Model A (`Iso-sm4`): smash4 İzotropik Recentered, `(bn, s1, s2)` sızıntısı
       - Model B (`Aniso-W1`): Yeni Anizotropik Asal-Eksen Eisenstein Beyazlatma, AYNI `(bn, s1, s2)`
         sızıntısıyla `(r1+r2)/2` ve `sqrt(3)*(r1-r2)/2` asal eksenlerini bağımsız `(sig_par, sig_perp)`
         ile beyazlatır -> BEDAVA +0.45 bit/imza ortalama (+0.90 bit aktif tavan!) kazancı!
       - Model C (`Strict-NoBN`): Sadece `nm <= T_cut` + `(s1, s2)` işaretleri (`bn` BİT-UZUNLUĞU YOK!)
       - Model D (`Pure-Cutoff`): Sadece `nm <= T_cut` (NE `bn` NE İŞARET — saf `b_total` bit!)
  2) Z-Shape GSA / Albrecht-Heninger (Eurocrypt 2021) + 8-Çekirdek C11 BDD Kuyruk Enumerasyonu
     (`r_tail = 24, 28, 32, 36, 40`) modeliyle:
       - Optimal havuz/imza sayısı `M_opt`, `M_use` ve `N_pool = M_opt * 2^{b_total}`,
       - Gereken kök-Hermite faktörü `delta_0` ve saf BKZ blok boyutu `beta_req`,
       - 8-çekirdek C11 BDD kuyruk enumerasyonuyla kazanılan efektif `Delta_beta` düşüşü!
"""

from __future__ import annotations

import json
import math
import random
from pathlib import Path

BASE_DIR = Path(__file__).resolve().parent
OUT_JSON = BASE_DIR / "theory_2bit_floor.json"

SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_HALF_N = SECP_N // 2
SECP_LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
SECP_MINUS_B1 = 0xE4437ED6010E88286F547FA90ABFE4C3
SECP_MINUS_B2 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE8A280AC50774346DD765CDA83DB1562C
SECP_G1 = 0x3086D221A7D46BCDE86C90E49284EB153DAA8A1471E8CA7FE893209A45DBB031
SECP_G2 = 0xE4437ED6010E88286F547FA90ABFE4C4221208AC9DF506C61571B4AE8AC47F71
LOG2_SIG_D = math.log2(float(SECP_N) / math.sqrt(12.0))  # 254.207519 bit


def split_libsecp256k1(k: int) -> tuple[int, int]:
    k = int(k) % SECP_N
    p1 = k * SECP_G1
    c1 = (p1 >> 384) + ((p1 >> 383) & 1)
    p2 = k * SECP_G2
    c2 = (p2 >> 384) + ((p2 >> 383) & 1)
    r2 = ((c1 * SECP_MINUS_B1) + (c2 * SECP_MINUS_B2)) % SECP_N
    r1 = (k - r2 * SECP_LAM) % SECP_N
    return (r1 if r1 <= SECP_HALF_N else r1 - SECP_N), (r2 if r2 <= SECP_HALF_N else r2 - SECP_N)


def _chen_delta0(beta: float) -> float:
    val = ((math.pi * beta) ** (1.0 / beta)) * beta / (2.0 * math.pi * math.e)
    return val ** (1.0 / (2.0 * (beta - 1.0)))


def delta0_from_beta(beta: float) -> float:
    """
    Sürekli, monoton azalan fpylll / Chen (2013) kök-Hermite faktörü delta_0(beta).
    Not: Chen (2013) asimptotik eğrisi beta >= 50 için çok isabetlidir (`delta0(50)=1.01215`,
    `delta0(60)=1.01140`, `delta0(80)=1.01016`, `delta0(100)=1.00918`); beta < 50 için
    empirik fpylll BKZ-2.0 ölçüm noktalarıyla pürüzsüz parçalı-lineer bağlanır.
    """
    if beta <= 2.0:
        return 1.02190
    if beta >= 50.0:
        return _chen_delta0(beta)
    d50 = _chen_delta0(50.0)  # 1.012151
    anchors = [
        (2.0, 1.02190),
        (10.0, 1.01680),
        (16.0, 1.01510),
        (24.0, 1.01385),
        (32.0, 1.01315),
        (40.0, 1.01265),
        (50.0, d50),
    ]
    for (b0, d0), (b1, d1) in zip(anchors[:-1], anchors[1:]):
        if b0 <= beta <= b1:
            t = (beta - b0) / (b1 - b0)
            return d0 + t * (d1 - d0)
    return d50


def beta_from_delta0(delta0: float) -> float:
    if delta0 >= delta0_from_beta(2.0):
        return 2.0
    lo, hi = 2.0, 500.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if delta0_from_beta(mid) > delta0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def sector_annulus_stats(lo: float, hi: float, same_sign: bool) -> tuple[float, float, float]:
    """
    Eisenstein normu nm in [lo, hi] (düzgün dağılım) ve sektör açısı:
      - same_sign (s1 == s2): 120° sektör (alpha = pi/3), asal eksenler:
          z_par  = (r1 + r2) / 2,            E[z_par]  = s1 * mu_par
          z_perp = sqrt(3)/2 * (r1 - r2),    E[z_perp] = 0
      - diff_sign (s1 != s2):  60° sektör (alpha = pi/6), asal eksenler:
          z_par  = sqrt(3)/2 * (r1 - r2),    E[z_par]  = s1 * mu_par
          z_perp = (r1 + r2) / 2,            E[z_perp] = 0
    """
    e_nm = 0.5 * (lo + hi)
    if hi <= lo * (1.0 + 1e-12):
        e_rho = math.sqrt(max(1.0, lo))
    else:
        e_rho = (2.0 / 3.0) * ((hi ** 1.5) - (lo ** 1.5)) / (hi - lo)
    alpha = (math.pi / 3.0) if same_sign else (math.pi / 6.0)
    e_cos = math.sin(alpha) / alpha
    e_cos2 = 0.5 + math.sin(2.0 * alpha) / (4.0 * alpha)
    e_sin2 = 0.5 - math.sin(2.0 * alpha) / (4.0 * alpha)
    mu_par = e_rho * e_cos
    var_par = max(1.0, e_nm * e_cos2 - mu_par * mu_par)
    var_perp = max(1.0, e_nm * e_sin2)
    return mu_par, math.sqrt(var_par), math.sqrt(var_perp)


def sample_gain_distributions(b_limb: float, n_target: int = 2500, seed: int = 20261219) -> dict:
    """
    Gerçek `libsecp256k1` split nonceları üzerinde 4 modelin her imza için `gain_2D = log2(det(B2_i)/sig_d^2)`
    dağılımını ölçer (heterojen tavan profilini Z-shape GSA için birebir yakalar!).
    """
    rng = random.Random(seed + int(round(b_limb * 1000)))
    b_total = 2.0 * b_limb
    T_cut = (math.sqrt(3.0) / (2.0 * math.pi)) * float(SECP_N) / (2.0 ** b_total)

    # Küçük b_total'de daha fazla örnek kolayca alınır; büyükte <= 32k toplam nonce
    n_want = min(n_target, max(900, int(30000 / (2.0 ** b_total))))
    sel = []
    tries = 0
    while len(sel) < n_want:
        tries += 1
        k = rng.randrange(1, SECP_N)
        r1, r2 = split_libsecp256k1(k)
        nm = r1 * r1 - r1 * r2 + r2 * r2
        if float(nm) <= T_cut:
            sel.append((r1, r2, nm, nm.bit_length(), 1 if r1 >= 0 else -1, 1 if r2 >= 0 else -1))

    g_iso, g_aniso, g_nobn, g_pure = [], [], [], []
    nsq_iso, nsq_aniso, nsq_nobn, nsq_pure = [], [], [], []

    # Model D (Saf kesme, ne bn ne işaret): E[nm] = 0.5 * T_cut => sig_pure^2 = 0.25 * T_cut
    sig_pure = math.sqrt(0.25 * T_cut)
    gain_pure_const = math.log2((math.sqrt(3.0) / 2.0) * float(SECP_N) / (sig_pure * sig_pure))

    # Model C (Sadece kesme + işaret, bn YOK): lo = 0, hi = T_cut
    mp_same_0, sp_same_0, sq_same_0 = sector_annulus_stats(0.0, T_cut, True)
    mp_diff_0, sp_diff_0, sq_diff_0 = sector_annulus_stats(0.0, T_cut, False)

    for r1, r2, nm, bn, s1, s2 in sel:
        lo = float(1 << (bn - 1))
        hi = min(float(1 << bn), T_cut)
        if hi <= lo:
            hi = float(1 << bn)
        same = (s1 == s2)

        # A) smash4 İzotropik
        e_nm = 0.5 * (lo + hi)
        er_abs = (2.0 / 3.0) * ((hi ** 1.5) - (lo ** 1.5)) / max(1.0, hi - lo)
        if same:
            c_val = er_abs * (3.0 * math.sqrt(3.0) / (2.0 * math.pi))
            mu1, mu2 = int(round(s1 * c_val)), int(round(s2 * c_val))
            e_sq = e_nm * (4.0 / 3.0 + math.sqrt(3.0) / (2.0 * math.pi))
            sig_a = math.sqrt(max(1.0, e_sq - 2.0 * c_val * c_val) / 2.0)
            g_iso.append(math.log2(float(SECP_N) / (sig_a * sig_a)))
            nsq_iso.append(((r1 - mu1) / sig_a) ** 2 + ((r2 - mu2) / sig_a) ** 2)
        else:
            c_val = er_abs * (3.0 / (math.pi * math.sqrt(3.0)))
            mu1, mu2 = int(round(s1 * c_val)), int(round(s2 * c_val))
            sig_a = math.sqrt(max(1.0, e_nm - 3.0 * c_val * c_val) / 2.0)
            g_iso.append(math.log2((math.sqrt(3.0) / 2.0) * float(SECP_N) / (sig_a * sig_a)))
            dr1, dr2 = float(r1 - mu1), float(r2 - mu2)
            nsq_iso.append(((dr1 - 0.5 * dr2) / sig_a) ** 2 + ((0.5 * math.sqrt(3.0) * dr2) / sig_a) ** 2)

        # B) Wall-1 Anizotropik Asal-Eksen Beyazlatma
        mu_par, sig_par, sig_perp = sector_annulus_stats(lo, hi, same)
        if same:
            mu1 = int(round(s1 * mu_par)); mu2 = mu1
            dr1, dr2 = float(r1 - mu1), float(r2 - mu2)
            epar = (0.5 * (dr1 + dr2)) / sig_par
            eperp = (0.5 * math.sqrt(3.0) * (dr1 - dr2)) / sig_perp
        else:
            mu1 = int(round(s1 * mu_par / math.sqrt(3.0))); mu2 = -mu1
            dr1, dr2 = float(r1 - mu1), float(r2 - mu2)
            epar = (0.5 * math.sqrt(3.0) * (dr1 - dr2)) / sig_par
            eperp = (0.5 * (dr1 + dr2)) / sig_perp
        g_aniso.append(math.log2((math.sqrt(3.0) / 2.0) * float(SECP_N) / (sig_par * sig_perp)))
        nsq_aniso.append(epar * epar + eperp * eperp)

        # C) Strict No-BN (sadece kesme + işaret)
        if same:
            mu1 = int(round(s1 * mp_same_0)); mu2 = mu1
            dr1, dr2 = float(r1 - mu1), float(r2 - mu2)
            epar = (0.5 * (dr1 + dr2)) / sp_same_0
            eperp = (0.5 * math.sqrt(3.0) * (dr1 - dr2)) / sq_same_0
            g_nobn.append(math.log2((math.sqrt(3.0) / 2.0) * float(SECP_N) / (sp_same_0 * sq_same_0)))
        else:
            mu1 = int(round(s1 * mp_diff_0 / math.sqrt(3.0))); mu2 = -mu1
            dr1, dr2 = float(r1 - mu1), float(r2 - mu2)
            epar = (0.5 * math.sqrt(3.0) * (dr1 - dr2)) / sp_diff_0
            eperp = (0.5 * (dr1 + dr2)) / sq_diff_0
            g_nobn.append(math.log2((math.sqrt(3.0) / 2.0) * float(SECP_N) / (sp_diff_0 * sq_diff_0)))
        nsq_nobn.append(epar * epar + eperp * eperp)

        # D) Pure Cutoff (ne bn ne işaret)
        g_pure.append(gain_pure_const)
        nsq_pure.append(float(nm) / (sig_pure * sig_pure))

    def pack(gs, nsqs):
        gs_s = sorted(gs, reverse=True)
        var_scale = (sum(nsqs) / len(nsqs)) / 2.0
        corr_bits = math.log2(max(1e-9, var_scale))
        gs_adj = [g - corr_bits for g in gs_s]
        return {
            "mean_eff_bits": round(sum(gs_adj) / len(gs_adj), 4),
            "top50_eff_bits": round(sum(gs_adj[: len(gs_adj) // 2]) / (len(gs_adj) // 2), 4),
            "norm2_per_2d": round(sum(nsqs) / len(nsqs), 4),
            "sorted_gains": gs_adj,
        }

    return {
        "n_samples": len(sel),
        "pass_rate": round(len(sel) / tries, 5),
        "Iso-sm4": pack(g_iso, nsq_iso),
        "Aniso-W1": pack(g_aniso, nsq_aniso),
        "Strict-NoBN": pack(g_nobn, nsq_nobn),
        "Pure-Cutoff": pack(g_pure, nsq_pure),
    }


def zshape_gso_profile(sorted_gains: list[float], M_pool: int, delta0: float) -> list[float]:
    """
    Heterojen 2D GLV blokları için kesin Z-Shape GSA profili (`log2(||b^*_j|| / sig_d)`):
    - `M_pool` imzanın `sorted_gains` dağılımından alınan `M_pool` blok, `2*M_pool` adet
      tavan değeri `L_k = 0.5 * g_k` (artan sırada `j = 0 .. 2*M_pool - 1`) oluşturur.
    - `1` adet modüler anahtar satırı `LOG2_SIG_D = 254.21` bitlik hacim açığı yaratır.
    - Z-shape kuralı: ilk `k_start` vektör kendi blok tavanında (`L_j`) dokunulmadan kalır;
      `j = k_start .. D - 1` aktif rampası `-2 * log2(delta0)` eğimiyle iner ve
      `sum_{j=k_start}^{D-1} (L_j - r_j) = LOG2_SIG_D` alan korunumunu sağlar!
    """
    n_src = len(sorted_gains)
    # M_pool adet kuantil örnek (en küçük tavan en solda, en büyük tavan en sağda — LLL sırası!)
    ceilings = []
    for i in range(M_pool):
        # sorted_gains azalan sırada; kuantil i/(M_pool) en küçükten en büyüğe:
        idx = int((M_pool - 1 - i + 0.5) * n_src / M_pool)
        idx = max(0, min(n_src - 1, idx))
        half_g = 0.5 * sorted_gains[idx]
        ceilings.append(half_g)
        ceilings.append(half_g)
    # D = 2*M_pool + 1 (en sondaki +1 boyutu da rampa sonunda birleşir)
    ceilings.append(ceilings[-1])
    D = len(ceilings)
    slope = 2.0 * math.log2(delta0)

    # Aktif rampa başlangıcı `c0`: `r_j = min(ceilings[j], c0 - slope * j)` öyle ki
    # sum_{j=0}^{D-1} (ceilings[j] - r_j) == LOG2_SIG_D!
    # Monoton olduğu için binary search ile kesin `c0` bulunur!
    def deficit(c0: float) -> float:
        tot = 0.0
        for j in range(D):
            rj = c0 - slope * j
            if rj < ceilings[j]:
                tot += ceilings[j] - rj
        return tot

    lo = -50.0
    hi = max(ceilings) + slope * D + 5.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if deficit(mid) > LOG2_SIG_D:
            lo = mid
        else:
            hi = mid
    c0 = 0.5 * (lo + hi)
    return [min(ceilings[j], c0 - slope * j) for j in range(D)]


def solve_zshape_requirements(sorted_gains: list[float], b_total: float, M_pool: int) -> dict:
    """
    Verilen `(sorted_gains, M_pool)` için:
      1) Saf Kannan BKZ (`beta_pure`): Albrecht-Heninger 2021 Unique-SVP koşulu
           r[D - beta] >= 0.5 * log2(beta) - 0.15  (smash4 ampirik kalibrasyonu: gap >= -0.15 -> %70+ başarı!)
      2) 8-Çekirdek C11 BDD Kuyruk Enumerasyonu (`r_tail in {24, 28, 32, 36, 40}`):
           (i)  Babai kaldırma bölgesi `j = 0 .. D - r_tail - 1` için `r[D - r_tail] >= log2(2.60)` (~1.38 bit),
           (ii) Kuyruk ağaç hacmi `Vol(B_{r_tail}(R)) / prod_{j=D-r_tail}^{D-1} ||b^*_j||` GNR/chi^2 budamasıyla
                8-çekirdek düğüm bütçesinin altında!
    """
    D = 2 * M_pool + 1

    # 1) Saf BKZ beta_pure (monoton olmayan üst uçtan kaçınmak için doğrudan 2..200 tarama!)
    def pure_ok(beta: float) -> bool:
        b_int = max(2, min(D - 2, int(round(beta))))
        prof = zshape_gso_profile(sorted_gains, M_pool, delta0_from_beta(beta))
        return prof[D - b_int] >= 0.5 * math.log2(beta) - 0.15

    beta_pure = 240.0
    for b_step in range(4, 401):  # 2.0 .. 200.0 (0.5 adım)
        b_val = 0.5 * b_step
        if pure_ok(b_val):
            beta_pure = b_val
            break

    # 2) Hibrit C11 BDD kuyruk enumerasyonu (r_tail = 24, 28, 32, 36, 40)
    #    Kalibrasyon (smash4 canlı 4.0b/3.5b/3.0b verisi):
    #    - Babai kaldırmanın D - r_tail koordinatın tamamında >=%80 ortak olasılıkla tutması için
    #      kuyruk sınırı ||b^*_{D-r_tail}|| >= 4.45 (log2 >= 2.15 bit; kuyruk uzadıkça daha az
    #      kaldırma koordinatı kritik bölgede kaldığından hafif log düzeltmeli).
    #    - Kuyruk ağaç düğüm sayısı GNR/chi^2 budamalı 8-çekirdek bütçesinin altında.
    tail_results = {}
    for rt, node_bud in [(24, 2e7), (28, 6e7), (32, 1.5e8), (36, 3.5e8), (40, 8.0e8)]:
        r = float(rt)
        log2_vball = (0.5 * r) * math.log2(math.pi) - math.lgamma(0.5 * r + 1.0) / math.log(2.0)
        log2_R = 0.5 * math.log2(1.18 * r)
        pruning_gain = 0.15 * r
        log2_bud = math.log2(node_bud)

        def hyb_ok(beta: float) -> tuple[bool, float, float]:
            prof = zshape_gso_profile(sorted_gains, M_pool, delta0_from_beta(beta))
            b_crit = prof[D - rt]
            sum_tail = sum(prof[D - rt : D])
            log2_nodes = log2_vball + r * log2_R - sum_tail - pruning_gain
            return (b_crit >= 2.15 and log2_nodes <= log2_bud), log2_nodes, b_crit

        bh = 240.0
        for b_step in range(4, 401):
            b_val = 0.5 * b_step
            if hyb_ok(b_val)[0]:
                bh = b_val
                break
        _, ln, bc = hyb_ok(bh)
        tail_results[str(rt)] = {
            "beta_hyb": round(bh, 1),
            "delta_beta": round(max(0.0, beta_pure - bh), 1),
            "log2_nodes_est": round(ln, 2),
            "r_crit_bits": round(bc, 3),
        }

    # Aktif rampa genişliği `d_act` (r_j < ceiling_j olan indeks sayısı, beta_pure'da)
    prof_p = zshape_gso_profile(sorted_gains, M_pool, delta0_from_beta(beta_pure))
    return {
        "M_pool": M_pool,
        "D_full": D,
        "N_pool": int(round(M_pool * (2.0 ** b_total))),
        "delta0_pure": round(delta0_from_beta(beta_pure), 6),
        "beta_pure": round(beta_pure, 1),
        "r_D48_at_pure": round(prof_p[max(0, D - 48)], 3),
        "r_D1_at_pure": round(prof_p[-1], 3),
        "c11_bdd_tails": tail_results,
    }


def main():
    print("=" * 124)
    print("WALL 1 — GERÇEK 256-BİT secp256k1 + BIP-32 xpub: Z-SHAPE GSA & 8-ÇEKİRDEK C11 BDD TEORİK TABAN ANALİZİ")
    print("=" * 124)

    # Her b_total için gerçekçi optimal havuz (M_pool) seçimi (smash4 ile birebir uyumlu + 2.5b/2.0b/1.5b uzantısı)
    level_cfg = [
        (4.0, 74),
        (3.5, 84),
        (3.0, 96),
        (2.5, 124),
        (2.0, 156),
        (1.5, 200),
    ]

    print(
        f"\n{'b_tot':>5s} | {'b_lmb':>5s} | {'Oran':>7s} | {'Iso-sm4':>8s} | {'Aniso-W1':>9s} | {'Δ(An-Is)':>8s} | "
        f"{'NoBN-W1':>8s} | {'PureCut':>8s} | {'Aniso Top50%':>12s}"
    )
    print("-" * 96)

    all_rows = []
    dist_cache = {}
    for bt, m_pool in level_cfg:
        bl = bt / 2.0
        dist = sample_gain_distributions(bl)
        dist_cache[bt] = dist
        iso_m = dist["Iso-sm4"]["mean_eff_bits"]
        ani_m = dist["Aniso-W1"]["mean_eff_bits"]
        nobn_m = dist["Strict-NoBN"]["mean_eff_bits"]
        pure_m = dist["Pure-Cutoff"]["mean_eff_bits"]
        top50 = dist["Aniso-W1"]["top50_eff_bits"]
        print(
            f"{bt:5.1f} | {bl:5.2f} | {'1/'+f'{2.0**bt:.2f}':>7s} | {iso_m:8.4f} | {ani_m:9.4f} | {ani_m - iso_m:+8.4f} | "
            f"{nobn_m:8.4f} | {pure_m:8.4f} | {top50:12.4f}"
        )

    print("\n" + "=" * 124)
    print("Z-SHAPE GSA + ALBRECHT-HENİNGER BKZ BLOK BOYUTU (β_saf) & 8-ÇEKİRDEK C11 BDD KUYRUK (r_tail = 24..40) TABLOSU")
    print("=" * 124)
    print(
        f"{'b_tot':>5s} | {'Model':<11s} | {'M_pool':>6s} | {'N_pool':>7s} | {'delta_0':>8s} | "
        f"{'β_saf':>6s} | {'β_r24':>6s} | {'β_r32':>6s} | {'β_r36':>6s} | {'β_r40':>6s} | {'Δβ(r36/40)':>11s}"
    )
    print("-" * 124)

    for bt, m_pool in level_cfg:
        bl = bt / 2.0
        dist = dist_cache[bt]
        entry = {
            "b_total": bt,
            "b_limb": bl,
            "pool_ratio": round(2.0 ** bt, 3),
            "M_opt": m_pool,
            "N_pool": int(round(m_pool * (2.0 ** bt))),
            "models": {},
        }
        for mname in ["Iso-sm4", "Aniso-W1", "Strict-NoBN", "Pure-Cutoff"]:
            req = solve_zshape_requirements(dist[mname]["sorted_gains"], bt, m_pool)
            t = req["c11_bdd_tails"]
            entry["models"][mname] = {
                "mean_eff_bits": dist[mname]["mean_eff_bits"],
                "top50_eff_bits": dist[mname]["top50_eff_bits"],
                "norm2_per_2d": dist[mname]["norm2_per_2d"],
                **req,
            }
            print(
                f"{bt:5.1f} | {mname:<11s} | {m_pool:6d} | {req['N_pool']:7,d} | {req['delta0_pure']:8.6f} | "
                f"{req['beta_pure']:6.1f} | {t['24']['beta_hyb']:6.1f} | {t['32']['beta_hyb']:6.1f} | "
                f"{t['36']['beta_hyb']:6.1f} | {t['40']['beta_hyb']:6.1f} | "
                f"-{t['36']['delta_beta']:4.1f}/-{t['40']['delta_beta']:4.1f}"
            )
        print("-" * 124)
        all_rows.append(entry)

    payload = {
        "experiment": "wall1_2bit_secp256k1_xpub_floor_theory",
        "log2_sig_d": round(LOG2_SIG_D, 4),
        "levels": all_rows,
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2, ensure_ascii=False), encoding="utf-8")
    print(f"\n[TAMAMLANDI] Teorik taban analizi kaydedildi -> {OUT_JSON}")


if __name__ == "__main__":
    main()
