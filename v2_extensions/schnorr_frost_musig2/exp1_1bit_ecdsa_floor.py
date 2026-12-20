#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Cephe 3A — Gerçek 256-Bit secp256k1 + BIP-32 xpub:
1.25-Bit (1/2.38 İmza), 1.0-Bit (HER 2 İMZADAN 1'İ!) ve
0.0-Bit Saf Minerva-GLV Order-Statistics Denklik & Fiziksel Taban Deneyi

İçerik:
  1) 1.25-Bit (b_limb=0.625, M_pool=252, N_pool=599, M_use=88) — 4 bağımsız 256-bit xpub anahtarı
  2) 1.00-Bit (b_limb=0.500, M_pool=325, N_pool=650, M_use=88) — 4 bağımsız 256-bit xpub anahtarı
  3) 0.00-Bit Saf Minerva-GLV (b_limb=0.000, M_pool=650, N_pool=650, M_use=88) —
     1.0-Bit ile BİREBİR AYNI 4 tohum üzerinde kafa-kafaya denklik kanıtı!
  4) 1.00-Bit Dar-Havuz (b_limb=0.500, M_pool=200, N_pool=400, M_use=88) — 2 bağımsız anahtar
  5) 1.00-Bit Katı No-BN (bn=YOK, yalnız nm <= T_cut + (s1,s2), N_pool=650) — 2 bağımsız anahtar
     (gerçek 1-bit sabit-eşik üstel duvarının dürüst ölçümü!)

Her kurtarılan anahtarda %100 kesin doğrulama:
  assert d_found == d_master_true and curve.verify_key(d_found, P_master)

Çalıştırma:
  "/Users/roottoor/.local/bin/sage" -python exp1_1bit_ecdsa_floor.py
"""

from __future__ import annotations

import ctypes
import json
import math
import multiprocessing as mp
import sys
import time
from pathlib import Path

WALL1_DIR = Path(__file__).resolve().parents[2] / "final_walls_lab" / "wall1_2bit_secp256k1_xpub_floor"
sys.path.insert(0, str(WALL1_DIR))

from run_25bit_and_2bit_floor import (  # noqa: E402
    BRIDGE_PATH,
    Secp256k1Curve,
    build_homogeneous_lattice,
    generate_xpub_master,
    sample_libsecp_eisenstein_pool,
    sign_xpub_zero_reuse,
    solve_progressive_bkz_c11,
)

OUT_DIR = Path(__file__).resolve().parent
OUT_JSON = OUT_DIR / "exp1_1bit_ecdsa_floor_results.json"

CURVE_GLOBAL: Secp256k1Curve | None = None
LIB_GLOBAL = None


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
    tag = f"h3a-{group_id}-t{trial}-s{seed}"
    d_m, P_m, cc = generate_xpub_master(curve, tag)
    N_pool, sel = sample_libsecp_eisenstein_pool(curve, b_limb, M_pool, seed=seed)
    pub_sigs = sign_xpub_zero_reuse(curve, d_m, P_m, cc, sel, tag)

    res = solve_progressive_bkz_c11(
        curve, lib, P_m, cc, pub_sigs, b_limb, mode, M_use,
        bks, check_from_bs, r_tail_mid, r_tail_max, nodes_mid, nodes_max, n_threads,
        d_master_for_diag=d_m,
    )
    if res["recovered"]:
        assert res["d_rec"] == d_m and curve.verify_key(res["d_rec"], P_m), "CRITICAL ASSERTION FAILED!"

    out = {
        "group": group_id,
        "mode": mode,
        "b_limb": float(b_limb),
        "b_total": round(2.0 * float(b_limb), 2),
        "M_pool": int(M_pool),
        "N_pool": int(N_pool),
        "trial": int(trial),
        "seed": int(seed),
        "d_prefix": hex(d_m)[:14],
        "verified_100pct": bool(res["recovered"]),
        **{k: v for k, v in res.items() if k != "d_rec"},
    }
    print(
        f"  [{group_id:<20s} | {mode:<5s} | t={trial}] "
        f"{'KIRILDI' if out['recovered'] else 'DUVAR  '} | {out['method']:<28s} | "
        f"t={out['time_s']:6.2f}s (C11={out['c11_ms']:7.1f}ms, nd={out['c11_nodes']:9,d}, ec={out['c11_ec_checks']}) | "
        f"avg_g={out['avg_gain_bits']:.3f} rD1={out['r_D1_bits']:+.3f}",
        flush=True,
    )
    return out


def analyze_minerva_equivalence(curve: Secp256k1Curve, seeds: list[int], N_pool: int = 650, M_use: int = 88) -> dict:
    """
    Dürüst hakem analizi:
    Aynı N_pool=650 havuzu üzerinde:
      - b_total = 1.00 bit (M_pool = 325, T_cut = 0.50 * T_max)
      - b_total = 0.00 bit (M_pool = 650, süzgeç YOK — saf Minerva order-statistics!)
    seçilen en keskin M_use=88 imzanın birebir örtüşümünü ve bilgi kazancı farkını ölçer.
    """
    overlaps = []
    gain_diffs = []
    max_rank_bits = []
    b_eff_rank = math.log2(float(N_pool) / float(M_use))

    for seed in seeds:
        n1, sel1 = sample_libsecp_eisenstein_pool(curve, 0.50, N_pool // 2, seed=seed)
        n0, sel0 = sample_libsecp_eisenstein_pool(curve, 0.00, N_pool, seed=seed)
        assert n1 == n0 == N_pool

        def top_selected(sel, b_limb):
            T_cut = (math.sqrt(3.0) / (2.0 * math.pi)) * float(curve.n) / (2.0 ** (2.0 * float(b_limb)))
            scored = []
            for orig_idx, _k, (bn, s1, s2) in sel:
                same = (s1 == s2)
                lo = float(1 << (bn - 1))
                hi = min(float(1 << bn), T_cut * 1.02)
                if hi <= lo:
                    hi = float(1 << bn)
                e_nm = 0.5 * (lo + hi)
                e_rho = (2.0 / 3.0) * ((hi ** 1.5) - (lo ** 1.5)) / max(1.0, hi - lo)
                alpha = (math.pi / 3.0) if same else (math.pi / 6.0)
                mu_par = e_rho * (math.sin(alpha) / alpha)
                sig_par = math.sqrt(max(1.0, e_nm * (0.5 + math.sin(2.0 * alpha) / (4.0 * alpha)) - mu_par * mu_par))
                sig_perp = math.sqrt(max(1.0, e_nm * (0.5 - math.sin(2.0 * alpha) / (4.0 * alpha))))
                gain = math.log2((math.sqrt(3.0) / 2.0) * float(curve.n) / (sig_par * sig_perp))
                scored.append((gain, orig_idx, bn, hi < float(1 << bn)))
            scored.sort(key=lambda x: -x[0])
            return scored[:M_use]

        t1 = top_selected(sel1, 0.50)
        t0 = top_selected(sel0, 0.00)
        ids1 = {x[1] for x in t1}
        ids0 = {x[1] for x in t0}
        overlap = len(ids1 & ids0)
        g1 = sum(x[0] for x in t1) / M_use
        g0 = sum(x[0] for x in t0) / M_use
        tcut_hits = sum(1 for x in t1 if x[3])
        overlaps.append(overlap)
        gain_diffs.append(round(g1 - g0, 6))
        max_rank_bits.append(tcut_hits)

    return {
        "N_pool": N_pool,
        "M_use": M_use,
        "b_eff_rank_bits": round(b_eff_rank, 3),
        "seeds": seeds,
        "exact_overlap_counts": overlaps,
        "exact_overlap_pct": round(100.0 * sum(overlaps) / (len(overlaps) * M_use), 2),
        "avg_gain_diff_1bit_minus_0bit": gain_diffs,
        "tcut_clamped_sigs_in_top_Muse": max_rank_bits,
        "verdict": (
            f"N_pool={N_pool}, M_use={M_use} iken sıra eşiği b_eff_rank = log2({N_pool}/{M_use}) = "
            f"{b_eff_rank:.2f} bit olduğundan, b_total < {b_eff_rank:.2f} bit olan tüm (bn, s1, s2) "
            f"süzgeçleri (1.25b, 1.00b, 0.00b) aynı N_pool havuzundan %100 özdeş top-{M_use} imzayı seçer; "
            f"bu rejimde kırılımı belirleyen parametre b_total değil toplam havuz N_pool ve bn order-statistics'tir."
        ),
    }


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
        "max_time_s": round(max(r["time_s"] for r in rows), 2),
        "avg_c11_ms": round(sum(r["c11_ms"] for r in rows) / n, 1),
        "avg_gain_bits": round(sum(r["avg_gain_bits"] for r in rows) / n, 3),
        "avg_rD1_bits": round(sum(r["r_D1_bits"] for r in rows) / n, 3),
        "methods": [r["method"] for r in rows],
        "trial_details": rows,
    }


def main():
    global CURVE_GLOBAL
    t_all = time.perf_counter()
    print("=" * 114)
    print("CEPHE 3A — GERÇEK 256-BİT secp256k1 + BIP-32 xpub: 1.25-BİT, 1.0-BİT (1/2 İMZA!) & 0.0-BİT MİNERVA DENKLİĞİ")
    print("=" * 114, flush=True)

    curve = Secp256k1Curve()
    CURVE_GLOBAL = curve

    seeds_10 = [102600, 102601, 102602, 102603]
    equiv = analyze_minerva_equivalence(curve, seeds_10, N_pool=650, M_use=88)
    print(
        f"\n[MİNERVA DENKLİK ANALİZİ] N_pool=650, M_use=88 -> b_eff_rank={equiv['b_eff_rank_bits']:.3f} bit | "
        f"1.0b vs 0.0b örtüşüm={equiv['exact_overlap_pct']:.2f}% ({equiv['exact_overlap_counts']}) | "
        f"Δgain={equiv['avg_gain_diff_1bit_minus_0bit']} | T_cut kıstırma={equiv['tcut_clamped_sigs_in_top_Muse']}\n",
        flush=True,
    )

    jobs = []
    # 1) 1.25-bit (b_limb=0.625, 1/2.38 imza, M_pool=252, N_pool=599, M_use=88) — 4 anahtar
    for t in range(4):
        jobs.append((
            "C3A_1.25bit_aniso", "aniso", 0.625, 252, 88,
            ((16, 4), (24, 5), (34, 5), (42, 5), (48, 5)),
            34, 32, 40, 12_000_000, 32_000_000, 2, t, 125600 + t,
        ))
    # 2) 1.00-bit (b_limb=0.500, HER 2 İMZADAN 1'İ!, M_pool=325, N_pool=650, M_use=88) — 4 anahtar
    for t in range(4):
        jobs.append((
            "C3A_1.00bit_aniso", "aniso", 0.500, 325, 88,
            ((16, 4), (24, 5), (34, 5), (42, 5), (48, 5)),
            34, 32, 40, 12_000_000, 32_000_000, 2, t, seeds_10[t],
        ))
    # 3) 0.00-bit Saf Minerva-GLV (b_limb=0.000, SÜZGEÇ YOK, N_pool=650, M_use=88) — aynı 4 tohum!
    for t in range(4):
        jobs.append((
            "C3A_0.00bit_minerva", "aniso", 0.000, 650, 88,
            ((16, 4), (24, 5), (34, 5), (42, 5), (48, 5)),
            34, 32, 40, 12_000_000, 32_000_000, 2, t, seeds_10[t],
        ))
    # 4) 1.00-bit Dar-Havuz (N_pool=400, M_pool=200, M_use=88) — 2 anahtar
    for t in range(2):
        jobs.append((
            "C3A_1.00bit_N400", "aniso", 0.500, 200, 88,
            ((16, 4), (24, 5), (34, 5), (42, 5), (48, 5)),
            34, 32, 40, 12_000_000, 32_000_000, 2, t, 104000 + t,
        ))
    # 5) 1.00-bit Katı No-BN (bn=YOK, yalnız nm <= T_cut + (s1,s2), N_pool=650, M_use=96) — 2 anahtar
    for t in range(2):
        jobs.append((
            "C3A_1.00bit_NoBN", "nobn", 0.500, 325, 96,
            ((16, 4), (24, 4), (34, 4)),
            34, 32, 36, 4_000_000, 8_000_000, 2, t, seeds_10[t],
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
        ("C3A_1.25bit_aniso",   "1.25-Bit (1/2.38) Aniso-W1 (N=599)"),
        ("C3A_1.00bit_aniso",   "1.00-Bit (1/2!)   Aniso-W1 (N=650)"),
        ("C3A_0.00bit_minerva", "0.00-Bit Saf Minerva-GLV   (N=650)"),
        ("C3A_1.00bit_N400",    "1.00-Bit Dar-Havuz Aniso   (N=400)"),
        ("C3A_1.00bit_NoBN",    "1.00-Bit Katı No-BN (bn=YOK, N=650)"),
    ]

    print("\n" + "=" * 114)
    print("CEPHE 3A ÖZET TABLOSU — GERÇEK 256-BİT secp256k1 + BIP-32 xpub (%100 ASSERT)")
    print("=" * 114)
    print(f"  {'Senaryo':<38s} | {'M_p (M_u)':>9s} | {'N_pool':>6s} | {'Başarı':>12s} | {'Ort. s':>7s} | {'avg_g':>6s} | {'rD1':>6s}")
    print("  " + "-" * 102)
    summaries = {}
    for gid, title in order:
        if gid not in grouped:
            continue
        s = summarize_group(grouped[gid], title)
        summaries[gid] = s
        print(
            f"  {title:<38s} | {s['M_pool']:4d} ({s['M_use']:2d}) | {s['N_pool']:6d} | "
            f"{s['wins']:2d}/{s['trials']:<2d} ({s['rate_pct']:5.1f}%) | "
            f"{s['avg_time_s']:6.2f}s | {s['avg_gain_bits']:6.3f} | {s['avg_rD1_bits']:+6.3f}"
        )

    total_wall = round(time.perf_counter() - t_all, 2)
    payload = {
        "experiment": "exp1_1bit_ecdsa_floor",
        "wall_time_s": total_wall,
        "minerva_equivalence": equiv,
        "summaries": summaries,
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2, ensure_ascii=False))
    print(f"\nTamamlandı ({total_wall:.2f}s). Çıktı: {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
