#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Wall 1 — Gerçek 256-Bit secp256k1 + BIP-32 xpub (Sıfır Adres Tekrarı!)
2.5-Bit (1/5.66 İmza) ve 2.0-Bit (1/4 İmza — LİMB BAŞINA TEK 1 BİT!) Canlı Kırılım +
8-Çekirdek C11 BDD Ölçeklenme ve Kesin Fiziksel Taban (Kill-Switch) Deneyleri

İçerik:
  - Faz 0: 8-Çekirdek C11 BDD Kuyruk Enumeratörü Ölçeklenme Kıyaslaması (1, 2, 4, 8 çekirdek, Mnodes/s)
  - Faz 1 (Seviye 1 — 2.5-Bit, b_limb=1.25, 1/5.66 imza):
      6 bağımsız gerçek 256-bit secp256k1 + BIP-32 xpub kör anahtarı (M_pool=124, N_pool=701),
      Anizotropik Asal-Eksen Eisenstein Beyazlatma + Progressive BKZ + 8-Çekirdek C11 BDD
      (ve ilk 2 anahtarda smash4 İzotropik kafa-kafaya taban kıyası!).
  - Faz 2 (Seviye 2 — 2.0-Bit, b_limb=1.00, 1/4 imza — LİMB BAŞINA TEK 1 BİT!):
      4 bağımsız gerçek 256-bit secp256k1 + BIP-32 xpub kör anahtarı (M_pool=156, N_pool=624),
      Anizotropik Beyazlatma + Progressive BKZ + 8-Çekirdek C11 BDD
      (ve ilk 2 anahtarda smash4 İzotropik taban kıyası!).
  - Faz 3 (Dürüst Fiziksel Taban / Kill-Switch Sondaları):
      3A) 1.5-Bit (b_limb=0.75, 1/2.83 imza, M_pool=200, N_pool=566) — 2 kör anahtar
      3B) Dar-Havuz 2.0-Bit (M_pool=100, N_pool=400 toplam imza!) — 2 kör anahtar
      3C) Katı No-BN 2.0-Bit (M_pool=156, N_pool=624, SIFIR `bn` bit-uzunluğu, yalnız `nm<=T_cut` + `(s1,s2)`)
          — 2 kör anahtar (BKZ-50 + 8-çekirdek C11 r_tail=40 ile üstel duvar ölçümü!)

Her kurtarılan anahtarda %100 kesin doğrulama:
  assert d_found == d_master_true and curve.verify_key(d_found, P_master)

Çalıştırma:
  "/Users/roottoor/.local/bin/sage" -python run_25bit_and_2bit_floor.py
"""

from __future__ import annotations

import ctypes
import hashlib
import hmac
import json
import math
import multiprocessing as mp
import random
import struct
import time
from pathlib import Path

import numpy as np
from fpylll import BKZ, GSO, IntegerMatrix, LLL
from fpylll.algorithms.bkz2 import BKZReduction
from sage.all import ZZ

BASE_DIR = Path(__file__).resolve().parent
BRIDGE_PATH = BASE_DIR / "libhex_bdd_8core_bridge.dylib"
OUT_JSON_PATH = BASE_DIR / "live_25bit_and_2bit_results.json"

# ============================================================================
# 1. Gerçek 256-Bit secp256k1 + bitcoin/src/secp256k1 GLV + BIP-32 xpub
# ============================================================================

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_HALF_N = SECP_N // 2
SECP_G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)
SECP_BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
SECP_LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
SECP_A1 = 0x3086D221A7D46BCDE86C90E49284EB15
SECP_B1 = -0xE4437ED6010E88286F547FA90ABFE4C3
SECP_A2 = 0x114CA50F7A8E2F3F657C1108D9D44CFD8
SECP_B2 = 0x3086D221A7D46BCDE86C90E49284EB15
SECP_MINUS_B1 = 0xE4437ED6010E88286F547FA90ABFE4C3
SECP_MINUS_B2 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE8A280AC50774346DD765CDA83DB1562C
SECP_G1 = 0x3086D221A7D46BCDE86C90E49284EB153DAA8A1471E8CA7FE893209A45DBB031
SECP_G2 = 0xE4437ED6010E88286F547FA90ABFE4C4221208AC9DF506C61571B4AE8AC47F71


def to_limbs(x: int) -> list[int]:
    x = int(x)
    return [int((x >> (64 * i)) & ((1 << 64) - 1)) for i in range(4)]


def from_limbs(arr) -> int:
    return sum(int(arr[i]) << (64 * i) for i in range(4))


class Secp256k1Curve:
    def __init__(self):
        self.p = SECP_P
        self.n = SECP_N
        self.half_n = SECP_HALF_N
        self.G = SECP_G
        self.beta = SECP_BETA
        self.lam = SECP_LAM
        self.a1, self.b1 = SECP_A1, SECP_B1
        self.a2, self.b2 = SECP_A2, SECP_B2
        self._g_win = [None] * 16
        cur = (0, 1, 0)
        for i in range(1, 16):
            cur = self.jac_add_aff(cur, self.G)
            self._g_win[i] = self.jac_to_aff(cur)

        assert ZZ(self.p).is_prime(proof=True)
        assert ZZ(self.n).is_prime(proof=True)
        assert ((self.beta * self.G[0]) % self.p, self.G[1]) == self.mul_G(self.lam)

    def jac_double(self, P):
        X1, Y1, Z1 = P
        if Y1 == 0 or Z1 == 0:
            return (0, 1, 0)
        p = self.p
        A = (X1 * X1) % p
        B = (Y1 * Y1) % p
        C = (B * B) % p
        D = (2 * ((X1 + B) * (X1 + B) - A - C)) % p
        E = (3 * A) % p
        F = (E * E) % p
        X3 = (F - 2 * D) % p
        Y3 = (E * (D - X3) - 8 * C) % p
        Z3 = (2 * Y1 * Z1) % p
        return (X3, Y3, Z3)

    def jac_add_aff(self, P, Q):
        X1, Y1, Z1 = P
        if Z1 == 0:
            return (Q[0], Q[1], 1)
        p = self.p
        x2, y2 = Q
        Z1Z1 = (Z1 * Z1) % p
        U2 = (x2 * Z1Z1) % p
        S2 = (y2 * Z1 * Z1Z1) % p
        H = (U2 - X1) % p
        r = (S2 - Y1) % p
        if H == 0:
            return self.jac_double(P) if r == 0 else (0, 1, 0)
        HH = (H * H) % p
        HHH = (H * HH) % p
        V = (X1 * HH) % p
        X3 = (r * r - HHH - 2 * V) % p
        Y3 = (r * (V - X3) - Y1 * HHH) % p
        Z3 = (Z1 * H) % p
        return (X3, Y3, Z3)

    def jac_to_aff(self, P):
        X, Y, Z = P
        if Z == 0:
            return None
        p = self.p
        zinv = pow(int(Z), int(p - 2), int(p))
        z2 = (zinv * zinv) % p
        z3 = (z2 * zinv) % p
        return ((X * z2) % p, (Y * z3) % p)

    def ec_add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        return self.jac_to_aff(self.jac_add_aff((P[0], P[1], 1), Q))

    def mul_G(self, k):
        k = int(k) % self.n
        if k == 0:
            return None
        R = (0, 1, 0)
        for shift in range(252, -1, -4):
            if R[2] != 0:
                R = self.jac_double(R)
                R = self.jac_double(R)
                R = self.jac_double(R)
                R = self.jac_double(R)
            nib = (k >> shift) & 0xF
            if nib:
                R = self.jac_add_aff(R, self._g_win[nib])
        return self.jac_to_aff(R)

    def mul_point(self, k, P):
        k = int(k) % self.n
        if k == 0 or P is None:
            return None
        win = [None] * 16
        cur = (0, 1, 0)
        for i in range(1, 16):
            cur = self.jac_add_aff(cur, P)
            win[i] = self.jac_to_aff(cur)
        R = (0, 1, 0)
        for shift in range(252, -1, -4):
            if R[2] != 0:
                R = self.jac_double(R)
                R = self.jac_double(R)
                R = self.jac_double(R)
                R = self.jac_double(R)
            nib = (k >> shift) & 0xF
            if nib:
                R = self.jac_add_aff(R, win[nib])
        return self.jac_to_aff(R)

    def verify_key(self, d_cand, Q):
        d_cand = int(d_cand)
        return 0 < d_cand < self.n and self.mul_G(d_cand) == Q

    def ser_compressed(self, P):
        x, y = P
        return (b"\x02" if (int(y) & 1) == 0 else b"\x03") + int(x).to_bytes(32, "big")

    def bip32_tweak(self, P_master, chain_code, index):
        data = self.ser_compressed(P_master) + struct.pack(">I", int(index))
        I = hmac.new(chain_code, data, hashlib.sha512).digest()
        IL = int.from_bytes(I[:32], "big")
        return None if (IL == 0 or IL >= self.n) else IL

    def ecdsa_sign(self, d, k, z):
        R = self.mul_G(k)
        if R is None:
            return None
        r = int(R[0]) % self.n
        if r == 0:
            return None
        s = (pow(int(k), -1, self.n) * (int(z) + r * int(d))) % self.n
        return None if s == 0 else (r, s, int(z))

    def ecdsa_verify(self, Q, r, s, z):
        sinv = pow(int(s), -1, self.n)
        R = self.ec_add(self.mul_G((int(z) * sinv) % self.n), self.mul_point((int(r) * sinv) % self.n, Q))
        return R is not None and (int(R[0]) % self.n == int(r))

    def split_libsecp256k1(self, k):
        k = int(k) % self.n
        p1 = k * SECP_G1
        c1 = (p1 >> 384) + ((p1 >> 383) & 1)
        p2 = k * SECP_G2
        c2 = (p2 >> 384) + ((p2 >> 383) & 1)
        r2 = ((c1 * SECP_MINUS_B1) + (c2 * SECP_MINUS_B2)) % self.n
        r1 = (k - r2 * self.lam) % self.n
        return (r1 if r1 <= self.half_n else r1 - self.n), (r2 if r2 <= self.half_n else r2 - self.n)

    def split_voronoi_hex(self, k):
        k1, k2 = self.split_libsecp256k1(k)
        best = (k1, k2)
        best_nm = k1 * k1 - k1 * k2 + k2 * k2
        for d1 in (-1, 0, 1):
            for d2 in (-1, 0, 1):
                if d1 == 0 and d2 == 0:
                    continue
                t1 = k1 + d1 * self.a1 + d2 * self.a2
                t2 = k2 + d1 * self.b1 + d2 * self.b2
                nm = t1 * t1 - t1 * t2 + t2 * t2
                if nm < best_nm:
                    best_nm = nm
                    best = (t1, t2)
        return best


CURVE_GLOBAL: Secp256k1Curve | None = None
LIB_GLOBAL = None


# ============================================================================
# 2. BIP-32 xpub (Sıfır Adres Tekrarı!) + İzotropik / Anizotropik / No-BN İnşası
# ============================================================================

def generate_xpub_master(curve: Secp256k1Curve, tag: str):
    d_m = int.from_bytes(hashlib.sha256(f"wall1-dmaster-{tag}".encode()).digest(), "big") % (curve.n - 1) + 1
    cc = hashlib.sha256(f"wall1-chain-{tag}".encode()).digest()
    P_m = curve.mul_G(d_m)
    assert curve.verify_key(d_m, P_m)
    return d_m, P_m, cc


def sample_libsecp_eisenstein_pool(curve: Secp256k1Curve, b_limb: float, M_pool: int, seed: int):
    rng = random.Random(int(seed))
    N_pool = int(round(float(M_pool) * (2.0 ** (2.0 * float(b_limb)))))
    pool = []
    for idx in range(N_pool):
        k = rng.randrange(1, curve.n)
        r1, r2 = curve.split_libsecp256k1(k)
        nm = r1 * r1 - r1 * r2 + r2 * r2
        pool.append((nm, nm.bit_length(), idx, k, 1 if r1 >= 0 else -1, 1 if r2 >= 0 else -1))
    pool.sort(key=lambda x: x[0])
    sel = pool[:M_pool]
    return N_pool, [(idx, k, (bn, s1, s2)) for _nm, bn, idx, k, s1, s2 in sel]


def sign_xpub_zero_reuse(curve: Secp256k1Curve, d_master, P_master, chain_code, selected_nonces, seed_tag):
    rng = random.Random(int.from_bytes(hashlib.sha256(f"wall1-z-{seed_tag}".encode()).digest()[:8], "big"))
    public_sigs = []
    seen_pks = set()
    cursor = 0
    verified = 0
    for _orig, k, aux in selected_nonces:
        while True:
            idx = cursor
            cursor += 1
            tw = curve.bip32_tweak(P_master, chain_code, idx)
            if tw is None:
                continue
            d_child = (d_master + tw) % curve.n
            if d_child == 0:
                continue
            z = rng.randrange(1, curve.n)
            sig = curve.ecdsa_sign(d_child, k, z)
            if sig is None:
                continue
            r, s, z = sig
            P_child = curve.ec_add(P_master, curve.mul_G(tw))
            sp = curve.ser_compressed(P_child)
            assert sp not in seen_pks
            seen_pks.add(sp)
            if verified < 2:
                assert curve.ecdsa_verify(P_child, r, s, z)
                verified += 1
            public_sigs.append((idx, r, s, z, aux))
            break
    return public_sigs


def sector_annulus_stats(lo: float, hi: float, same_sign: bool):
    e_nm = 0.5 * (lo + hi)
    if hi <= lo * (1.0 + 1e-12):
        e_rho = math.sqrt(max(1.0, lo))
    else:
        e_rho = (2.0 / 3.0) * ((hi ** 1.5) - (lo ** 1.5)) / (hi - lo)
    alpha = (math.pi / 3.0) if same_sign else (math.pi / 6.0)
    mu_par = e_rho * (math.sin(alpha) / alpha)
    var_par = max(1.0, e_nm * (0.5 + math.sin(2.0 * alpha) / (4.0 * alpha)) - mu_par * mu_par)
    var_perp = max(1.0, e_nm * (0.5 - math.sin(2.0 * alpha) / (4.0 * alpha)))
    return mu_par, math.sqrt(var_par), math.sqrt(var_perp)


def build_homogeneous_lattice(curve: Secp256k1Curve, P_master, chain_code, public_sigs, b_limb: float, mode: str, M_use: int):
    """
    SIFIR gizli bilgi kullanarak homojen HNP kafesini (B0, t_vec) kurar:
      - mode == 'aniso': Wall-1 Anizotropik Asal-Eksen Eisenstein Beyazlatma (`(bn, s1, s2)`).
                         Yalnızca kamusal bilgi kazancına göre en keskin `M_use` bloğu seçer
                         (Z-shape'te kullanılmayan düz öneki atarak ~4x daha hızlı BKZ!).
      - mode == 'iso':   smash4 İzotropik Recentered (`(bn, s1, s2)`).
      - mode == 'nobn':  Katı No-BN: `bn` bit-uzunluğu HİÇ kullanılmaz (`lo=0, hi=T_cut`),
                         yalnızca `nm <= T_cut` + `(s1, s2)` işaretleri kullanılır!
    """
    sig_d = float(curve.n) / math.sqrt(12.0)
    T_cut = (math.sqrt(3.0) / (2.0 * math.pi)) * float(curve.n) / (2.0 ** (2.0 * float(b_limb)))
    items = []

    for idx, r, s, z, (bn, s1, s2) in public_sigs:
        tw = curve.bip32_tweak(P_master, chain_code, idx)
        sinv = pow(int(s), -1, curve.n)
        u = (sinv * (int(z) + int(r) * int(tw))) % curve.n
        a = (sinv * int(r)) % curve.n
        same = (s1 == s2)

        if mode in ("aniso", "nobn"):
            if mode == "aniso":
                lo = float(1 << (bn - 1))
                hi = min(float(1 << bn), T_cut * 1.02)
                if hi <= lo:
                    hi = float(1 << bn)
            else:
                lo = 0.0
                hi = T_cut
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
            items.append((gain, u_eff, a, ("aniso", W1, W2)))
        elif mode == "iso":
            lo = float(1 << (bn - 1))
            hi = min(float(1 << bn), T_cut * 1.02)
            if hi <= lo:
                hi = float(1 << bn)
            e_nm = 0.5 * (lo + hi)
            er_abs = (2.0 / 3.0) * ((hi ** 1.5) - (lo ** 1.5)) / max(1.0, hi - lo)
            if same:
                c_val = er_abs * (3.0 * math.sqrt(3.0) / (2.0 * math.pi))
                mu1, mu2 = int(round(s1 * c_val)), int(round(s2 * c_val))
                e_sq = e_nm * (4.0 / 3.0 + math.sqrt(3.0) / (2.0 * math.pi))
                sig_i = math.sqrt(max(1.0, e_sq - 2.0 * c_val * c_val) / 2.0)
                W = max(1, int(round(sig_d / sig_i)))
                gain = math.log2(float(curve.n) / (sig_i * sig_i))
                spec = ("square", W, 0)
            else:
                c_val = er_abs * (3.0 / (math.pi * math.sqrt(3.0)))
                mu1, mu2 = int(round(s1 * c_val)), int(round(s2 * c_val))
                sig_i = math.sqrt(max(1.0, e_nm - 3.0 * c_val * c_val) / 2.0)
                W = max(1, int(round(sig_d / (2.0 * sig_i))))
                W_s3 = max(1, int(round(W * math.sqrt(3.0))))
                gain = math.log2((math.sqrt(3.0) / 2.0) * float(curve.n) / (sig_i * sig_i))
                spec = ("hex", W, W_s3)
            u_eff = (u - (mu1 + mu2 * curve.lam)) % curve.n
            items.append((gain, u_eff, a, spec))
        else:
            raise ValueError(f"Unknown mode: {mode}")

    # En yüksek kamusal bilgi kazançlı M_use bloğu seç
    items.sort(key=lambda x: -x[0])
    sub = items[: min(M_use, len(items))]
    M = len(sub)
    D = 2 * M + 1
    B0 = IntegerMatrix(D, D)
    t_vec = [0] * D

    for i, (_g, u_eff, a, (kind, p1, p2)) in enumerate(sub):
        if kind == "aniso":
            mv = lambda x, y, W1=p1, W2=p2: (int(W1 * (x + y)), int(W2 * (x - y)))
        elif kind == "square":
            mv = lambda x, y, W=p1: (int(W * x), int(W * y))
        else:
            mv = lambda x, y, W=p1, Ws=p2: (int(2 * W * x - W * y), int(Ws * y))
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
    avg_gain = sum(x[0] for x in sub) / M
    return B0, t_vec, M, D, avg_gain


def run_c11_bdd_check(curve: Secp256k1Curve, lib, B0, t_vec, M: int, D: int, P_master, r_tail: int, max_nodes: int, n_threads: int):
    sig_d = float(curve.n) / math.sqrt(12.0)
    B_np = np.array([[float(B0[r, c]) / sig_d for c in range(D)] for r in range(D)], dtype=np.float64)
    Q_t, R = np.linalg.qr(B_np.T)
    signs = np.where(np.diag(R) < 0.0, -1.0, 1.0)
    Q_t *= signs[None, :]
    R *= signs[:, None]
    R_c = np.ascontiguousarray(R, dtype=np.float64)
    neg_t_sc = np.array([-float(x) / sig_d for x in t_vec], dtype=np.float64)
    y_c = np.ascontiguousarray(Q_t.T @ neg_t_sc, dtype=np.float64)

    dd_arr = (ctypes.c_uint64 * (4 * D))()
    for j in range(D):
        lm = to_limbs(int(B0[j, 2 * M]) % curve.n)
        for k in range(4):
            dd_arr[4 * j + k] = lm[k]
    hn_arr = (ctypes.c_uint64 * 4)(*to_limbs(curve.half_n))
    pmx_arr = (ctypes.c_uint64 * 4)(*to_limbs(P_master[0]))
    pmy_arr = (ctypes.c_uint64 * 4)(*to_limbs(P_master[1]))
    dout = (ctypes.c_uint64 * 4)()
    stats = (ctypes.c_uint64 * 6)()

    ok = lib.bdd_predicate_enum_solve_mt(
        ctypes.c_int(D),
        R_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        y_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        dd_arr, hn_arr, pmx_arr, pmy_arr,
        ctypes.c_int(int(r_tail)),
        ctypes.c_uint64(int(max_nodes)),
        ctypes.c_int(int(n_threads)),
        dout, stats,
    )
    d_rec = from_limbs(dout) if ok else 0
    return bool(ok), d_rec, {
        "nodes": int(stats[0]),
        "leaves": int(stats[1]),
        "ec_checks": int(stats[2]),
        "code": int(stats[3]),
        "c11_ms": round(stats[4] / 1000.0, 2),
        "tasks": int(stats[5]),
    }


def solve_progressive_bkz_c11(
    curve: Secp256k1Curve, lib, P_master, chain_code, public_sigs, b_limb: float,
    mode: str, M_use: int, bks, check_from_bs: int, r_tail_mid: int, r_tail_max: int,
    nodes_mid: int, nodes_max: int, n_threads: int, d_master_for_diag: int | None = None
):
    sig_d = float(curve.n) / math.sqrt(12.0)
    log2_sig_d = math.log2(sig_d)
    B0, t_vec, M, D, avg_gain = build_homogeneous_lattice(curve, P_master, chain_code, public_sigs, b_limb, mode, M_use)

    t0 = time.perf_counter()
    LLL.reduction(B0)
    G = GSO.Mat(B0, float_type="dpe")
    G.update_gso()
    bkz = BKZReduction(G)

    c11_ms_tot = 0.0
    tot_nodes = 0
    tot_ec = 0
    last_gap = None
    last_r_tail_min = None

    for idx_b, (bs, ml) in enumerate(bks):
        bkz(BKZ.Param(block_size=int(bs), strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT, max_loops=int(ml)))
        G.update_gso()
        g_val = 0.5 * math.log2(float(G.get_r(D - int(bs), D - int(bs))))
        last_gap = round(g_val - (log2_sig_d + 0.5 * math.log2(float(bs))), 3)
        last_r_tail_min = round(0.5 * math.log2(float(G.get_r(D - 1, D - 1))) - log2_sig_d, 3)

        if int(bs) < int(check_from_bs):
            continue

        is_last = (idx_b == len(bks) - 1)
        cur_rt = r_tail_max if is_last else r_tail_mid
        cur_mn = nodes_max if is_last else nodes_mid
        ok, d_rec, st = run_c11_bdd_check(curve, lib, B0, t_vec, M, D, P_master, cur_rt, cur_mn, n_threads)
        c11_ms_tot += st["c11_ms"]
        tot_nodes += st["nodes"]
        tot_ec += st["ec_checks"]
        if ok:
            assert curve.verify_key(d_rec, P_master)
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
                "r_D1_bits": last_r_tail_min,
                "M_use": M,
                "D": D,
                "avg_gain_bits": round(avg_gain, 3),
            }

    # Dürüst başarısızlık tanısı (kafes artık normu / Babai mesafesi — yalnızca FAIL raporlaması için!)
    diag_info = {}
    if d_master_for_diag is not None:
        # Son GSO profilinden D-36 ve D-1 kritik değerleri
        diag_info["r_D36_bits"] = round(0.5 * math.log2(float(G.get_r(D - 36, D - 36))) - log2_sig_d, 3)
        diag_info["r_D48_bits"] = round(0.5 * math.log2(float(G.get_r(D - 48, D - 48))) - log2_sig_d, 3)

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
        "r_D1_bits": last_r_tail_min,
        "M_use": M,
        "D": D,
        "avg_gain_bits": round(avg_gain, 3),
        "fail_diag": diag_info,
    }


def _init_worker():
    global LIB_GLOBAL
    LIB_GLOBAL = ctypes.CDLL(str(BRIDGE_PATH))


def _worker_job(job):
    (
        group_id, mode, b_limb, M_pool, M_use, bks, check_from_bs,
        r_tail_mid, r_tail_max, nodes_mid, nodes_max, n_threads, trial, seed
    ) = job
    curve = CURVE_GLOBAL
    lib = LIB_GLOBAL
    tag = f"{group_id}-b{b_limb}-M{M_pool}-t{trial}"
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
        f"  [{group_id:<18s} | {mode:<5s} | t={trial}] "
        f"{'KIRILDI' if out['recovered'] else 'DUVAR  '} | {out['method']:<28s} | "
        f"t={out['time_s']:6.2f}s (C11={out['c11_ms']:7.1f}ms, nd={out['c11_nodes']:9,d}, ec={out['c11_ec_checks']}) | "
        f"gap={out['gap']:+6.3f}",
        flush=True,
    )
    return out


# ============================================================================
# 3. Faz 0: 8-Çekirdek C11 BDD Paralel Ölçeklenme Testi (1 vs 2 vs 4 vs 8 Çekirdek)
# ============================================================================

def run_phase0_8core_scaling_benchmark(curve: Secp256k1Curve, lib) -> dict:
    print("\n" + "=" * 108)
    print("FAZ 0 — 8-ÇEKİRDEK C11 ROOT-NODE SHARDED BDD KUYRUK ENUMERATÖRÜ ÖLÇEKLENME KIYASLAMASI")
    print("=" * 108, flush=True)

    d_m, P_m, cc = generate_xpub_master(curve, "bench-8core-2bit")
    N_pool, sel = sample_libsecp_eisenstein_pool(curve, 1.00, 156, seed=888001)
    pub_sigs = sign_xpub_zero_reuse(curve, d_m, P_m, cc, sel, "bench-8core-2bit")
    B0, t_vec, M, D, _avg = build_homogeneous_lattice(curve, P_m, cc, pub_sigs, 1.00, "aniso", 88)
    LLL.reduction(B0)
    G = GSO.Mat(B0, float_type="dpe")
    G.update_gso()
    bkz = BKZReduction(G)
    bkz(BKZ.Param(block_size=24, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT, max_loops=4))
    G.update_gso()

    # Sabit bütçe (r_tail=36, 16M düğüm/tur) ile 1, 2, 4, 8 çekirdek tam düğüm/sn hızı!
    # Not: BKZ-24'te anahtar henüz bulunamayacağı için her çekirdek sayısı birebir aynı işi yapar!
    rows = []
    t1_ms = None
    print(f"  {'Çekirdek':>8s} | {'Düğüm':>12s} | {'Yaprak':>11s} | {'Süre (ms)':>10s} | {'Hız (Mnode/s)':>14s} | {'Hızlanma':>9s} | {'Görev':>6s}")
    print("  " + "-" * 84)
    for n_th in (1, 2, 4, 8):
        ok, _d, st = run_c11_bdd_check(curve, lib, B0, t_vec, M, D, P_m, 36, 12_000_000, n_th)
        mnodes_s = (st["nodes"] / 1e6) / max(1e-6, st["c11_ms"] / 1000.0)
        if n_th == 1:
            t1_ms = st["c11_ms"]
            rate1 = mnodes_s
        speedup_rate = mnodes_s / max(1e-9, rate1)
        speedup_wall = t1_ms / max(1e-9, st["c11_ms"])
        print(
            f"  {n_th:8d} | {st['nodes']:12,d} | {st['leaves']:11,d} | {st['c11_ms']:10.2f} | "
            f"{mnodes_s:14.2f} | {speedup_rate:8.2f}x | {st['tasks']:6d}"
        )
        rows.append({
            "n_threads": n_th,
            "nodes": st["nodes"],
            "leaves": st["leaves"],
            "c11_ms": st["c11_ms"],
            "mnodes_per_sec": round(mnodes_s, 2),
            "throughput_speedup": round(speedup_rate, 2),
            "wall_speedup": round(speedup_wall, 2),
            "prefix_tasks": st["tasks"],
            "found_early": ok,
        })
    return {"D": D, "r_tail": 36, "scaling": rows}


def summarize_group(rows: list[dict], title: str) -> dict:
    n = len(rows)
    wins = sum(1 for r in rows if r["recovered"])
    avg_s = round(sum(r["time_s"] for r in rows) / n, 2)
    avg_c11 = round(sum(r["c11_ms"] for r in rows) / n, 1)
    max_s = round(max(r["time_s"] for r in rows), 2)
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
        "avg_time_s": avg_s,
        "max_time_s": max_s,
        "avg_c11_ms": avg_c11,
        "methods": [r["method"] for r in rows],
        "trial_details": rows,
    }


def main():
    global CURVE_GLOBAL
    t_all = time.perf_counter()
    print("=" * 108)
    print("WALL 1 — GERÇEK 256-BİT secp256k1 + BIP-32 xpub: 2.5-BİT & 2.0-BİT (1/4 İMZA!) CANLI KIRILIM SUİTİ")
    print("=" * 108, flush=True)

    curve = Secp256k1Curve()
    CURVE_GLOBAL = curve
    lib_main = ctypes.CDLL(str(BRIDGE_PATH))

    # Faz 0: 8-çekirdek C11 ölçeklenme ölçümü (~12s)
    phase0 = run_phase0_8core_scaling_benchmark(curve, lib_main)

    # Faz 1 + Faz 2: 2.5-bit (6 anahtar) + 2.0-bit (4 anahtar) + Iso taban kıyası (2+2 anahtar)
    print("\n" + "=" * 108)
    print("FAZ 1 & FAZ 2 — CANLI 256-BİT secp256k1 + BIP-32 xpub: 2.5-BİT (6 ANAHTAR) & 2.0-BİT (4 ANAHTAR)")
    print("=" * 108, flush=True)

    jobs_main = []
    # Önce uzun olabilecek Iso tabanlarını ve 2.0-bit işlerini koy (load balancing!)
    for t in range(4):
        jobs_main.append((
            "L2_2.0bit_aniso", "aniso", 1.00, 156, 88,
            ((16, 4), (24, 5), (34, 5), (42, 5), (48, 5), (54, 4)),
            34, 32, 40, 12_000_000, 32_000_000, 4, t, 202600 + t,
        ))
    for t in range(6):
        jobs_main.append((
            "L1_2.5bit_aniso", "aniso", 1.25, 124, 88,
            ((16, 4), (24, 5), (34, 5), (42, 5), (48, 5), (54, 4)),
            34, 32, 36, 12_000_000, 28_000_000, 4, t, 252600 + t,
        ))
    # Kafa-kafaya smash4 İzotropik taban kıyası (aynı tohumların ilk 2'si!)
    for t in range(2):
        jobs_main.append((
            "L2_2.0bit_iso_sm4", "iso", 1.00, 156, 96,
            ((16, 4), (24, 5), (34, 5), (42, 5), (48, 5)),
            42, 32, 36, 12_000_000, 24_000_000, 4, t, 202600 + t,
        ))
    for t in range(2):
        jobs_main.append((
            "L1_2.5bit_iso_sm4", "iso", 1.25, 124, 96,
            ((16, 4), (24, 5), (34, 5), (42, 5), (48, 5)),
            42, 32, 36, 12_000_000, 24_000_000, 4, t, 252600 + t,
        ))

    ctx = mp.get_context("fork")
    t_p12 = time.perf_counter()
    with ctx.Pool(4, initializer=_init_worker) as pool:
        res_main = pool.map(_worker_job, jobs_main, chunksize=1)
    p12_wall = round(time.perf_counter() - t_p12, 2)

    # Faz 3: Dürüst Fiziksel Taban / Kill-Switch Sondaları
    print("\n" + "=" * 108)
    print("FAZ 3 — FİZİKSEL TABAN & KILL-SWITCH SONDALARI (1.5-BİT / DAR-HAVUZ N=400 / KATI NO-BN 2.0-BİT)")
    print("=" * 108, flush=True)

    jobs_probes = []
    # 3A: 1.5-bit (b_limb=0.75, 1/2.83 imza, M_pool=200, N_pool=566) — 2 kör anahtar
    for t in range(2):
        jobs_probes.append((
            "P3A_1.5bit_aniso", "aniso", 0.75, 200, 92,
            ((16, 4), (24, 5), (34, 5), (42, 5), (48, 5)),
            34, 32, 40, 12_000_000, 32_000_000, 4, t, 152600 + t,
        ))
    # 3B: Dar-Havuz 2.0-bit (M_pool=100, N_pool=400 toplam imza!!) — 2 kör anahtar
    for t in range(2):
        jobs_probes.append((
            "P3B_2.0bit_N400", "aniso", 1.00, 100, 88,
            ((16, 4), (24, 5), (34, 5), (42, 5), (48, 5)),
            34, 32, 40, 12_000_000, 32_000_000, 4, t, 402600 + t,
        ))
    # 3C: Katı No-BN 2.0-bit (M_pool=156, N_pool=624, SIFIR bn bit-uzunluğu!) — 2 kör anahtar
    # Not: No-BN'de bn merdiveni olmadığı için tüm D=193 boyut aktif; BKZ-42 + r_tail=40 ile
    # üstel duvarın kesin artık norm açığı (`gap`, `r_D36`, `r_D1`) hızlıca ölçülür!
    for t in range(2):
        jobs_probes.append((
            "P3C_2.0bit_NoBN", "nobn", 1.00, 156, 96,
            ((16, 4), (24, 4), (34, 4), (42, 4)),
            42, 32, 40, 8_000_000, 24_000_000, 4, t, 202600 + t,
        ))
    # 3D: Ultra-Dar-Havuz 2.0-bit (M_pool=70, N_pool=280 toplam imza!) — 2 kör anahtar
    for t in range(2):
        jobs_probes.append((
            "P3D_2.0bit_N280", "aniso", 1.00, 70, 70,
            ((16, 4), (24, 5), (34, 5), (42, 5), (48, 5)),
            34, 32, 40, 12_000_000, 32_000_000, 4, t, 282600 + t,
        ))

    t_p3 = time.perf_counter()
    with ctx.Pool(4, initializer=_init_worker) as pool:
        res_probes = pool.map(_worker_job, jobs_probes, chunksize=1)
    p3_wall = round(time.perf_counter() - t_p3, 2)

    all_res = res_main + res_probes
    grouped = {}
    for r in all_res:
        grouped.setdefault(r["group"], []).append(r)
    for k in grouped:
        grouped[k].sort(key=lambda x: x["trial"])

    order = [
        ("L1_2.5bit_aniso",   "Seviye 1: 2.5-bit (1/5.66) Aniso-W1"),
        ("L1_2.5bit_iso_sm4", "Seviye 1: 2.5-bit (1/5.66) Iso-sm4"),
        ("L2_2.0bit_aniso",   "Seviye 2: 2.0-bit (1/4, 1b/limb) Aniso-W1"),
        ("L2_2.0bit_iso_sm4", "Seviye 2: 2.0-bit (1/4, 1b/limb) Iso-sm4"),
        ("P3A_1.5bit_aniso",  "Sonda 3A: 1.5-bit (1/2.83) Aniso-W1"),
        ("P3B_2.0bit_N400",   "Sonda 3B: 2.0-bit Dar-Havuz (N=400) Aniso"),
        ("P3D_2.0bit_N280",   "Sonda 3D: 2.0-bit Ultra-Dar (N=280) Aniso"),
        ("P3C_2.0bit_NoBN",   "Sonda 3C: 2.0-bit Katı No-BN (bn=YOK)"),
    ]

    print("\n" + "=" * 116)
    print("GENEL ÖZET TABLOSU — GERÇEK 256-BİT secp256k1 + BIP-32 xpub (SIFIR ADRES TEKRARI, %100 ASSERT)")
    print("=" * 116)
    print(f"  {'Senaryo':<42s} | {'M_p (M_u)':>9s} | {'N_pool':>6s} | {'Başarı':>13s} | {'Ort. Süre':>9s} | {'C11 ms':>8s}")
    print("  " + "-" * 102)
    summaries = {}
    for gid, title in order:
        if gid not in grouped:
            continue
        s = summarize_group(grouped[gid], title)
        summaries[gid] = s
        print(
            f"  {title:<42s} | {s['M_pool']:3d} ({s['M_use']:3d}) | {s['N_pool']:6,d} | "
            f"{s['wins']:2d}/{s['trials']:<2d} ({s['rate_pct']:5.1f}%) | {s['avg_time_s']:7.2f} s | {s['avg_c11_ms']:8.1f}"
        )

    report = {
        "experiment": "wall1_2bit_secp256k1_xpub_floor",
        "elapsed_total_s": round(time.perf_counter() - t_all, 2),
        "phase12_wall_s": p12_wall,
        "phase3_wall_s": p3_wall,
        "phase0_8core_scaling": phase0,
        "summaries": summaries,
    }
    OUT_JSON_PATH.write_text(json.dumps(report, indent=2, ensure_ascii=False), encoding="utf-8")
    print(f"\n[TAMAMLANDI] Toplam duvar süresi: {report['elapsed_total_s']}s -> {OUT_JSON_PATH}", flush=True)


if __name__ == "__main__":
    main()
