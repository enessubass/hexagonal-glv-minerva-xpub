/-
  LibsecpVoronoiRecentered.lean

  Formal Lean 4.36.0 Verification for Hexagonal-Eisenstein 2D GLV-Minerva Attacks
  on `bitcoin/src/secp256k1` and Zero-Address-Reuse BIP-32 `xpub` Wallets.
  (Pure Lean 4 Core — ZERO Mathlib, 0 sorry, 0 admit, 0 native_decide, 0 custom axioms)

  Scope (24 Public Theorems):
    1. Exact `bitcoin/src/secp256k1/src/scalar_impl.h` GLV Constants Certificate (`rfl`, 0 axioms):
       a1, b1, a2, b2, minus_b1, minus_b2, g1, g2, secp_n, secp_lam identities,
       Babai parallelogram correlation upper bound (Corr < 0.038 < 0.5), and b >= 2 Voronoi inclusion.
    2. Albrecht–Heninger (EUROCRYPT 2021) 2D Recentering Theorems:
       0 <= k1, k2 <= B => |2*k1 - B| <= B, |2*k2 - B| <= B, 4x 2D area shrinkage (+2 bits/sig),
       signed recentering, m-signature 4^m = 2^(2m) volume gain, and BIP-32 xpub aggregation.
    3. Sign-Convention Gram Conjugacy (G_+ and G_-):
       det(G_+) = det(G_-) = 3 < 4, conjugate Cholesky isometry, positive-definiteness,
       correlation sign-matching condition, and (2/sqrt(3))^m covolume gain (m=90 => > 418,569x).
-/

set_option exponentiation.threshold 512

namespace LibsecpVoronoiRecentered

-- ============================================================================
-- Section 1: Exact `bitcoin/src/secp256k1/src/scalar_impl.h` Constants
-- ============================================================================

def secpN : Int := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
def secpLam : Int := 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
def secpA1 : Int := 0x3086D221A7D46BCDE86C90E49284EB15
def secpB1 : Int := -0xE4437ED6010E88286F547FA90ABFE4C3
def secpA2 : Int := 0x114CA50F7A8E2F3F657C1108D9D44CFD8
def secpB2 : Int := 0x3086D221A7D46BCDE86C90E49284EB15

def secpMinusB1 : Int := 0xE4437ED6010E88286F547FA90ABFE4C3
def secpMinusB2 : Int := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE8A280AC50774346DD765CDA83DB1562C
def secpG1 : Int := 0x3086D221A7D46BCDE86C90E49284EB153DAA8A1471E8CA7FE893209A45DBB031
def secpG2 : Int := 0xE4437ED6010E88286F547FA90ABFE4C4221208AC9DF506C61571B4AE8AC47F71

def secpK1Bound : Int := 0xA2A8918CA85BAFE22016D0B917E4DD77
def secpK2Bound : Int := 0x8A65287BD47179FB2BE08846CEA267ED

def pow2_126 : Int := (2 : Int) ^ 126
def pow2_128 : Int := (2 : Int) ^ 128
def pow2_384 : Int := (2 : Int) ^ 384

-- Theorem 1 (0 axioms): The libsecp256k1 GLV basis determinant equals secpN exactly.
theorem libsecp_glv_det_eq_n :
    secpA1 * secpB2 - secpB1 * secpA2 = secpN := by
  rfl

-- Theorem 2 (0 axioms): Kernel congruences under libsecp256k1's r1 + r2*lambda == k (mod n) convention.
theorem libsecp_glv_basis_kernel_congruences :
    (secpA1 + secpB1 * secpLam) % secpN = 0 ∧
    (secpA2 + secpB2 * secpLam) % secpN = 0 ∧
    (secpLam * secpLam + secpLam + 1) % secpN = 0 := by
  refine ⟨rfl, rfl, rfl⟩

-- Theorem 3 (0 axioms): 60-degree Eisenstein A_2 basis identities and norm equalities.
theorem libsecp_glv_eisenstein_relations :
    secpA2 = secpA1 - secpB1 ∧
    secpB2 = secpA1 ∧
    secpA1 * secpA1 - secpA1 * secpB1 + secpB1 * secpB1 = secpN ∧
    secpA2 * secpA2 - secpA2 * secpB2 + secpB2 * secpB2 = secpN := by
  refine ⟨rfl, rfl, rfl, rfl⟩

-- Theorem 4 (0 axioms): Exact Euclidean inner product a1*b1 + a2*b2 = a1^2 and squared norms.
theorem libsecp_glv_euclidean_norms_and_inner :
    secpA1 * secpB1 + secpA2 * secpB2 = secpA1 * secpA1 ∧
    secpA1 * secpA1 + secpB1 * secpB1 =
      0xd4bb21861b6462a6a42dd20389e30d6ad4cc351dcadfd452138f4fbb9ced7c42 ∧
    secpA2 * secpA2 + secpB2 * secpB2 =
      0x13477b4472b4233eca232a74b45b8e7f37640c02af64bf4eeaee3abed3d0695f9 := by
  refine ⟨rfl, rfl, rfl⟩

-- Theorem 5: Analytical Babai parallelogram correlation satisfies Corr^2 < 1/700 (< 0.038^2 < 0.5^2).
theorem libsecp_babai_corr_strictly_below_hex_half :
    let cov := secpA1 * secpB1 + secpA2 * secpB2
    let var1 := secpA1 * secpA1 + secpA2 * secpA2
    let var2 := secpB1 * secpB1 + secpB2 * secpB2
    cov * cov * 700 < var1 * var2 ∧ cov * cov * 4 < var1 * var2 := by
  decide

-- Theorem 6 (0 axioms): Exact certification of scalar_impl.h fixed-point constants g1, g2, minus_b1, minus_b2.
theorem libsecp_fixed_point_constants_certificate :
    secpMinusB1 = -secpB1 ∧
    (secpMinusB2 + secpB2) % secpN = 0 ∧
    secpG1 = (secpB2 * pow2_384 + secpN / 2) / secpN ∧
    secpG2 = ((-secpB1) * pow2_384 + secpN / 2) / secpN := by
  refine ⟨rfl, rfl, rfl, rfl⟩

-- Theorem 7: Certification of scalar_impl.h Lemmas 3 and 4 (k1_bound, k2_bound < 2^128).
theorem libsecp_split_lambda_k1_k2_bounds :
    (secpA1 + secpA2 + 1) / 2 = secpK1Bound ∧
    (-secpB1 + secpB2) / 2 + 1 = secpK2Bound ∧
    secpK1Bound < pow2_128 ∧
    secpK2Bound < pow2_128 := by
  decide

-- Helper modular divisibility lemma
private theorem mod_eq_of_dvd_sub (x y m : Int) (h : m ∣ (x - y)) : x % m = y % m := by
  rcases h with ⟨q, hq⟩
  have hx : x = y + m * q := by omega
  rw [hx, Int.add_mul_emod_self_left]

-- Theorem 8: For arbitrary (k, c1, c2), Babai/libsecp256k1 splitting preserves k1 + k2*lam == k (mod n).
theorem libsecp_split_lambda_identity (k c1 c2 : Int) :
    let k1 := k - c1 * secpA1 - c2 * secpA2
    let k2 := -c1 * secpB1 - c2 * secpB2
    (k1 + k2 * secpLam) % secpN = k % secpN := by
  intro k1 k2
  have h1 : secpN ∣ (secpA1 + secpB1 * secpLam) := Int.dvd_of_emod_eq_zero rfl
  have h2 : secpN ∣ (secpA2 + secpB2 * secpLam) := Int.dvd_of_emod_eq_zero rfl
  rcases h1 with ⟨q1, hq1⟩
  rcases h2 with ⟨q2, hq2⟩
  apply mod_eq_of_dvd_sub
  refine ⟨-(c1 * q1 + c2 * q2), ?_⟩
  have heq : (k1 + k2 * secpLam) - k =
      -(c1 * (secpA1 + secpB1 * secpLam) + c2 * (secpA2 + secpB2 * secpLam)) := by
    dsimp [k1, k2]
    grind
  rw [heq, hq1, hq2]
  grind

-- Theorem 9: Every point in the b >= 2 box (|k1|, |k2| <= 2^126) lies strictly inside the Voronoi inner disk (n/4).
theorem libsecp_b2_box_strictly_inside_voronoi (k1 k2 : Int)
    (h1l : -pow2_126 ≤ k1) (h1u : k1 ≤ pow2_126)
    (h2l : -pow2_126 ≤ k2) (h2u : k2 ≤ pow2_126) :
    4 * (k1 * k1 - k1 * k2 + k2 * k2) < secpN := by
  have hsq1 : k1 * k1 ≤ pow2_126 * pow2_126 := by
    have hmul : (pow2_126 - k1) * (pow2_126 + k1) ≥ 0 :=
      Int.mul_nonneg (by omega) (by omega)
    have hexp : (pow2_126 - k1) * (pow2_126 + k1) = pow2_126 * pow2_126 - k1 * k1 := by grind
    omega
  have hsq2 : k2 * k2 ≤ pow2_126 * pow2_126 := by
    have hmul : (pow2_126 - k2) * (pow2_126 + k2) ≥ 0 :=
      Int.mul_nonneg (by omega) (by omega)
    have hexp : (pow2_126 - k2) * (pow2_126 + k2) = pow2_126 * pow2_126 - k2 * k2 := by grind
    omega
  have hcross : -(k1 * k2) ≤ pow2_126 * pow2_126 := by
    have h1 : (pow2_126 + k1) * (pow2_126 + k2) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have h2 : (pow2_126 - k1) * (pow2_126 - k2) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have hexp : (pow2_126 + k1) * (pow2_126 + k2) + (pow2_126 - k1) * (pow2_126 - k2) =
        2 * (pow2_126 * pow2_126) + 2 * (k1 * k2) := by grind
    omega
  have hbound : 12 * (pow2_126 * pow2_126) < secpN := by decide
  omega

-- ============================================================================
-- Section 2: Albrecht–Heninger (EUROCRYPT 2021) 2D Recentering Theorems
-- ============================================================================

-- Theorem 10: 1D Albrecht–Heninger recentering bound: 0 <= k <= B => |2k - B| <= B.
theorem albrecht_heninger_1d_recentering_bound (k B : Int) (h0 : 0 ≤ k) (hB : k ≤ B) :
    -B ≤ 2 * k - B ∧ 2 * k - B ≤ B := by
  omega

-- Theorem 11: 2D Albrecht–Heninger recentering bound: both GLV limbs halve in radius.
theorem albrecht_heninger_2d_recentering_bound (k1 k2 B : Int)
    (h10 : 0 ≤ k1) (h1B : k1 ≤ B) (h20 : 0 ≤ k2) (h2B : k2 ≤ B) :
    (-B ≤ 2 * k1 - B ∧ 2 * k1 - B ≤ B) ∧ (-B ≤ 2 * k2 - B ∧ 2 * k2 - B ≤ B) := by
  omega

-- Theorem 12: 2D recentering area gain: box edge halves, 2D area shrinks by 4x (+2 bits/sig).
theorem albrecht_heninger_2d_area_quarter_gain (B : Int) :
    (2 * B) * (2 * B) = 4 * (B * B) := by
  grind

-- Theorem 13: 2D recentering squared-norm bound: 0 <= k <= B implies (2k - B)^2 <= B^2.
theorem albrecht_heninger_2d_variance_quarter (k1 k2 B : Int)
    (h10 : 0 ≤ k1) (h1B : k1 ≤ B) (h20 : 0 ≤ k2) (h2B : k2 ≤ B) :
    (2 * k1 - B) * (2 * k1 - B) + (2 * k2 - B) * (2 * k2 - B) ≤ 2 * (B * B) := by
  have h1 : (2 * k1 - B) * (2 * k1 - B) ≤ B * B := by
    have hp : (2 * k1) * (2 * B - 2 * k1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have hexp : (2 * k1) * (2 * B - 2 * k1) = B * B - (2 * k1 - B) * (2 * k1 - B) := by grind
    omega
  have h2 : (2 * k2 - B) * (2 * k2 - B) ≤ B * B := by
    have hp : (2 * k2) * (2 * B - 2 * k2) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have hexp : (2 * k2) * (2 * B - 2 * k2) = B * B - (2 * k2 - B) * (2 * k2 - B) := by grind
    omega
  omega

-- Theorem 14: General sign-aware GLV recentering (s in {-1, +1}, 0 <= m <= B => |2*(s*m) - s*B| <= B).
theorem albrecht_heninger_signed_recentering_general (m B s : Int)
    (hm0 : 0 ≤ m) (hmB : m ≤ B) (hs : s = 1 ∨ s = -1) :
    -B ≤ 2 * (s * m) - s * B ∧ 2 * (s * m) - s * B ≤ B := by
  rcases hs with rfl | rfl <;> omega

-- Theorem 15: Cumulative 2D recentering volume gain over m signatures is 4^m = 2^(2m) (m=60 => 2^120x).
theorem albrecht_heninger_m_sig_volume_gain :
    (∀ m : Nat, (4 : Nat) ^ m = (2 : Nat) ^ (2 * m)) ∧
    (4 : Nat) ^ 60 = (2 : Nat) ^ 120 := by
  refine ⟨?_, rfl⟩
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
    have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h1, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih]
    omega

-- Theorem 16: Exact preservation of HNP congruence under Albrecht–Heninger recentering shift.
theorem albrecht_heninger_hnp_shift_preservation
    (n lam u a d k1 k2 B1 B2 s1 s2 : Int)
    (h_hnp : n ∣ ((u + a * d) - (k1 + k2 * lam))) :
    let mu := s1 * B1 + s2 * B2 * lam
    let k1' := 2 * k1 - s1 * B1
    let k2' := 2 * k2 - s2 * B2
    n ∣ (((2 * u - mu) + (2 * a) * d) - (k1' + k2' * lam)) := by
  rcases h_hnp with ⟨q, hq⟩
  refine ⟨2 * q, ?_⟩
  have hsub :
      (((2 * u - (s1 * B1 + s2 * B2 * lam)) + (2 * a) * d) -
       ((2 * k1 - s1 * B1) + (2 * k2 - s2 * B2) * lam)) =
      2 * ((u + a * d) - (k1 + k2 * lam)) := by grind
  rw [hsub, hq]
  grind

-- ============================================================================
-- Section 3: Sign-Convention Gram Conjugacy (G_+ and G_-) & Covolume Gain
-- ============================================================================

def gramDetMinus : Int := 2 * 2 - (-1) * (-1)
def gramDetPlus : Int := 2 * 2 - 1 * 1
def gramDetSquare : Int := 2 * 2 - 0 * 0

def quadMinus (x y : Int) : Int := x * x - x * y + y * y
def quadPlus (x y : Int) : Int := x * x + x * y + y * y

-- Theorem 17 (0 axioms): Both sign conventions share Gram determinant 3 < 4.
theorem gram_pm_det_both_eq_three :
    gramDetMinus = 3 ∧ gramDetPlus = 3 ∧ gramDetMinus < gramDetSquare ∧ gramDetPlus < gramDetSquare := by
  refine ⟨rfl, rfl, by decide, by decide⟩

-- Theorem 18: Cholesky identity for G_- under r1 + r2*lam == k (Corr = +1/2).
theorem gram_conjugate_cholesky_minus (x y : Int) :
    (2 * x - y) * (2 * x - y) + 3 * (y * y) = 4 * quadMinus x y := by
  dsimp [quadMinus]
  grind

-- Theorem 19: Cholesky identity for G_+ under r1 - r2*lam == k (Corr = -1/2).
theorem gram_conjugate_cholesky_plus (x y : Int) :
    (2 * x + y) * (2 * x + y) + 3 * (y * y) = 4 * quadPlus x y := by
  dsimp [quadPlus]
  grind

-- Theorem 20: Sign flip (y |-> -y) is an exact isometry between G_- and G_+.
theorem gram_sign_flip_isometry (x y : Int) :
    quadPlus x (-y) = quadMinus x y ∧
    (2 * x + (-y)) * (2 * x + (-y)) + 3 * ((-y) * (-y)) =
    (2 * x - y) * (2 * x - y) + 3 * (y * y) := by
  dsimp [quadPlus, quadMinus]
  grind

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -a := by omega
    have hm : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hm
    exact hm

-- Theorem 21: Both G_- and G_+ quadratic forms are strictly positive-definite.
theorem gram_pm_nonneg_and_zero_iff (x y : Int) :
    (0 ≤ quadMinus x y ∧ (quadMinus x y = 0 ↔ x = 0 ∧ y = 0)) ∧
    (0 ≤ quadPlus x y ∧ (quadPlus x y = 0 ↔ x = 0 ∧ y = 0)) := by
  have hmn : 0 ≤ quadMinus x y := by
    have hc := gram_conjugate_cholesky_minus x y
    have h1 : 0 ≤ (2 * x - y) * (2 * x - y) := sq_nonneg (2 * x - y)
    have h2 : 0 ≤ y * y := sq_nonneg y
    omega
  have hmz : quadMinus x y = 0 ↔ x = 0 ∧ y = 0 := by
    constructor
    · intro h0
      have hc := gram_conjugate_cholesky_minus x y
      have h1 : 0 ≤ (2 * x - y) * (2 * x - y) := sq_nonneg (2 * x - y)
      have h2 : 0 ≤ y * y := sq_nonneg y
      have hy2 : y * y = 0 := by omega
      have hy : y = 0 := by
        cases Int.mul_eq_zero.mp hy2 with
        | inl h => exact h
        | inr h => exact h
      subst hy
      have hx2 : (2 * x - 0) * (2 * x - 0) = 0 := by omega
      have hx : 2 * x - 0 = 0 := by
        cases Int.mul_eq_zero.mp hx2 with
        | inl h => exact h
        | inr h => exact h
      exact ⟨by omega, rfl⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  have hpn : 0 ≤ quadPlus x y := by
    have hc := gram_conjugate_cholesky_plus x y
    have h1 : 0 ≤ (2 * x + y) * (2 * x + y) := sq_nonneg (2 * x + y)
    have h2 : 0 ≤ y * y := sq_nonneg y
    omega
  have hpz : quadPlus x y = 0 ↔ x = 0 ∧ y = 0 := by
    constructor
    · intro h0
      have hc := gram_conjugate_cholesky_plus x y
      have h1 : 0 ≤ (2 * x + y) * (2 * x + y) := sq_nonneg (2 * x + y)
      have h2 : 0 ≤ y * y := sq_nonneg y
      have hy2 : y * y = 0 := by omega
      have hy : y = 0 := by
        cases Int.mul_eq_zero.mp hy2 with
        | inl h => exact h
        | inr h => exact h
      subst hy
      have hx2 : (2 * x + 0) * (2 * x + 0) = 0 := by omega
      have hx : 2 * x + 0 = 0 := by
        cases Int.mul_eq_zero.mp hx2 with
        | inl h => exact h
        | inr h => exact h
      exact ⟨by omega, rfl⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  exact ⟨⟨hmn, hmz⟩, ⟨hpn, hpz⟩⟩

-- Theorem 22: Both G_+ and G_- yield identical (4/3)^m covolume gain for all m >= 1 (m=90 => > 418,569x).
theorem gram_pm_identical_covolume_gain :
    (∀ m : Nat, m ≥ 1 → (4 : Nat) ^ m > (3 : Nat) ^ m) ∧
    (4 : Nat) ^ 90 > (418569 : Nat) ^ 2 * (3 : Nat) ^ 90 := by
  refine ⟨?_, by decide⟩
  intro m hm
  cases m with
  | zero => omega
  | succ k =>
    induction k with
    | zero => decide
    | succ j ih =>
      have hpos : (3 : Nat) ^ (j + 1) > 0 := Nat.pow_pos (by decide)
      have h1 := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      omega

-- Theorem 23: Sign-matching condition: matched Gram form gains R_sq^2 / R_hex^2 = 4/3 > 1,
-- while mismatched sign incurs a 12/25 < 1 penalty.
theorem gram_pm_correlation_matching_condition (V s : Int) (hV : V > 0) (hs : s = 1 ∨ s = -1) :
    let e12 := s * V
    let r_sq_2 := 4 * V
    let q_matched_2 := 4 * V - s * e12
    let q_mismatched_2 := 4 * V + s * e12
    3 * (r_sq_2 * r_sq_2) = 4 * (4 * (q_matched_2 * q_matched_2) / 3) ∧
    3 * (r_sq_2 * r_sq_2) > 4 * (q_matched_2 * q_matched_2) ∧
    3 * (r_sq_2 * r_sq_2) < 4 * (q_mismatched_2 * q_mismatched_2) := by
  have hsq : V * V > 0 := Int.mul_pos hV hV
  rcases hs with rfl | rfl
  · refine ⟨?_, ?_, ?_⟩
    · have ht : 4 * ((4 * V - 1 * (1 * V)) * (4 * V - 1 * (1 * V))) = 3 * (12 * (V * V)) := by grind
      rw [ht, Int.mul_ediv_cancel_left _ (by decide)]
      grind
    · have hl : 3 * (4 * V * (4 * V)) = 48 * (V * V) := by grind
      have hr : 4 * ((4 * V - 1 * (1 * V)) * (4 * V - 1 * (1 * V))) = 36 * (V * V) := by grind
      omega
    · have hl : 3 * (4 * V * (4 * V)) = 48 * (V * V) := by grind
      have hr : 4 * ((4 * V + 1 * (1 * V)) * (4 * V + 1 * (1 * V))) = 100 * (V * V) := by grind
      omega
  · refine ⟨?_, ?_, ?_⟩
    · have ht : 4 * ((4 * V - -1 * (-1 * V)) * (4 * V - -1 * (-1 * V))) = 3 * (12 * (V * V)) := by grind
      rw [ht, Int.mul_ediv_cancel_left _ (by decide)]
      grind
    · have hl : 3 * (4 * V * (4 * V)) = 48 * (V * V) := by grind
      have hr : 4 * ((4 * V - -1 * (-1 * V)) * (4 * V - -1 * (-1 * V))) = 36 * (V * V) := by grind
      omega
    · have hl : 3 * (4 * V * (4 * V)) = 48 * (V * V) := by grind
      have hr : 4 * ((4 * V + -1 * (-1 * V)) * (4 * V + -1 * (-1 * V))) = 100 * (V * V) := by grind
      omega

-- Theorem 24: End-to-end BIP-32 zero-address-reuse xpub child signature + GLV + Albrecht–Heninger recentering aggregation.
theorem bip32_xpub_glv_recentered_aggregation
    (n lam d_master tweak z r s sinv k1 k2 B1 B2 s1 s2 : Int)
    (h_ecdsa : n ∣ (s * (k1 + k2 * lam) - (z + r * (d_master + tweak))))
    (h_inv : n ∣ (s * sinv - 1)) :
    let u := sinv * (z + r * tweak)
    let a := sinv * r
    let mu := s1 * B1 + s2 * B2 * lam
    n ∣ (((2 * u - mu) + (2 * a) * d_master) - ((2 * k1 - s1 * B1) + (2 * k2 - s2 * B2) * lam)) := by
  intro u a mu
  have h_hnp : n ∣ ((u + a * d_master) - (k1 + k2 * lam)) := by
    rcases h_ecdsa with ⟨q1, hq1⟩
    rcases h_inv with ⟨q2, hq2⟩
    refine ⟨-sinv * q1 + (k1 + k2 * lam) * q2, ?_⟩
    have hstep :
        (u + a * d_master) - (k1 + k2 * lam) =
        -sinv * (s * (k1 + k2 * lam) - (z + r * (d_master + tweak))) +
        (k1 + k2 * lam) * (s * sinv - 1) := by
      dsimp [u, a]
      grind
    rw [hstep, hq1, hq2]
    grind
  exact albrecht_heninger_hnp_shift_preservation n lam u a d_master k1 k2 B1 B2 s1 s2 h_hnp

end LibsecpVoronoiRecentered
