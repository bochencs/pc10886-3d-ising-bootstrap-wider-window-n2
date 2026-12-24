import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace PC10886

/-!
# Certified Conformal-Bootstrap Positivity, Analytic Radial-Coefficient Bounds,
# and Wider-Window 3D Ising Critical-Exponent Enclosure (`PC-10886`, Track 2 `N2`)

This file formalizes the algebraic, analytic, and geometric foundations of the
from-scratch certified single-correlator conformal-bootstrap proof:

1. **Exact `ℤ[√2]` sign decision**: soundness of integer sign tests for
   `a + b √2 ∈ ℝ` without floating-point arithmetic.
2. **Bernstein positivity, compactification, and diagonal quadrant splitting**:
   partition-of-unity proofs in 1D, 2D, and 3D, half-line compactification
   `v = c / t`, and the exact two-cone decomposition covering `{L ≥ ℓ_*, τ ≥ 1}`.
3. **Analytic radial-coefficient bounds from the zero-sum Casimir recurrence**:
   * Theorem A (`radial_coeff_uniform_quadrant_bound`): `1 ≤ b_s(τ, L) ≤ 1 + s / 2`
     uniformly on the entire non-compact unitary quadrant `{L ≥ 0, τ ≥ 1}`.
   * Theorem B (`radial_coeff_cleared_strip_bound`):
     `0 < (2 τ - 1) b_s(τ, 0) ≤ 1` uniformly on the scalar strip `τ ∈ (1/2, 1]`,
     sharpening the cleared-strip envelope constant to `1`.
4. **Margined true-block positivity, crossing sum-rule exclusion, unitarity-bound
   decoupling, and certified tile-pavement enclosure of `(Δ_σ, Δ_ε)` and `(η, ν)`**.
-/

/-! ## Section 1: Exact `ℤ[√2]` Sign Decision -/

/-- Real evaluation of an integer pair `(a, b)` representing `a + b √2`. -/
noncomputable def zsqrt2Eval (a b : ℤ) : ℝ :=
  (a : ℝ) + (b : ℝ) * Real.sqrt 2

/-- Decidable exact nonnegativity predicate for `a + b √2`. -/
def zsqrt2Nonneg (a b : ℤ) : Bool :=
  (0 ≤ a && 0 ≤ b) ||
  (0 ≤ a && b < 0 && 2 * b * b ≤ a * a) ||
  (a < 0 && 0 ≤ b && a * a ≤ 2 * b * b)

/-- Decidable exact strict positivity predicate for `a + b √2`. -/
def zsqrt2Pos (a b : ℤ) : Bool :=
  ((0 ≤ a && 0 ≤ b) && (0 < a || 0 < b)) ||
  (0 < a && b < 0 && 2 * b * b < a * a) ||
  (a < 0 && 0 < b && a * a < 2 * b * b)

theorem sqrt2_nonneg : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2

theorem sqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

theorem sq_sqrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 :=
  Real.mul_self_sqrt (by norm_num)

/-- Soundness of the exact integer `ℤ[√2]` nonnegativity test. -/
theorem zsqrt2Nonneg_sound (a b : ℤ) (h : zsqrt2Nonneg a b = true) :
    0 ≤ zsqrt2Eval a b := by
  unfold zsqrt2Nonneg at h
  unfold zsqrt2Eval
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ((⟨ha, hb⟩ | ⟨⟨ha, hb⟩, hsq⟩) | ⟨⟨ha, hb⟩, hsq⟩)
  · have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hbR : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    nlinarith [sqrt2_nonneg]
  · have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hbR : (b : ℝ) < 0 := by exact_mod_cast hb
    have hsqR : 2 * (b : ℝ) * (b : ℝ) ≤ (a : ℝ) * (a : ℝ) := by exact_mod_cast hsq
    have hnb_nonneg : 0 ≤ -(b : ℝ) * Real.sqrt 2 :=
      mul_nonneg (by linarith) sqrt2_nonneg
    have hmul : (-(b : ℝ) * Real.sqrt 2) * (-(b : ℝ) * Real.sqrt 2) ≤ (a : ℝ) * (a : ℝ) := by
      calc (-(b : ℝ) * Real.sqrt 2) * (-(b : ℝ) * Real.sqrt 2)
          = ((b : ℝ) * (b : ℝ)) * (Real.sqrt 2 * Real.sqrt 2) := by ring
        _ = 2 * (b : ℝ) * (b : ℝ) := by rw [sq_sqrt2]; ring
        _ ≤ (a : ℝ) * (a : ℝ) := hsqR
    nlinarith
  · have haR : (a : ℝ) < 0 := by exact_mod_cast ha
    have hbR : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hsqR : (a : ℝ) * (a : ℝ) ≤ 2 * (b : ℝ) * (b : ℝ) := by exact_mod_cast hsq
    have hbr_nonneg : 0 ≤ (b : ℝ) * Real.sqrt 2 := mul_nonneg hbR sqrt2_nonneg
    have hmul : (-(a : ℝ)) * (-(a : ℝ)) ≤ ((b : ℝ) * Real.sqrt 2) * ((b : ℝ) * Real.sqrt 2) := by
      calc (-(a : ℝ)) * (-(a : ℝ))
          = (a : ℝ) * (a : ℝ) := by ring
        _ ≤ 2 * (b : ℝ) * (b : ℝ) := hsqR
        _ = ((b : ℝ) * (b : ℝ)) * (Real.sqrt 2 * Real.sqrt 2) := by rw [sq_sqrt2]; ring
        _ = ((b : ℝ) * Real.sqrt 2) * ((b : ℝ) * Real.sqrt 2) := by ring
    nlinarith

/-- Soundness of the exact integer `ℤ[√2]` strict positivity test. -/
theorem zsqrt2Pos_sound (a b : ℤ) (h : zsqrt2Pos a b = true) :
    0 < zsqrt2Eval a b := by
  unfold zsqrt2Pos at h
  unfold zsqrt2Eval
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ((⟨⟨ha, hb⟩, hab⟩ | ⟨⟨ha, hb⟩, hsq⟩) | ⟨⟨ha, hb⟩, hsq⟩)
  · have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hbR : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    rcases hab with ha_pos | hb_pos
    · have : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
      nlinarith [sqrt2_nonneg]
    · have : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
      have : 0 < (b : ℝ) * Real.sqrt 2 := mul_pos this sqrt2_pos
      linarith
  · have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hbR : (b : ℝ) < 0 := by exact_mod_cast hb
    have hsqR : 2 * (b : ℝ) * (b : ℝ) < (a : ℝ) * (a : ℝ) := by exact_mod_cast hsq
    have hnb_nonneg : 0 ≤ -(b : ℝ) * Real.sqrt 2 :=
      mul_nonneg (by linarith) sqrt2_nonneg
    have hmul : (-(b : ℝ) * Real.sqrt 2) * (-(b : ℝ) * Real.sqrt 2) < (a : ℝ) * (a : ℝ) := by
      calc (-(b : ℝ) * Real.sqrt 2) * (-(b : ℝ) * Real.sqrt 2)
          = ((b : ℝ) * (b : ℝ)) * (Real.sqrt 2 * Real.sqrt 2) := by ring
        _ = 2 * (b : ℝ) * (b : ℝ) := by rw [sq_sqrt2]; ring
        _ < (a : ℝ) * (a : ℝ) := hsqR
    nlinarith
  · have haR : (a : ℝ) < 0 := by exact_mod_cast ha
    have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hsqR : (a : ℝ) * (a : ℝ) < 2 * (b : ℝ) * (b : ℝ) := by exact_mod_cast hsq
    have hbr_pos : 0 < (b : ℝ) * Real.sqrt 2 := mul_pos hbR sqrt2_pos
    have hmul : (-(a : ℝ)) * (-(a : ℝ)) < ((b : ℝ) * Real.sqrt 2) * ((b : ℝ) * Real.sqrt 2) := by
      calc (-(a : ℝ)) * (-(a : ℝ))
          = (a : ℝ) * (a : ℝ) := by ring
        _ < 2 * (b : ℝ) * (b : ℝ) := hsqR
        _ = ((b : ℝ) * (b : ℝ)) * (Real.sqrt 2 * Real.sqrt 2) := by rw [sq_sqrt2]; ring
        _ = ((b : ℝ) * Real.sqrt 2) * ((b : ℝ) * Real.sqrt 2) := by ring
    nlinarith

/-! ## Section 2: Multivariate Bernstein Basis, Compactification, Diagonal Split, and Sylvester PSD -/

/-- Degree-`d` univariate Bernstein basis polynomial `B^d_i(t) = C(d, i) t^i (1 - t)^(d - i)`. -/
def bernsteinBasis (d i : ℕ) (t : ℝ) : ℝ :=
  (Nat.choose d i : ℝ) * t ^ i * (1 - t) ^ (d - i)

theorem bernsteinBasis_nonneg (d i : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ bernsteinBasis d i t := by
  unfold bernsteinBasis
  have hc : (0 : ℝ) ≤ (Nat.choose d i : ℝ) := Nat.cast_nonneg _
  have h1 : 0 ≤ t ^ i := pow_nonneg ht0 i
  have h2 : 0 ≤ (1 - t) ^ (d - i) := pow_nonneg (sub_nonneg.mpr ht1) (d - i)
  exact mul_nonneg (mul_nonneg hc h1) h2

/-- Partition of unity for the Bernstein basis: `∑_{i=0}^d B^d_i(t) = 1`. -/
theorem bernsteinBasis_sum_eq_one (d : ℕ) (t : ℝ) :
    ∑ i ∈ Finset.range (d + 1), bernsteinBasis d i t = 1 := by
  have hpow : (t + (1 - t)) ^ d = 1 := by
    have : t + (1 - t) = 1 := by ring
    rw [this, one_pow]
  rw [add_pow] at hpow
  rw [← hpow]
  refine Finset.sum_congr rfl ?_
  intro i _
  unfold bernsteinBasis
  ring

/-- 1D Bernstein nonnegativity implication on `[0, 1]`. -/
theorem bernstein1D_nonneg (d : ℕ) (coeff : ℕ → ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hcoeff : ∀ i ∈ Finset.range (d + 1), 0 ≤ coeff i) :
    0 ≤ ∑ i ∈ Finset.range (d + 1), coeff i * bernsteinBasis d i t := by
  refine Finset.sum_nonneg ?_
  intro i hi
  exact mul_nonneg (hcoeff i hi) (bernsteinBasis_nonneg d i ht0 ht1)

/-- 1D strict Bernstein positivity implication on `[0, 1]` (used for identity positivity). -/
theorem bernstein1D_pos (d : ℕ) (coeff : ℕ → ℝ) {m t : ℝ}
    (hm : 0 < m) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hcoeff : ∀ i ∈ Finset.range (d + 1), m ≤ coeff i) :
    0 < ∑ i ∈ Finset.range (d + 1), coeff i * bernsteinBasis d i t := by
  have hle : m = ∑ i ∈ Finset.range (d + 1), m * bernsteinBasis d i t := by
    rw [← Finset.mul_sum, bernsteinBasis_sum_eq_one, mul_one]
  have hsum : ∑ i ∈ Finset.range (d + 1), m * bernsteinBasis d i t ≤
      ∑ i ∈ Finset.range (d + 1), coeff i * bernsteinBasis d i t := by
    refine Finset.sum_le_sum ?_
    intro i hi
    exact mul_le_mul_of_nonneg_right (hcoeff i hi) (bernsteinBasis_nonneg d i ht0 ht1)
  linarith

/-- 2D tensor-product Bernstein nonnegativity implication on `[0, 1]^2`. -/
theorem bernstein2D_nonneg (d1 d2 : ℕ) (coeff : ℕ → ℕ → ℝ) {t1 t2 : ℝ}
    (h10 : 0 ≤ t1) (h11 : t1 ≤ 1) (h20 : 0 ≤ t2) (h21 : t2 ≤ 1)
    (hcoeff : ∀ i ∈ Finset.range (d1 + 1), ∀ j ∈ Finset.range (d2 + 1), 0 ≤ coeff i j) :
    0 ≤ ∑ i ∈ Finset.range (d1 + 1), ∑ j ∈ Finset.range (d2 + 1),
      coeff i j * bernsteinBasis d1 i t1 * bernsteinBasis d2 j t2 := by
  refine Finset.sum_nonneg ?_
  intro i hi
  refine Finset.sum_nonneg ?_
  intro j hj
  exact mul_nonneg (mul_nonneg (hcoeff i hi j hj) (bernsteinBasis_nonneg d1 i h10 h11))
    (bernsteinBasis_nonneg d2 j h20 h21)

/-- 3D tensor-product Bernstein nonnegativity implication on `[0, 1]^3`. -/
theorem bernstein3D_nonneg (d1 d2 d3 : ℕ) (coeff : ℕ → ℕ → ℕ → ℝ) {t1 t2 t3 : ℝ}
    (h10 : 0 ≤ t1) (h11 : t1 ≤ 1)
    (h20 : 0 ≤ t2) (h21 : t2 ≤ 1)
    (h30 : 0 ≤ t3) (h31 : t3 ≤ 1)
    (hcoeff : ∀ i ∈ Finset.range (d1 + 1), ∀ j ∈ Finset.range (d2 + 1),
      ∀ k ∈ Finset.range (d3 + 1), 0 ≤ coeff i j k) :
    0 ≤ ∑ i ∈ Finset.range (d1 + 1), ∑ j ∈ Finset.range (d2 + 1),
      ∑ k ∈ Finset.range (d3 + 1),
        coeff i j k * bernsteinBasis d1 i t1 * bernsteinBasis d2 j t2 * bernsteinBasis d3 k t3 := by
  refine Finset.sum_nonneg ?_
  intro i hi
  refine Finset.sum_nonneg ?_
  intro j hj
  refine Finset.sum_nonneg ?_
  intro k hk
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (hcoeff i hi j hj k hk) (bernsteinBasis_nonneg d1 i h10 h11))
      (bernsteinBasis_nonneg d2 j h20 h21))
    (bernsteinBasis_nonneg d3 k h30 h31)

/-- Half-line compactification `v = c / t`: nonnegativity of `R(t) = t^d Q(c / t)` on `[0, 1]`
    implies nonnegativity of `Q(v) = ∑_{k=0}^d a_k v^k` for all `v ≥ c > 0`. -/
theorem tail_compactification_sound (d : ℕ) (a : ℕ → ℝ) {c v : ℝ}
    (hc : 0 < c) (hv : c ≤ v)
    (hR : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      0 ≤ ∑ k ∈ Finset.range (d + 1), a k * c ^ k * t ^ (d - k)) :
    0 ≤ ∑ k ∈ Finset.range (d + 1), a k * v ^ k := by
  have hv_pos : 0 < v := lt_of_lt_of_le hc hv
  set t : ℝ := c / v
  have ht_pos : 0 < t := div_pos hc hv_pos
  have ht0 : 0 ≤ t := le_of_lt ht_pos
  have ht1 : t ≤ 1 := (div_le_one hv_pos).mpr hv
  have hRt := hR t ht0 ht1
  have htd_pos : 0 < t ^ d := pow_pos ht_pos d
  have h_ident : ∑ k ∈ Finset.range (d + 1), a k * c ^ k * t ^ (d - k) =
      t ^ d * ∑ k ∈ Finset.range (d + 1), a k * v ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have htv : c = t * v := by
      dsimp [t]
      exact (div_mul_cancel₀ c (ne_of_gt hv_pos)).symm
    calc a k * c ^ k * t ^ (d - k)
        = a k * (t * v) ^ k * t ^ (d - k) := by rw [← htv]
      _ = a k * v ^ k * (t ^ k * t ^ (d - k)) := by rw [mul_pow]; ring
      _ = a k * v ^ k * t ^ d := by rw [← pow_add, Nat.add_sub_of_le hkle]
      _ = t ^ d * (a k * v ^ k) := by ring
  rw [h_ident] at hRt
  exact nonneg_of_mul_nonneg_right hRt htd_pos

/-- Exact diagonal split covering of the unbounded spin-twist quadrant `{L ≥ ℓ_*, τ ≥ 1}`. -/
theorem spin_twist_diagonal_split_sound {F : ℝ → ℝ → ℝ} {lstar : ℝ} (hlstar : 0 < lstar)
    (h1 : ∀ Lhat v : ℝ, 1 ≤ Lhat → 1 ≤ v → 0 ≤ F (lstar * Lhat) (Lhat * v))
    (h2 : ∀ r tau : ℝ, 1 ≤ r → 1 ≤ tau → 0 ≤ F (lstar * (tau * r)) tau) :
    ∀ L tau : ℝ, lstar ≤ L → 1 ≤ tau → 0 ≤ F L tau := by
  intro L tau hL htau
  set Lhat : ℝ := L / lstar
  have hLhat : 1 ≤ Lhat := (one_le_div hlstar).mpr hL
  have hLhat_pos : 0 < Lhat := lt_of_lt_of_le zero_lt_one hLhat
  have htau_pos : 0 < tau := lt_of_lt_of_le zero_lt_one htau
  have hL_eq : lstar * Lhat = L := mul_div_cancel₀ L (ne_of_gt hlstar)
  rcases le_total Lhat tau with hle | hge
  · set v : ℝ := tau / Lhat
    have hv : 1 ≤ v := (one_le_div hLhat_pos).mpr hle
    have htau_eq : Lhat * v = tau := mul_div_cancel₀ tau (ne_of_gt hLhat_pos)
    have := h1 Lhat v hLhat hv
    rwa [hL_eq, htau_eq] at this
  · set r : ℝ := Lhat / tau
    have hr : 1 ≤ r := (one_le_div htau_pos).mpr hge
    have hr_eq : lstar * (tau * r) = L := by
      have : tau * r = Lhat := mul_div_cancel₀ Lhat (ne_of_gt htau_pos)
      rw [this, hL_eq]
    have := h2 r tau hr htau
    rwa [hr_eq] at this

/-! ## Section 3: Analytic Radial-Coefficient Bounds (Theorems A and B) -/

/-- `c₂(Δ, L) - 1` at `Δ = L + τ` from the equal-external 3D diagonal Casimir recurrence. -/
noncomputable def c2MinusOne (tau L : ℝ) : ℝ :=
  let D := L + tau
  (tau - 1) * (D - 1) * (D + L) / (tau * (2 * D - 1) * (D + L + 1))

/-- Numerator quartic `P₀(i; τ, L)` of the zero-sum three-term radial recurrence. -/
noncomputable def casimirP0 (i : ℕ) (tau L : ℝ) : ℝ :=
  let D := L + tau
  let s : ℝ := i
  (s + 3 / 2) * (s + D) * (s + (tau + 1) / 2) * (s + (D + L + 2) / 2)

/-- Denominator quartic `P₂(i; τ, L)` of the zero-sum three-term radial recurrence. -/
noncomputable def casimirP2 (i : ℕ) (tau L : ℝ) : ℝ :=
  let D := L + tau
  let s : ℝ := i
  (s + 2) * (s + D + 1 / 2) * (s + (tau + 2) / 2) * (s + (D + L + 3) / 2)

/-- Pochhammer-ratio product `t_j(τ, L) = ∏_{i < j} P₀(i) / P₂(i)`. -/
noncomputable def pochRatioProd (tau L : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => pochRatioProd tau L j * (casimirP0 j tau L / casimirP2 j tau L)

/-- Exact even-level diagonal radial coefficient `b_s(τ, L) = c_{2s}(τ, L)` solved from
    the zero-sum recurrence `b_0 = 1`, `b_{s+1} - b_s = (c_2 - 1) t_s`. -/
noncomputable def radialEvenCoeff (tau L : ℝ) (s : ℕ) : ℝ :=
  1 + c2MinusOne tau L * ∑ j ∈ Finset.range s, pochRatioProd tau L j

lemma c2MinusOne_bounds_quadrant {tau L : ℝ} (hL : 0 ≤ L) (htau : 1 ≤ tau) :
    0 ≤ c2MinusOne tau L ∧ c2MinusOne tau L ≤ 1 / 2 := by
  unfold c2MinusOne
  dsimp only
  have hden_pos : 0 < tau * (2 * (L + tau) - 1) * (L + tau + L + 1) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  constructor
  · exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
      (le_of_lt hden_pos)
  · rw [div_le_iff₀ hden_pos]
    set u : ℝ := tau - 1
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have htau_u : tau = u + 1 := by dsimp [u]; ring
    rw [htau_u]
    have hexp : (1 / 2 : ℝ) * ((u + 1) * (2 * (L + (u + 1)) - 1) * (L + (u + 1) + L + 1)) -
        (u + 1 - 1) * (L + (u + 1) - 1) * (L + (u + 1) + L) =
        (4 * L ^ 2 + 10 * (L * u) + 6 * L + 5 * u ^ 2 + 7 * u + 2) / 2 := by
      ring
    nlinarith [sq_nonneg L, sq_nonneg u, mul_nonneg hL hu]

lemma casimirP0_le_P2_quadrant (i : ℕ) {tau L : ℝ} (hL : 0 ≤ L) (htau : 1 ≤ tau) :
    0 < casimirP0 i tau L ∧ casimirP0 i tau L ≤ casimirP2 i tau L ∧ 0 < casimirP2 i tau L := by
  unfold casimirP0 casimirP2
  dsimp only
  have hs : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have a1 : 0 < (i : ℝ) + 3 / 2 := by linarith
  have a2 : 0 < (i : ℝ) + (L + tau) := by linarith
  have a3 : 0 < (i : ℝ) + (tau + 1) / 2 := by linarith
  have a4 : 0 < (i : ℝ) + (L + tau + L + 2) / 2 := by linarith
  have b1 : (i : ℝ) + 3 / 2 ≤ (i : ℝ) + 2 := by linarith
  have b2 : (i : ℝ) + (L + tau) ≤ (i : ℝ) + (L + tau) + 1 / 2 := by linarith
  have b3 : (i : ℝ) + (tau + 1) / 2 ≤ (i : ℝ) + (tau + 2) / 2 := by linarith
  have b4 : (i : ℝ) + (L + tau + L + 2) / 2 ≤ (i : ℝ) + (L + tau + L + 3) / 2 := by linarith
  have hp0 : 0 < ((i : ℝ) + 3 / 2) * ((i : ℝ) + (L + tau)) *
      ((i : ℝ) + (tau + 1) / 2) * ((i : ℝ) + (L + tau + L + 2) / 2) :=
    mul_pos (mul_pos (mul_pos a1 a2) a3) a4
  have hle12 : ((i : ℝ) + 3 / 2) * ((i : ℝ) + (L + tau)) ≤
      ((i : ℝ) + 2) * ((i : ℝ) + (L + tau) + 1 / 2) :=
    mul_le_mul b1 b2 (le_of_lt a2) (by linarith)
  have hle123 : ((i : ℝ) + 3 / 2) * ((i : ℝ) + (L + tau)) * ((i : ℝ) + (tau + 1) / 2) ≤
      ((i : ℝ) + 2) * ((i : ℝ) + (L + tau) + 1 / 2) * ((i : ℝ) + (tau + 2) / 2) :=
    mul_le_mul hle12 b3 (le_of_lt a3) (mul_nonneg (by linarith) (by linarith))
  have hle : ((i : ℝ) + 3 / 2) * ((i : ℝ) + (L + tau)) *
      ((i : ℝ) + (tau + 1) / 2) * ((i : ℝ) + (L + tau + L + 2) / 2) ≤
      ((i : ℝ) + 2) * ((i : ℝ) + (L + tau) + 1 / 2) *
      ((i : ℝ) + (tau + 2) / 2) * ((i : ℝ) + (L + tau + L + 3) / 2) :=
    mul_le_mul hle123 b4 (le_of_lt a4)
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  exact ⟨hp0, hle, lt_of_lt_of_le hp0 hle⟩

lemma pochRatioProd_bounds_quadrant {tau L : ℝ} (hL : 0 ≤ L) (htau : 1 ≤ tau) (j : ℕ) :
    0 ≤ pochRatioProd tau L j ∧ pochRatioProd tau L j ≤ 1 := by
  induction j with
  | zero =>
    unfold pochRatioProd
    exact ⟨zero_le_one, le_rfl⟩
  | succ k ih =>
    unfold pochRatioProd
    obtain ⟨hp0, hle, hp2⟩ := casimirP0_le_P2_quadrant k hL htau
    have hrat0 : 0 ≤ casimirP0 k tau L / casimirP2 k tau L :=
      div_nonneg (le_of_lt hp0) (le_of_lt hp2)
    have hrat1 : casimirP0 k tau L / casimirP2 k tau L ≤ 1 :=
      (div_le_one hp2).mpr hle
    exact ⟨mul_nonneg ih.1 hrat0, by simpa using mul_le_mul ih.2 hrat1 hrat0 zero_le_one⟩

/-- **Theorem A (Uniform Quadrant Radial-Coefficient Bound)**:
    For all real `L ≥ 0`, `τ ≥ 1`, and all radial half-levels `s ∈ ℕ`,
    `1 ≤ b_s(τ, L) ≤ 1 + s / 2`. -/
theorem radial_coeff_uniform_quadrant_bound {tau L : ℝ} (hL : 0 ≤ L) (htau : 1 ≤ tau) (s : ℕ) :
    1 ≤ radialEvenCoeff tau L s ∧ radialEvenCoeff tau L s ≤ 1 + (s : ℝ) / 2 := by
  unfold radialEvenCoeff
  obtain ⟨hc0, hc1⟩ := c2MinusOne_bounds_quadrant hL htau
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range s, pochRatioProd tau L j :=
    Finset.sum_nonneg (fun j _ => (pochRatioProd_bounds_quadrant hL htau j).1)
  have hsum1 : ∑ j ∈ Finset.range s, pochRatioProd tau L j ≤ (s : ℝ) := by
    calc ∑ j ∈ Finset.range s, pochRatioProd tau L j
        ≤ ∑ _j ∈ Finset.range s, (1 : ℝ) :=
          Finset.sum_le_sum (fun j _ => (pochRatioProd_bounds_quadrant hL htau j).2)
      _ = (s : ℝ) := by simp
  constructor
  · linarith [mul_nonneg hc0 hsum0]
  · have hmul : c2MinusOne tau L * ∑ j ∈ Finset.range s, pochRatioProd tau L j ≤ (1 / 2) * (s : ℝ) :=
      mul_le_mul hc1 hsum1 hsum0 (by norm_num)
    linarith

lemma strip_step_ratio_bound (i : ℕ) {tau : ℝ} (ht0 : 1 / 2 < tau) (ht1 : tau ≤ 1) :
    0 ≤ casimirP0 i tau 0 / casimirP2 i tau 0 ∧
      casimirP0 i tau 0 / casimirP2 i tau 0 ≤ ((i : ℝ) + 1) ^ 2 / ((i : ℝ) + 2) ^ 2 := by
  unfold casimirP0 casimirP2
  dsimp only
  have hs : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hp2_pos : 0 < ((i : ℝ) + 2) * ((i : ℝ) + (0 + tau) + 1 / 2) *
      ((i : ℝ) + (tau + 2) / 2) * ((i : ℝ) + (0 + tau + 0 + 3) / 2) :=
    mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  have hp0_nonneg : 0 ≤ ((i : ℝ) + 3 / 2) * ((i : ℝ) + (0 + tau)) *
      ((i : ℝ) + (tau + 1) / 2) * ((i : ℝ) + (0 + tau + 0 + 2) / 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
  constructor
  · exact div_nonneg hp0_nonneg (le_of_lt hp2_pos)
  · have hden2_pos : 0 < ((i : ℝ) + 2) ^ 2 := sq_pos_of_pos (by linarith)
    rw [div_le_div_iff₀ hp2_pos hden2_pos]
    set x : ℝ := 1 - tau
    have hx0 : 0 ≤ x := by dsimp [x]; linarith
    have hw0 : 0 < 1 - 2 * x := by dsimp [x]; linarith
    have htau_x : tau = 1 - x := by dsimp [x]; ring
    rw [htau_x]
    have hcf_pos : 0 ≤ ((i : ℝ) + 2) * ((i : ℝ) + (3 - x) / 2) :=
      mul_nonneg (by linarith) (by linarith)
    have hdiff : ((i : ℝ) + 2) * ((i : ℝ) + (0 + (1 - x)) + 1 / 2) *
        ((i : ℝ) + (1 - x + 2) / 2) * ((i : ℝ) + (0 + (1 - x) + 0 + 3) / 2) * ((i : ℝ) + 1) ^ 2 -
        ((i : ℝ) + 3 / 2) * ((i : ℝ) + (0 + (1 - x))) *
        ((i : ℝ) + (1 - x + 1) / 2) * ((i : ℝ) + (0 + (1 - x) + 0 + 2) / 2) * ((i : ℝ) + 2) ^ 2 =
        (((i : ℝ) + 2) * ((i : ℝ) + (3 - x) / 2)) *
          (x * (8 * (i : ℝ) ^ 2 + 3 * (i : ℝ) * (1 - 2 * x) + 19 * (i : ℝ) +
            4 * (1 - 2 * x) + 10) / 8) := by
      ring
    have hinner : 0 ≤ x * (8 * (i : ℝ) ^ 2 + 3 * (i : ℝ) * (1 - 2 * x) + 19 * (i : ℝ) +
        4 * (1 - 2 * x) + 10) / 8 := by
      have hpoly : 0 ≤ 8 * (i : ℝ) ^ 2 + 3 * (i : ℝ) * (1 - 2 * x) + 19 * (i : ℝ) +
          4 * (1 - 2 * x) + 10 := by
        nlinarith [sq_nonneg (i : ℝ), mul_nonneg hs (le_of_lt hw0)]
      exact div_nonneg (mul_nonneg hx0 hpoly) (by norm_num)
    nlinarith [mul_nonneg hcf_pos hinner]

lemma strip_pochRatioProd_bound {tau : ℝ} (ht0 : 1 / 2 < tau) (ht1 : tau ≤ 1) (j : ℕ) :
    0 ≤ pochRatioProd tau 0 j ∧ pochRatioProd tau 0 j ≤ 1 / ((j : ℝ) + 1) ^ 2 := by
  induction j with
  | zero =>
    unfold pochRatioProd
    simp
  | succ k ih =>
    unfold pochRatioProd
    obtain ⟨hr0, hr1⟩ := strip_step_ratio_bound k ht0 ht1
    constructor
    · exact mul_nonneg ih.1 hr0
    · have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      calc pochRatioProd tau 0 k * (casimirP0 k tau 0 / casimirP2 k tau 0)
          ≤ (1 / ((k : ℝ) + 1) ^ 2) * (((k : ℝ) + 1) ^ 2 / ((k : ℝ) + 2) ^ 2) :=
            mul_le_mul ih.2 hr1 hr0 (by positivity)
        _ = 1 / ((k : ℝ) + 2) ^ 2 := by field_simp
        _ = 1 / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by push_cast; ring

lemma sum_inv_sq_le_two (s : ℕ) :
    ∑ j ∈ Finset.range s, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  cases s with
  | zero => simp
  | succ n =>
    suffices h : ∑ j ∈ Finset.range (n + 1), (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((n : ℝ) + 1) by
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith
    induction n with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hstep : 1 / (((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
          1 / ((m : ℝ) + 1) - 1 / (((m + 1 : ℕ) : ℝ) + 1) := by
        have hcast : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by push_cast; ring
        rw [hcast, div_sub_div _ _ (ne_of_gt hm1) (ne_of_gt h2)]
        have hnum : (1 : ℝ) * ((m : ℝ) + 2) - ((m : ℝ) + 1) * 1 = 1 := by ring
        rw [hnum, div_le_div_iff₀ (sq_pos_of_pos h2) (mul_pos hm1 h2)]
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      linarith

/-- **Theorem B (Sharp Cleared Scalar-Strip Radial-Coefficient Bound)**:
    For `L = 0`, all `τ ∈ (1/2, 1]`, and all radial half-levels `s ∈ ℕ`,
    `0 < (2 τ - 1) b_s(τ, 0) ≤ 1`. -/
theorem radial_coeff_cleared_strip_bound {tau : ℝ} (ht0 : 1 / 2 < tau) (ht1 : tau ≤ 1) (s : ℕ) :
    0 < (2 * tau - 1) * radialEvenCoeff tau 0 s ∧
      (2 * tau - 1) * radialEvenCoeff tau 0 s ≤ 1 := by
  unfold radialEvenCoeff c2MinusOne
  dsimp only
  simp only [zero_add, add_zero]
  have h2t1 : 0 < 2 * tau - 1 := by linarith
  have ht_pos : 0 < tau := by linarith
  have htp1 : 0 < tau + 1 := by linarith
  have h2t1_ne : 2 * tau - 1 ≠ 0 := ne_of_gt h2t1
  have ht_ne : tau ≠ 0 := ne_of_gt ht_pos
  have htp1_ne : tau + 1 ≠ 0 := ne_of_gt htp1
  have hcle : (2 * tau - 1) * ((tau - 1) * (tau - 1) * tau /
      (tau * (2 * tau - 1) * (tau + 1))) = (tau - 1) ^ 2 / (tau + 1) := by
    field_simp
  have hdist : (2 * tau - 1) * (1 + (tau - 1) * (tau - 1) * tau /
      (tau * (2 * tau - 1) * (tau + 1)) *
      ∑ j ∈ Finset.range s, pochRatioProd tau 0 j) =
      (2 * tau - 1) + ((tau - 1) ^ 2 / (tau + 1)) *
        ∑ j ∈ Finset.range s, pochRatioProd tau 0 j := by
    calc (2 * tau - 1) * (1 + (tau - 1) * (tau - 1) * tau /
          (tau * (2 * tau - 1) * (tau + 1)) *
          ∑ j ∈ Finset.range s, pochRatioProd tau 0 j)
        = (2 * tau - 1) + ((2 * tau - 1) * ((tau - 1) * (tau - 1) * tau /
            (tau * (2 * tau - 1) * (tau + 1)))) *
            ∑ j ∈ Finset.range s, pochRatioProd tau 0 j := by ring
      _ = (2 * tau - 1) + ((tau - 1) ^ 2 / (tau + 1)) *
            ∑ j ∈ Finset.range s, pochRatioProd tau 0 j := by rw [hcle]
  rw [hdist]
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range s, pochRatioProd tau 0 j :=
    Finset.sum_nonneg (fun j _ => (strip_pochRatioProd_bound ht0 ht1 j).1)
  have hsum2 : ∑ j ∈ Finset.range s, pochRatioProd tau 0 j ≤ 2 := by
    calc ∑ j ∈ Finset.range s, pochRatioProd tau 0 j
        ≤ ∑ j ∈ Finset.range s, 1 / ((j : ℝ) + 1) ^ 2 :=
          Finset.sum_le_sum (fun j _ => (strip_pochRatioProd_bound ht0 ht1 j).2)
      _ ≤ 2 := sum_inv_sq_le_two s
  have hcoef0 : 0 ≤ (tau - 1) ^ 2 / (tau + 1) := div_nonneg (sq_nonneg _) (le_of_lt htp1)
  constructor
  · linarith [mul_nonneg hcoef0 hsum0]
  · have hmul : ((tau - 1) ^ 2 / (tau + 1)) * ∑ j ∈ Finset.range s, pochRatioProd tau 0 j ≤
        ((tau - 1) ^ 2 / (tau + 1)) * 2 :=
      mul_le_mul_of_nonneg_left hsum2 hcoef0
    have hrat : (2 * tau - 1) + ((tau - 1) ^ 2 / (tau + 1)) * 2 ≤ 1 := by
      rw [← sub_nonneg]
      have : 1 - ((2 * tau - 1) + (tau - 1) ^ 2 / (tau + 1) * 2) =
          4 * tau * (1 - tau) / (tau + 1) := by
        field_simp
        ring
      rw [this]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt htp1)
    linarith

/-! ## Section 4: Margined True-Block Positivity, Crossing Contradiction, and Tile Enclosure -/

/-- Margined true-block positivity (`Loophole 3` closure). -/
theorem margined_true_block_nonneg {n : ℕ} (alpha Vtrue Vkap E : Fin n → ℝ)
    (herr : ∀ m : Fin n, |Vtrue m - Vkap m| ≤ E m)
    (hcert : 0 ≤ ∑ m : Fin n, alpha m * Vkap m - ∑ m : Fin n, |alpha m| * E m) :
    0 ≤ ∑ m : Fin n, alpha m * Vtrue m := by
  have hdiff : ∑ m : Fin n, alpha m * Vkap m - ∑ m : Fin n, alpha m * Vtrue m ≤
      ∑ m : Fin n, |alpha m| * E m := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum ?_
    intro m _
    have h1 : alpha m * Vkap m - alpha m * Vtrue m = -(alpha m * (Vtrue m - Vkap m)) := by ring
    rw [h1]
    calc -(alpha m * (Vtrue m - Vkap m))
        ≤ |alpha m * (Vtrue m - Vkap m)| := neg_le_abs _
      _ = |alpha m| * |Vtrue m - Vkap m| := abs_mul _ _
      _ ≤ |alpha m| * E m := mul_le_mul_of_nonneg_left (herr m) (abs_nonneg _)
  linarith

/-- Cleared scalar-strip true-block positivity on `τ ∈ (1/2, 1]`. -/
theorem cleared_strip_true_block_nonneg {n : ℕ} {tau : ℝ} (htau : 1 / 2 < tau)
    (alpha Vtrue Vkap E : Fin n → ℝ)
    (herr : ∀ m : Fin n, |(2 * tau - 1) * Vtrue m - (2 * tau - 1) * Vkap m| ≤ E m)
    (hcert : 0 ≤ ∑ m : Fin n, alpha m * ((2 * tau - 1) * Vkap m) -
      ∑ m : Fin n, |alpha m| * E m) :
    0 ≤ ∑ m : Fin n, alpha m * Vtrue m := by
  have h2t1 : 0 < 2 * tau - 1 := by linarith
  have hcl := margined_true_block_nonneg alpha
    (fun m => (2 * tau - 1) * Vtrue m) (fun m => (2 * tau - 1) * Vkap m) E herr hcert
  have hpull : ∑ m : Fin n, alpha m * ((2 * tau - 1) * Vtrue m) =
      (2 * tau - 1) * ∑ m : Fin n, alpha m * Vtrue m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro m _
    ring
  rw [hpull] at hcl
  exact nonneg_of_mul_nonneg_right hcl h2t1

/-- Fundamental conformal-bootstrap exclusion argument. -/
theorem crossing_sum_rule_contradiction {n k : ℕ}
    (alpha IdVec : Fin n → ℝ) (p : Fin k → ℝ) (V : Fin k → Fin n → ℝ)
    (hp : ∀ j : Fin k, 0 ≤ p j)
    (hcross : ∀ m : Fin n, IdVec m + ∑ j : Fin k, p j * V j m = 0)
    (hid : 0 < ∑ m : Fin n, alpha m * IdVec m)
    (hsec : ∀ j : Fin k, 0 ≤ ∑ m : Fin n, alpha m * V j m) :
    False := by
  have hzero : ∑ m : Fin n, alpha m * (IdVec m + ∑ j : Fin k, p j * V j m) = 0 := by
    simp [hcross]
  have hexpand : ∑ m : Fin n, alpha m * (IdVec m + ∑ j : Fin k, p j * V j m) =
      (∑ m : Fin n, alpha m * IdVec m) +
        ∑ j : Fin k, p j * (∑ m : Fin n, alpha m * V j m) := by
    calc ∑ m : Fin n, alpha m * (IdVec m + ∑ j : Fin k, p j * V j m)
        = (∑ m : Fin n, alpha m * IdVec m) +
            ∑ m : Fin n, ∑ j : Fin k, p j * (alpha m * V j m) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro m _
          rw [mul_add, Finset.mul_sum]
          refine congrArg (alpha m * IdVec m + ·) (Finset.sum_congr rfl (fun j _ => by ring))
      _ = (∑ m : Fin n, alpha m * IdVec m) +
            ∑ j : Fin k, p j * (∑ m : Fin n, alpha m * V j m) := by
          rw [Finset.sum_comm]
          refine congrArg (_ + ·) (Finset.sum_congr rfl (fun j _ => by rw [Finset.mul_sum]))
  have htail : 0 ≤ ∑ j : Fin k, p j * (∑ m : Fin n, alpha m * V j m) :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hp j) (hsec j))
  linarith

/-- Null-state decoupling at the 3D scalar unitarity endpoint `Δ_ε = 1/2`. -/
theorem unitarity_endpoint_decoupling {lam coeff : ℝ}
    (hcoeff : coeff ≠ 0) (hnull : -(lam / 4) * coeff = 0) :
    lam = 0 := by
  have : -(lam / 4) = 0 := (mul_eq_zero.mp hnull).resolve_right hcoeff
  linarith

/-- Rational exclusion tile `[slo, shi] × [e1, e2]` (half-open `(1/2, e2]` when `e1 = 1/2`). -/
structure TileRect where
  slo : ℚ
  shi : ℚ
  e1  : ℚ
  e2  : ℚ
  deriving DecidableEq, Repr

/-- Membership of `(ds, de) ∈ ℝ × ℝ` in the exclusion set certified by tile `T`. -/
def TileRect.coversPoint (T : TileRect) (ds de : ℝ) : Prop :=
  (T.slo : ℝ) ≤ ds ∧ ds ≤ (T.shi : ℝ) ∧
  (if T.e1 = 1 / 2 then (1 / 2 : ℝ) < de else (T.e1 : ℝ) ≤ de) ∧ de ≤ (T.e2 : ℝ)

/-- Logical enclosure theorem combining a certified tile pavement of
    `[slo_ext, shi_ext] × (1/2, 3] \ (slo_in, shi_in) × (elo_in, ehi_in)` with the
    unitarity-endpoint exclusion at `Δ_ε = 1/2` and the critical-exponent dictionary. -/
theorem ising3d_enclosure_from_pavement
    {slo_ext shi_ext slo_in shi_in elo_in ehi_in : ℚ}
    (tiles : List TileRect)
    (helo_pos : (elo_in : ℝ) < (ehi_in : ℝ))
    (hehi_lt3 : (ehi_in : ℝ) < 3)
    (hcover : ∀ ds de : ℝ,
      (slo_ext : ℝ) ≤ ds → ds ≤ (shi_ext : ℝ) →
      (1 / 2 : ℝ) < de → de ≤ 3 →
      ¬ ((slo_in : ℝ) < ds ∧ ds < (shi_in : ℝ) ∧ (elo_in : ℝ) < de ∧ de < (ehi_in : ℝ)) →
      ∃ T ∈ tiles, T.coversPoint ds de)
    {ds de : ℝ}
    (hds_lo : (slo_ext : ℝ) ≤ ds) (hds_hi : ds ≤ (shi_ext : ℝ))
    (hde_lo : (1 / 2 : ℝ) ≤ de) (hde_hi : de ≤ 3)
    (hno_half : de ≠ 1 / 2)
    (hexcl : ∀ T ∈ tiles, ¬ T.coversPoint ds de) :
    ((slo_in : ℝ) < ds ∧ ds < (shi_in : ℝ) ∧ (elo_in : ℝ) < de ∧ de < (ehi_in : ℝ)) ∧
    (2 * (slo_in : ℝ) - 1 < 2 * ds - 1 ∧ 2 * ds - 1 < 2 * (shi_in : ℝ) - 1) ∧
    (1 / (3 - (elo_in : ℝ)) < 1 / (3 - de) ∧ 1 / (3 - de) < 1 / (3 - (ehi_in : ℝ))) := by
  have hde_gt : (1 / 2 : ℝ) < de := lt_of_le_of_ne hde_lo (Ne.symm hno_half)
  have hin : (slo_in : ℝ) < ds ∧ ds < (shi_in : ℝ) ∧ (elo_in : ℝ) < de ∧ de < (ehi_in : ℝ) := by
    by_contra hnot
    obtain ⟨T, hTmem, hTcov⟩ := hcover ds de hds_lo hds_hi hde_gt hde_hi hnot
    exact hexcl T hTmem hTcov
  obtain ⟨hs1, hs2, he1, he2⟩ := hin
  refine ⟨⟨hs1, hs2, he1, he2⟩, ⟨by linarith, by linarith⟩, ?_⟩
  have h3_ehi : 0 < 3 - (ehi_in : ℝ) := by linarith
  have h3_de  : 0 < 3 - de := by linarith
  have h3_elo : 0 < 3 - (elo_in : ℝ) := by linarith [helo_pos]
  exact ⟨one_div_lt_one_div_of_lt h3_de (by linarith),
         one_div_lt_one_div_of_lt h3_ehi (by linarith)⟩

#print axioms zsqrt2Nonneg_sound
#print axioms bernstein1D_pos
#print axioms bernstein1D_nonneg
#print axioms bernstein2D_nonneg
#print axioms bernstein3D_nonneg
#print axioms tail_compactification_sound
#print axioms spin_twist_diagonal_split_sound
#print axioms radial_coeff_uniform_quadrant_bound
#print axioms radial_coeff_cleared_strip_bound
#print axioms margined_true_block_nonneg
#print axioms cleared_strip_true_block_nonneg
#print axioms crossing_sum_rule_contradiction
#print axioms unitarity_endpoint_decoupling
#print axioms ising3d_enclosure_from_pavement

end PC10886
