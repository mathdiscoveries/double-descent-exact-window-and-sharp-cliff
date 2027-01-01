/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.EquiCliff
public import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Equispaced nodes, all `p` on one side of the cliff

The last paragraph of Section 6.6 of the written proof, in the setting of `equispaced_cliff`. The variance does not
grow with `p ≥ n`, so for all large `n` its value at `⌊π n/2 - T W_n⌋` is a lower bound for `n ≤ p ≤ π n/2 - T W_n` and an
upper bound for `p ≥ π n/2 - T W_n` (`equispaced_one_side`).
Two examples show that conditions of the main theorem are needed: `V(n,1) = 1/n` at any `n ≥ 1` nodes (`variance_one`),
and along `p = ⌊π n/2⌋`, `n ≥ 1`, the ratio `p/n` lies strictly between `0` and `π/2`, but the variance has a limit less than `1`
(`equispaced_floor_inside`).
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-- The design matrix of one coefficient is a column of equal entries `1` or `-1`. -/
theorem variance_one {w : ℝ → ℝ} (hw : IsWeight w) {φ : ℕ → ℝ[X]} (hφ : IsOrthonormal w φ) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → ℝ) : variance φ x 1 = 1 / n := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, φ 0 = C c := ⟨_, eq_C_of_degree_le_zero (by rw [hφ.1 0]; simp)⟩
  have hc2 : c * c = 1 := by
    have h := hφ.2 0 0
    simp only [hc, eval_C, ite_true] at h
    rwa [intervalIntegral.integral_const_mul, hw.integral_eq_one, mul_one] at h
  have hA : ∀ i k, design φ x 1 i k = c := fun i k => by
    simp [design, hc]
  have hG : ((design φ x 1)ᵀ * design φ x 1)⁻¹ = Matrix.of fun _ _ => 1 / (n : ℝ) := by
    refine inv_eq_right_inv ?_
    ext i j
    obtain rfl : i = j := Subsingleton.elim _ _
    rw [one_apply_eq, Matrix.mul_apply]
    simp only [Matrix.mul_apply, transpose_apply, hA, hc2, of_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    field_simp
  have hP : ∀ k i, pinv (design φ x 1) k i = c / n := fun k i => by
    rw [pinv, ite_eq_left hn, hG]
    simp [Matrix.mul_apply, hA]
    ring
  simp only [variance, hP, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  push_cast
  linear_combination hc2

/-- The bounds for all `p` on one side of the line `π n/2 - T W_n`, by the value at its integer part. -/
theorem equispaced_one_side {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) {φ : ℕ → ℝ[X]}
    (hφ : IsOrthonormal (jacobi α β) φ) (T : ℝ) :
    (∀ᶠ n : ℕ in atTop, n ≤ ⌊Real.pi / 2 * n - T * equiScale n⌋₊ ∧
      (∀ p : ℕ, n ≤ p → (p : ℝ) ≤ Real.pi / 2 * n - T * equiScale n →
        variance φ (equispaced n) ⌊Real.pi / 2 * n - T * equiScale n⌋₊ ≤ variance φ (equispaced n) p) ∧
      ∀ p : ℕ, Real.pi / 2 * n - T * equiScale n ≤ p →
        variance φ (equispaced n) p ≤ variance φ (equispaced n) ⌊Real.pi / 2 * n - T * equiScale n⌋₊) ∧
      (T < equiConst → ∀ b : ℝ, varLimit equiRatio (jacobi α β) (Real.pi / 2) < b →
        ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, Real.pi / 2 * n - T * equiScale n ≤ p →
          variance φ (equispaced n) p ≤ b) := by
  obtain ⟨hd, -, -, hx, -⟩ := equispaced_rate
  have hmono : ∀ {n p P : ℕ}, 2 ≤ n → n ≤ p → p ≤ P → variance φ (equispaced n) P ≤ variance φ (equispaced n) p := fun hn hnp hpP =>
    variance_le_of_le (isWeight_jacobi hα hβ) hφ ((hx _ hn).strictMono hd hn).injective hnp hpP
  have hfl : ∀ᶠ n : ℕ in atTop, n ≤ ⌊Real.pi / 2 * n - T * equiScale n⌋₊ := by
    have := (cliff_floor_facts (q := 2) two_pos one_lt_pi_div_two T).1
    simpa only [cliffScale_equi] using this
  have key : ∀ᶠ n : ℕ in atTop, n ≤ ⌊Real.pi / 2 * n - T * equiScale n⌋₊ ∧
      (∀ p : ℕ, n ≤ p → (p : ℝ) ≤ Real.pi / 2 * n - T * equiScale n →
        variance φ (equispaced n) ⌊Real.pi / 2 * n - T * equiScale n⌋₊ ≤ variance φ (equispaced n) p) ∧
      ∀ p : ℕ, Real.pi / 2 * n - T * equiScale n ≤ p →
        variance φ (equispaced n) p ≤ variance φ (equispaced n) ⌊Real.pi / 2 * n - T * equiScale n⌋₊ := by
    filter_upwards [hfl, eventually_ge_atTop 2] with n h hn
    exact ⟨h, fun p h1 h2 => hmono hn h1 (Nat.le_floor h2),
      fun p h1 => hmono hn h ((Nat.floor_mono h1).trans (by rw [Nat.floor_natCast]))⟩
  refine ⟨key, fun hT b hb => ?_⟩
  obtain ⟨-, -, -, -, -, H⟩ := equispaced_cliff
  filter_upwards [key, (((H α β hα hβ φ hφ).2 T).1 hT).eventually_le_const hb] with n h1 h2 p hp
  exact (h1.2.2 p hp).trans h2

/-- Growth does not follow from `0 < p/n < π/2` for a ratio that varies with `n`: here `T = 0`. -/
theorem equispaced_floor_inside {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) {φ : ℕ → ℝ[X]}
    (hφ : IsOrthonormal (jacobi α β) φ) :
    (∀ n : ℕ, 1 ≤ n → 0 < (⌊Real.pi / 2 * n⌋₊ : ℝ) / n ∧ (⌊Real.pi / 2 * n⌋₊ : ℝ) / n < Real.pi / 2) ∧
      varLimit equiRatio (jacobi α β) (Real.pi / 2) < 1 ∧
      Tendsto (fun n : ℕ => variance φ (equispaced n) ⌊Real.pi / 2 * n⌋₊) atTop
        (𝓝 (varLimit equiRatio (jacobi α β) (Real.pi / 2))) := by
  obtain ⟨-, -, -, hc, -, H⟩ := equispaced_cliff
  refine ⟨fun n hn => ?_, (H α β hα hβ φ hφ).1, ?_⟩
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := one_lt_pi_div_two
    constructor
    · have : n ≤ ⌊Real.pi / 2 * n⌋₊ := Nat.le_floor (by nlinarith)
      have : (0 : ℝ) < ⌊Real.pi / 2 * n⌋₊ := by exact_mod_cast hn.trans this
      positivity
    · rw [div_lt_iff₀ hn0]
      refine lt_of_le_of_ne (Nat.floor_le (by positivity)) fun h => ?_
      refine irrational_pi ⟨2 * (⌊Real.pi / 2 * n⌋₊ : ℚ) / n, ?_⟩
      push_cast
      rw [h]
      field_simp
  · simpa using ((H α β hα hβ φ hφ).2 0).1 (by linarith)

end ExponentialWindow
