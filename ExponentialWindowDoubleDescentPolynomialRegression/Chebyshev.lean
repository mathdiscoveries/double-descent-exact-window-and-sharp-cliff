/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Weights
public import ExponentialWindowDoubleDescentPolynomialRegression.JacobiSpec
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ChebyshevGauss
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# The Chebyshev polynomials as orthonormal polynomials

For the weight `η` the orthonormal polynomials are `1, √2 T_1, √2 T_2, ...`. The rectangle rule with the
nodes `cos(π j/N)`, `0 ≤ j < 2N`, integrates `T_k` exactly unless `k > 0` is a multiple of `2N`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

theorem integral_eval_mul_arcsine (q : ℝ[X]) :
    ∫ x in (-1 : ℝ)..1, q.eval x * arcsine x = 1 / Real.pi * ∫ x, q.eval x ∂Chebyshev.measureT := by
  rw [integral_mul_arcsine (fun x => q.eval x), Chebyshev.integral_measureT_eq_integral_cos]

theorem isWeight_arcsine : IsWeight arcsine := ⟨intervalIntegrable_arcsine, integral_arcsine⟩

/-- The orthonormal polynomials `1, √2 T_1, √2 T_2, ...` of the arcsine density. -/
def chebOrth (k : ℕ) : ℝ[X] := if k = 0 then 1 else C √2 * Chebyshev.T ℝ k

theorem chebOrth_zero : chebOrth 0 = 1 := ite_eq_left rfl

theorem chebOrth_of_ne {k : ℕ} (hk : k ≠ 0) : chebOrth k = C √2 * Chebyshev.T ℝ k := ite_eq_right hk

theorem degree_chebOrth (k : ℕ) : (chebOrth k).degree = k := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [chebOrth_zero, degree_one, Nat.cast_zero]
  · rw [chebOrth_of_ne hk, degree_C_mul (by positivity), Chebyshev.degree_T]
    simp

theorem isOrthonormal_chebOrth : IsOrthonormal arcsine chebOrth := by
  have hpi := Real.pi_ne_zero
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  refine ⟨degree_chebOrth, fun j k => ?_⟩
  have h0 : ∀ x, (chebOrth j).eval x * (chebOrth k).eval x = (chebOrth j * chebOrth k).eval x :=
    fun x => (eval_mul).symm
  simp_rw [h0]
  rw [integral_eval_mul_arcsine]
  simp_rw [← h0]
  have hT : ∀ k : ℕ, chebOrth k = C (if k = 0 then 1 else √2) * Chebyshev.T ℝ k := fun k => by
    rcases eq_or_ne k 0 with rfl | hk
    · simp [chebOrth]
    · rw [chebOrth_of_ne hk, ite_eq_right hk]
  simp_rw [hT, eval_mul, eval_C]
  have h3 : ∀ x : ℝ, (if j = 0 then (1 : ℝ) else √2) * (Chebyshev.T ℝ j).eval x *
      ((if k = 0 then 1 else √2) * (Chebyshev.T ℝ k).eval x) =
      ((if j = 0 then (1 : ℝ) else √2) * (if k = 0 then 1 else √2)) *
        ((Chebyshev.T ℝ j).eval x * (Chebyshev.T ℝ k).eval x) := fun x => by ring
  simp_rw [h3]
  rw [integral_const_mul]
  rcases eq_or_ne j k with rfl | h
  · rw [ite_eq_left rfl]
    rcases eq_or_ne j 0 with rfl | hj
    · have := Chebyshev.integral_eval_T_real_mul_self_measureT_zero
      simp only [Nat.cast_zero] at this ⊢
      rw [this]
      simp [hpi]
    · rw [Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero hj, ite_eq_right hj, h2]
      field_simp
  · rw [Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne h, ite_eq_right h, mul_zero,
      mul_zero]

theorem eval_chebOrth_cos (k : ℕ) (θ : ℝ) :
    (chebOrth k).eval (Real.cos θ) = if k = 0 then 1 else √2 * Real.cos (k * θ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [chebOrth_zero, eval_one, ite_eq_left rfl]
  · rw [chebOrth_of_ne hk, eval_mul, eval_C, Chebyshev.T_real_cos, ite_eq_right hk]
    simp

/-- The sum of `cos(π j k/N)` over a full period of `j`. -/
theorem sum_cos_period {N : ℕ} (hN : N ≠ 0) (k : ℕ) :
    ∑ j ∈ Finset.range (2 * N), Real.cos (k * (Real.pi * j / N)) =
      if 2 * N ∣ k then 2 * (N : ℝ) else 0 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    have h1 : ∀ j ∈ Finset.range (2 * N), Real.cos (((2 * N * m : ℕ) : ℝ) * (Real.pi * j / N)) = 1 :=
      fun j _ => by
        have : ((2 * N * m : ℕ) : ℝ) * (Real.pi * j / N) = ((m * j : ℕ) : ℝ) * (2 * Real.pi) := by
          push_cast
          field_simp
        rw [this, Real.cos_nat_mul_two_pi]
    rw [Finset.sum_congr rfl h1]
    simp
  · set z := Complex.exp (((k : ℝ) * (Real.pi / N) : ℝ) * Complex.I) with hz
    have h1 : z ≠ 1 := by
      rw [hz, Ne, Complex.exp_eq_one_iff]
      rintro ⟨m, hm⟩
      have h2 : ((k : ℝ) * (Real.pi / N) : ℝ) = (m * (2 * Real.pi) : ℝ) := by
        have h3 : ((((k : ℝ) * (Real.pi / N) : ℝ) : ℂ)) = ((m * (2 * Real.pi) : ℝ) : ℂ) := by
          refine mul_right_cancel₀ Complex.I_ne_zero ?_
          rw [hm]
          push_cast
          ring
        exact_mod_cast h3
      have h4 : (k : ℝ) = 2 * N * m := by
        field_simp at h2
        linarith
      have h5 : (k : ℤ) = 2 * N * m := by exact_mod_cast h4
      exact h (by exact_mod_cast Dvd.intro m h5.symm)
    have h2 : z ^ (2 * N) = 1 := by
      rw [hz, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨k, ?_⟩
      push_cast
      field_simp
    have h3 := geom_sum_eq h1 (2 * N)
    rw [h2, sub_self, zero_div] at h3
    have h4 : ∀ j ∈ Finset.range (2 * N), Real.cos (k * (Real.pi * j / N)) = (z ^ j).re := fun j _ => by
      rw [hz, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        Complex.exp_ofReal_mul_I_re]
      congr 1
      ring
    rw [Finset.sum_congr rfl h4, ← Complex.re_sum, h3, Complex.zero_re]

theorem sum_range_even_odd (f : ℕ → ℝ) (m : ℕ) : ∑ j ∈ Finset.range (2 * m), f j =
    ∑ j ∈ Finset.range m, f (2 * j) + ∑ j ∈ Finset.range m, f (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- The sum of `cos(k π (2j+1)/(2n))` over a full period of `j` is `0` for `0 < k < 2n`. -/
theorem sum_cos_midpoint {n k : ℕ} (hk : 0 < k) (hkn : k < 2 * n) :
    ∑ j ∈ Finset.range (2 * n), Real.cos (k * (Real.pi * (2 * j + 1) / (2 * n))) = 0 := by
  have hn : n ≠ 0 := by omega
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have h1 := sum_cos_period (N := 2 * n) (by omega) k
  have h2 := sum_cos_period (N := n) hn k
  rw [ite_eq_right (fun h => absurd (Nat.le_of_dvd hk h) (by omega))] at h1 h2
  rw [sum_range_even_odd] at h1
  have h3 : ∀ j : ℕ, Real.cos (k * (Real.pi * ((2 * j : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ))) =
      Real.cos (k * (Real.pi * j / n)) := fun j => by
    congr 2
    push_cast
    field_simp
  simp_rw [h3] at h1
  rw [h2, zero_add] at h1
  push_cast at h1
  exact h1

end ExponentialWindow
