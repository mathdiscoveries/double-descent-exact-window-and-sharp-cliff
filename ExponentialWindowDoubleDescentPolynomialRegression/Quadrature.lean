/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Contour
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Integrals against a sum of waves

Let `N = n - 1`. The waves `wv N ξ, wv N (ξ + 1), ..., wv N (ξ + J₀ - 1)` have the same value at
each node, and `waveSum N ξ J₀` is their sum. For `n ≥ 2` and an entire function `f`,
`quadrature_identity` writes the difference between the integral of `f(x) waveSum N ξ J₀ x` over
`[-1 - 1/N, 1 + 1/N]` and the node sum `(2/N) ∑ f(x_i) wv N ξ x_i` as a sum of integrals over the
sides of rectangles. Here `x_i` are the equispaced points. The file also has lower bounds for the
denominator `wv N 1 z - 1` in these integrals. The bound for the error is `quadrature_of_bounds` in
`QuadratureSides.lean`. Adapted from the Lean package of our earlier result on equispaced nodes.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-- The sum of the waves with the frequencies `ξ, ..., ξ + J₀ - 1`. -/
def waveSum (N ξ : ℝ) (J₀ : ℕ) (z : ℂ) : ℂ := ∑ j ∈ Finset.range J₀, wv N (ξ + j) z

theorem differentiable_waveSum (N ξ : ℝ) (J₀ : ℕ) : Differentiable ℂ (waveSum N ξ J₀) := by
  unfold waveSum
  exact Differentiable.fun_sum fun j _ => differentiable_wv N _

theorem waveSum_mul (N ξ : ℝ) (J₀ : ℕ) (z : ℂ) :
    waveSum N ξ J₀ z * (wv N 1 z - 1) = wv N (ξ + J₀) z - wv N ξ z := by
  induction J₀ with
  | zero => simp [waveSum]
  | succ k ih =>
    rw [waveSum, Finset.sum_range_succ, ← waveSum, add_mul, ih, mul_sub, ← wv_add, mul_one]
    push_cast
    rw [add_assoc]
    ring

theorem norm_wv_le {N ξ m : ℝ} (hN : 0 ≤ N) (h : |ξ| ≤ m) (z : ℂ) :
    ‖wv N ξ z‖ ≤ Real.exp (Real.pi * N * m * |z.im|) := by
  rw [norm_wv]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg hN]
  gcongr

theorem norm_waveSum_le {N ξ m : ℝ} (hN : 0 ≤ N) {J₀ : ℕ} (h : ∀ j < J₀, |ξ + j| ≤ m) (z : ℂ) :
    ‖waveSum N ξ J₀ z‖ ≤ J₀ * Real.exp (Real.pi * N * m * |z.im|) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj =>
    norm_wv_le hN (h j (Finset.mem_range.1 hj)) z).trans (le_of_eq ?_))
  simp

/-- The quadrature identity, with all error terms. -/
theorem quadrature_identity {n : ℕ} (hn : 2 ≤ n) {e : ℝ} (he : 0 < e) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (ξ : ℝ) (J₀ : ℕ) :
    let N := (n : ℝ) - 1
    let L := -1 - 1 / N
    let R := 1 + 1 / N
    let F := fun z => f z * waveSum N ξ J₀ z
    let D := fun z => f z * wv N ξ z / (wv N 1 z - 1)
    let U := fun z => f z * wv N (ξ + J₀) z / (wv N 1 z - 1)
    (∫ x : ℝ in L..R, F x) - 2 / (N : ℂ) * ∑ i, f (equispaced n i : ℝ) * wv N ξ (equispaced n i : ℝ) =
      (∫ x : ℝ in L..R, U (x + (e : ℂ) * Complex.I)) -
        (∫ x : ℝ in L..R, D (x + ((-e : ℝ) : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (-e)..e, D (R + y * Complex.I)) +
        Complex.I * (∫ y : ℝ in (-e)..e, D (L + y * Complex.I)) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..e, F (R + y * Complex.I)) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..e, F (L + y * Complex.I)) := by
  intro N L R F D U
  have hN : 0 < N := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [N]; linarith
  have h1 := rectInt_nodes hn he (Φ := fun z => f z * wv N ξ z) (hf.mul (differentiable_wv N ξ))
  have hF : Differentiable ℂ F := hf.mul (differentiable_waveSum N ξ J₀)
  have h2 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨L, 0⟩ ⟨R, e⟩
    hF.differentiableOn
  simp only [Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul] at h2
  have hne : ∀ x : ℝ, wv N 1 ((x : ℂ) + (e : ℂ) * Complex.I) - 1 ≠ 0 := fun x h0 => by
    obtain ⟨k, hk⟩ := (wv_one_eq_one_iff hN).1 (sub_eq_zero.1 h0)
    have := congrArg Complex.im hk
    simp at this
    exact he.ne' this
  have htop : ∫ x : ℝ in L..R, F (x + (e : ℂ) * Complex.I) =
      (∫ x : ℝ in L..R, U (x + (e : ℂ) * Complex.I)) -
        ∫ x : ℝ in L..R, D (x + (e : ℂ) * Complex.I) := by
    have hc : ∀ g : ℂ → ℂ, Continuous g → IntervalIntegrable (fun x : ℝ =>
        g ((x : ℂ) + (e : ℂ) * Complex.I) / (wv N 1 ((x : ℂ) + (e : ℂ) * Complex.I) - 1))
          volume L R := fun g hg =>
      (Continuous.div (hg.comp (by fun_prop)) (((continuous_wv N 1).comp (by fun_prop)).sub
        continuous_const) hne).intervalIntegrable _ _
    refine Eq.trans ?_ (intervalIntegral.integral_sub
      (hc (fun z => f z * wv N (ξ + J₀) z) (hf.continuous.mul (continuous_wv N _)))
      (hc (fun z => f z * wv N ξ z) (hf.continuous.mul (continuous_wv N _))))
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [F, U, D]
    rw [← sub_div, eq_div_iff (hne x), mul_assoc, waveSum_mul]
    ring
  rw [rectInt] at h1
  change _ = 2 / ((N : ℝ) : ℂ) * ∑ i, f (equispaced n i : ℝ) * wv N ξ (equispaced n i : ℝ) at h1
  rw [← h1]
  rw [htop] at h2
  linear_combination h2

theorem two_le_norm_wv_sub_one {N : ℝ} {z : ℂ} (h : 1 ≤ N * |z.im|) :
    ‖wv N 1 z‖ / 2 ≤ ‖wv N 1 z - 1‖ ∧ 1 / 2 ≤ ‖wv N 1 z - 1‖ := by
  have h1 := norm_wv N 1 z
  have h2 := abs_norm_sub_norm_le (wv N 1 z) 1
  rw [norm_one] at h2
  have hpi := Real.pi_gt_three
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rcases le_total 0 z.im with h3 | h3
  · rw [abs_of_nonneg h3] at h
    have h4 : ‖wv N 1 z‖ ≤ 1 / 2 := by
      rw [h1, one_div]
      calc _ ≤ Real.exp (-1) := Real.exp_le_exp.2 (by nlinarith)
        _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
        _ ≤ _ := inv_anti₀ two_pos he1
    have := (abs_le.1 h2).1
    have h5 := norm_nonneg (wv N 1 z)
    constructor <;> linarith
  · rw [abs_of_nonpos h3] at h
    have h4 : 2 ≤ ‖wv N 1 z‖ := by
      rw [h1]
      exact he1.trans (Real.exp_le_exp.2 (by nlinarith))
    have := (abs_le.1 h2).2
    constructor <;> linarith

/-- On the vertical sides the denominator is at least `1`. -/
theorem one_le_norm_wv_side {N : ℝ} (hN : 0 < N) {k : ℤ} {x : ℝ}
    (hx : x = -1 + (2 * k + 1) / N) (y : ℝ) :
    1 ≤ ‖wv N 1 ((x : ℂ) + y * Complex.I) - 1‖ := by
  have h : wv N 1 ((x : ℂ) + y * Complex.I) = -(Real.exp (-(Real.pi * N * y)) : ℂ) := by
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [wv, hx, show ((Real.pi * N * 1 : ℝ) : ℂ) * ((((-1 + (2 * k + 1) / N : ℝ) : ℂ) +
      y * Complex.I) + 1) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) +
        (Real.pi * Complex.I + ((-(Real.pi * N * y) : ℝ) : ℂ)) by
        push_cast; field_simp; linear_combination (N * y : ℂ) * Complex.I_sq,
      Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I,
      Complex.ofReal_exp]
    ring
  rw [h, show -(Real.exp (-(Real.pi * N * y)) : ℂ) - 1 =
    -((Real.exp (-(Real.pi * N * y)) + 1 : ℝ) : ℂ) by push_cast; ring, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  linarith [Real.exp_pos (-(Real.pi * N * y))]

end ExponentialWindow
