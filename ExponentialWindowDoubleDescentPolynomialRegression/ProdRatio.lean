/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.KoksmaVar

/-!
# Ratios of products of distances at two nearby points

The written proof's Lemma 14 in the form that is needed: for points `t_i` in `[-1, 1]` that follow a density `M h`, the
quotient of `∏ |x - t_i|` and `∏ |x₀ - t_i|` is at most `e^{M (U^h(x) - U^h(x₀))}` times `e^{2 M S δ}` and a constant times a
power of `T/δ`, where `0 < δ < T ≤ 1/4`, `|x|, |x₀| ≤ T`, no point is nearer to `x₀` than `δ`, and `0 ≤ h`, with `h ≤ S` within
the distance `δ` of `x`. The difference of the two truncated logarithms has a variation of at most a constant plus
`4 log (3 T/δ)`, so no expansion at centres of mass is needed.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

theorem abs_log_near_one {T x : ℝ} (hT : T ≤ 1 / 4) (hx : |x| ≤ T) {δ : ℝ} (hδ : δ < T) : |flog δ x 1| ≤ 1 / 3 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have h3 : |x - 1| = 1 - x := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  rw [flog_of_le (by rw [h3]; linarith), h3, abs_le]
  have h4 : 0 < 1 - x := by linarith
  have h5 := Real.log_le_sub_one_of_pos h4
  have h6 := Real.one_sub_inv_le_log_of_pos h4
  have h7 : (1 - x)⁻¹ ≤ 4 / 3 := by rw [inv_le_comm₀ h4 (by norm_num)]; norm_num; linarith
  constructor <;> linarith

/-- Lemma 14 of the written proof, as a quotient: the products of the distances to the zeros at two
points near the centre are compared by the potential, up to `e^{2 M S δ}` and a constant times a power
of `T/δ`. -/
theorem prod_ratio_le {ι : Type} {s : Finset ι} {t : ι → ℝ} {M D : ℝ} {h : ℝ → ℝ} (H : Disc s t M h D) (hM : 0 ≤ M)
    (ht : ∀ i ∈ s, t i ∈ Set.Icc (-1 : ℝ) 1) (hi : IntervalIntegrable h volume (-1) 1)
    (hl : ∀ x ∈ Set.Icc (-1 : ℝ) 1, IntervalIntegrable (fun t => Real.log |x - t| * h t) volume (-1) 1)
    (h0 : ∀ᵐ t ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), 0 ≤ h t) {δ T S x x₀ : ℝ} (hδ : 0 < δ) (hδT : δ < T) (hT : T ≤ 1 / 4)
    (hx : |x| ≤ T) (hx₀ : |x₀| ≤ T) (hS : 0 ≤ S) (h1 : ∀ᵐ t ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), |x - t| ≤ δ → h t ≤ S)
    (hsep : ∀ i ∈ s, δ ≤ |x₀ - t i|) :
    ∏ i ∈ s, |x - t i| ≤ (∏ i ∈ s, |x₀ - t i|) *
      Real.exp (M * (potential h x - potential h x₀) + 2 * M * S * δ + D * (1 + 4 * Real.log (3 * T / δ) + 10 * Real.pi)) := by
  have hD := H.nonneg
  have hP0 : 0 < ∏ i ∈ s, |x₀ - t i| := Finset.prod_pos fun i hi => hδ.trans_le (hsep i hi)
  by_cases hz : ∃ i ∈ s, x = t i
  · obtain ⟨i, hi, h2⟩ := hz
    rw [Finset.prod_eq_zero hi (by rw [h2, sub_self, abs_zero])]
    positivity
  push Not at hz
  have hxI : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.1 (hx.trans (by linarith))
  have hx₀I : x₀ ∈ Set.Icc (-1 : ℝ) 1 := abs_le.1 (hx₀.trans (by linarith))
  have k1 := koksma_var H ht hi (g := fun t => flog δ x t - flog δ x₀ t) (G := fun v => dflog δ x v - dflog δ x₀ v)
    ((intervalIntegrable_dflog hδ x _ _).sub (intervalIntegrable_dflog hδ x₀ _ _)) fun y hy => by
      rw [intervalIntegral.integral_sub (intervalIntegrable_dflog hδ x _ _) (intervalIntegrable_dflog hδ x₀ _ _), flog_eq hδ x hy.2, flog_eq hδ x₀ hy.2]
      ring
  have k2 := integral_abs_dflog_sub hδ hδT hx hx₀
  have k3 : |flog δ x 1 - flog δ x₀ 1| ≤ 1 := by
    have := abs_sub (flog δ x 1) (flog δ x₀ 1)
    linarith [abs_log_near_one hT hx hδT, abs_log_near_one hT hx₀ hδT]
  have k4 : D * (|flog δ x 1 - flog δ x₀ 1| + ∫ v in (-1 : ℝ)..1, |dflog δ x v - dflog δ x₀ v|) ≤ D * (1 + 4 * Real.log (3 * T / δ) + 10 * Real.pi) :=
    mul_le_mul_of_nonneg_left (by linarith) hD
  have hfi : ∀ z, IntervalIntegrable (fun t => flog δ z t * h t) volume (-1) 1 := fun z => hi.continuousOn_mul (continuous_flog hδ z).continuousOn
  have k5 : ∫ y in (-1 : ℝ)..1, (flog δ x y - flog δ x₀ y) * h y = (∫ y in (-1 : ℝ)..1, flog δ x y * h y) - ∫ y in (-1 : ℝ)..1, flog δ x₀ y * h y := by
    rw [← intervalIntegral.integral_sub (hfi x) (hfi x₀)]
    exact intervalIntegral.integral_congr fun y _ => by ring
  have k6 := (integral_flog_sub hδ hS hi (hl x hxI) h0 h1).2
  have k7 : 0 ≤ (∫ t in (-1 : ℝ)..1, flog δ x₀ t * h t) - potential h x₀ := by
    rw [potential, ← intervalIntegral.integral_sub (hfi x₀) (hl x₀ hx₀I)]
    refine intervalIntegral.integral_nonneg_of_ae_restrict (by norm_num) ?_
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [h0, ae_restrict_of_ae (Measure.ae_ne volume x₀)] with t a1 a2
    rw [← sub_mul]
    exact mul_nonneg (sub_nonneg.2 (log_le_flog a2.symm)) a1
  have k8 : ∑ i ∈ s, Real.log |x - t i| ≤ ∑ i ∈ s, (flog δ x (t i) - flog δ x₀ (t i)) + ∑ i ∈ s, Real.log |x₀ - t i| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [flog_of_le (hsep i hi)]
    linarith [log_le_flog (δ := δ) (hz i hi)]
  have k9 := (abs_le.1 k1).2
  rw [k5] at k9
  have h2 : ∏ i ∈ s, |x - t i| = Real.exp (∑ i ∈ s, Real.log |x - t i|) := by
    rw [Real.exp_sum]; exact Finset.prod_congr rfl fun i hi => (Real.exp_log (abs_pos.2 (sub_ne_zero.2 (hz i hi)))).symm
  have h3 : ∏ i ∈ s, |x₀ - t i| = Real.exp (∑ i ∈ s, Real.log |x₀ - t i|) := by
    rw [Real.exp_sum]; exact Finset.prod_congr rfl fun i hi => (Real.exp_log (hδ.trans_le (hsep i hi))).symm
  rw [h2, h3, ← Real.exp_add, Real.exp_le_exp]
  have m1 := mul_le_mul_of_nonneg_left k6 hM
  have m2 := mul_nonneg hM k7
  have m3 : M * ((∫ y in (-1 : ℝ)..1, flog δ x y * h y) - ∫ y in (-1 : ℝ)..1, flog δ x₀ y * h y) =
      M * ((∫ y in (-1 : ℝ)..1, flog δ x y * h y) - potential h x) - M * ((∫ y in (-1 : ℝ)..1, flog δ x₀ y * h y) - potential h x₀) +
        M * (potential h x - potential h x₀) := by ring
  rw [m3] at k9
  linarith

end

end ExponentialWindow
