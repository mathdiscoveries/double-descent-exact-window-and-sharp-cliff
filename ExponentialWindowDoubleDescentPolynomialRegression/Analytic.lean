/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Converge
public import ExponentialWindowDoubleDescentPolynomialRegression.ExplicitRate
public import ExponentialWindowDoubleDescentPolynomialRegression.RateCases
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# No exceptional ratios for analytic densities with one peak

Let `ρ` be real analytic, let `r` have one peak, and let `1 < γ < γ₊`. Then `h_γ = 2 k ρ` on a set of positive measure would hold
on all of `(a, 1)`, with `a = a(γ)`. But `h_γ - ρ` tends to `0` at `a`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-! ## Analytic functions that agree on a set of positive measure -/

theorem eqOn_of_volume_pos {f g : ℝ → ℝ} {c d : ℝ} (hf : AnalyticOnNhd ℝ f (Set.Ioo c d))
    (hg : AnalyticOnNhd ℝ g (Set.Ioo c d)) (h : volume {x | x ∈ Set.Ioo c d ∧ f x = g x} ≠ 0) :
    Set.EqOn f g (Set.Ioo c d) := by
  have h1 : {x | x ∈ Set.Ioo c d ∧ f x = g x} ⊆ ⋃ k : ℕ,
      {x | x ∈ Set.Icc (c + 1 / ((k : ℝ) + 1)) (d - 1 / ((k : ℝ) + 1)) ∧ f x = g x} := by
    rintro x ⟨hx, hfg⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2))
    have h2 := hk.trans_le (min_le_left _ _)
    have h3 := hk.trans_le (min_le_right _ _)
    exact Set.mem_iUnion.2 ⟨k, ⟨by linarith, by linarith⟩, hfg⟩
  have h2 : ∃ k : ℕ, 0 < volume
      {x | x ∈ Set.Icc (c + 1 / ((k : ℝ) + 1)) (d - 1 / ((k : ℝ) + 1)) ∧ f x = g x} := by
    by_contra hcon
    push Not at hcon
    exact h (measure_mono_null h1 (measure_iUnion_null fun k => nonpos_iff_eq_zero.1 (hcon k)))
  obtain ⟨k, hk⟩ := h2
  obtain ⟨x, hx⟩ := exists_accPt_of_nullSingletonClass hk
  have h3 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have h4 : x ∈ Set.Icc (c + 1 / ((k : ℝ) + 1)) (d - 1 / ((k : ℝ) + 1)) := by
    have h5 := mem_closure_iff_clusterPt.2 hx.clusterPt
    have h6 := closure_mono (fun y hy => hy.1 : {x | x ∈ Set.Icc (c + 1 / ((k : ℝ) + 1))
      (d - 1 / ((k : ℝ) + 1)) ∧ f x = g x} ⊆ Set.Icc _ _) h5
    rwa [isClosed_Icc.closure_eq] at h6
  have h5 : x ∈ Set.Ioo c d := ⟨by linarith [h4.1], by linarith [h4.2]⟩
  refine hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_Ioo h5 ?_
  exact (accPt_iff_frequently_nhdsNE.1 hx).mono fun y hy => hy.2

theorem analyticOnNhd_arcsine : AnalyticOnNhd ℝ arcsine (Set.Ioo (-1) 1) := by
  intro x hx
  have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h2 : AnalyticAt ℝ (fun x : ℝ => √(1 - x ^ 2)) x := by
    have h3 : AnalyticAt ℝ (fun x : ℝ => 1 - x ^ 2) x := by fun_prop
    have h4 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun x : ℝ => √(1 - x ^ 2)) x := h3.contDiffAt.sqrt h1.ne'
    exact h4.analyticAt
  have h5 := Real.pi_pos
  have h6 := Real.sqrt_pos.2 h1
  exact analyticAt_const.div (analyticAt_const.mul h2) (by positivity)

section

variable {r a : ℝ → ℝ} (hr : IsDesign r) (hp : IsPeaked r) (hρ : AnalyticOnNhd ℝ (rho r) (Set.Ioo (-1) 1))

include hρ in
theorem analyticOnNhd_ratio : AnalyticOnNhd ℝ r (Set.Ioo (-1) 1) := by
  intro x hx
  have h1 := (hρ x hx).div (analyticOnNhd_arcsine x hx) (arcsine_pos hx).ne'
  refine h1.congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact mul_div_cancel_right₀ _ (arcsine_pos hy).ne'

include hr hρ in
/-- `G` is Lipschitz continuous on `[0, c]` for `c < 1`. -/
theorem innerMean_lipschitz {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) : ∃ L : ℝ, 0 < L ∧
    ∀ b ∈ Set.Icc 0 c, ∀ b' ∈ Set.Icc 0 c, |innerMean r b - innerMean r b'| ≤ L * |b - b'| := by
  have hpi := Real.pi_pos
  have h1 : ContDiffOn ℝ 1 r (Set.Icc 0 c) := fun x hx =>
    ((analyticOnNhd_ratio hρ x ⟨by linarith [hx.1], by linarith [hx.2, hc.2]⟩).contDiffAt).contDiffWithinAt
  obtain ⟨K, hK⟩ := h1.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 c) isCompact_Icc
  refine ⟨K + 1, by positivity, fun b hb b' hb' => ?_⟩
  have hbm : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb.1, hb.2.trans hc.2.le⟩
  have hbm' : b' ∈ Set.Icc (0 : ℝ) 1 := ⟨hb'.1, hb'.2.trans hc.2.le⟩
  have hi := intervalIntegrable_clamp_sin hr.continuousOn b 0 (Real.pi / 2)
  have hi' := intervalIntegrable_clamp_sin hr.continuousOn b' 0 (Real.pi / 2)
  rw [innerMean_eq_clamp hbm, innerMean_eq_clamp hbm', ← mul_sub,
    ← intervalIntegral.integral_sub hi hi', abs_mul,
    abs_of_pos (show 0 < 2 / Real.pi by positivity)]
  have h2 : ∀ s ∈ Set.uIoc 0 (Real.pi / 2),
      ‖clampRatio r (b * Real.sin s) - clampRatio r (b' * Real.sin s)‖ ≤ (K + 1) * |b - b'| :=
    fun s hs => by
      rw [Set.uIoc_of_le (by positivity)] at hs
      have hs' := Set.Ioc_subset_Icc_self hs
      have h3 := mul_sin_mem hbm hs'
      have h4 := mul_sin_mem hbm' hs'
      have h5 : 0 ≤ Real.sin s :=
        Real.sin_nonneg_of_nonneg_of_le_pi hs'.1 (by linarith [hs'.2])
      rw [clampRatio_eq (Icc_zero_one_sub h3), clampRatio_eq (Icc_zero_one_sub h4)]
      have h6 := hK.dist_le_mul (b * Real.sin s)
        ⟨h3.1, (mul_le_of_le_one_right hb.1 (Real.sin_le_one s)).trans hb.2⟩ (b' * Real.sin s)
        ⟨h4.1, (mul_le_of_le_one_right hb'.1 (Real.sin_le_one s)).trans hb'.2⟩
      rw [Real.dist_eq, Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg h5] at h6
      rw [Real.norm_eq_abs]
      refine h6.trans ?_
      have h7 : |b - b'| * Real.sin s ≤ |b - b'| :=
        mul_le_of_le_one_right (abs_nonneg _) (Real.sin_le_one s)
      have h8 : (0 : ℝ) ≤ K := K.2
      nlinarith [abs_nonneg (b - b')]
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const h2
  rw [sub_zero, abs_of_pos (show 0 < Real.pi / 2 by positivity), Real.norm_eq_abs] at h3
  calc 2 / Real.pi * _ ≤ 2 / Real.pi * ((K + 1) * |b - b'| * (Real.pi / 2)) := by gcongr
    _ = (K + 1) * |b - b'| := by field_simp

/-- `F(z) = ∫_γ^{γ₊} (1 - a(s)² z)^{-1/2} ds`. -/
def binomSum (r a : ℝ → ℝ) (γ : ℝ) (z : ℂ) : ℂ :=
  ∫ s in Set.Ioo γ (r 0), (1 - (a s : ℂ) ^ 2 * z) ^ (((-1 / 2 : ℝ)) : ℂ)

variable (ha : IsInnerInv r a) {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 (r 0))

include hr hp ha hγ in
theorem differentiableOn_binomSum :
    DifferentiableOn ℂ (binomSum r a γ) (Metric.ball 0 (1 / a γ ^ 2)) := by
  intro z₀ hz₀
  have hA := (ha γ hγ).1.1
  rw [mem_ball_zero_iff] at hz₀
  obtain ⟨R, hR1, hR2⟩ := exists_between hz₀
  have hR0 : 0 < R := (norm_nonneg _).trans_lt hR1
  set δ := 1 - a γ ^ 2 * R with hδ
  have hδ0 : 0 < δ := by
    have := (lt_div_iff₀ (by positivity)).1 hR2
    rw [hδ]
    linarith
  have hmeas : AEMeasurable (fun s => (a s : ℂ)) (volume.restrict (Set.Ioo γ (r 0))) :=
    Complex.measurable_ofReal.comp_aemeasurable
      ((ha.aemeasurable hr hp).mono_measure (Measure.restrict_mono (Ioo_sub_Ioo hr hp ha hγ) le_rfl))
  have hbase : ∀ s ∈ Set.Ioo γ (r 0), ∀ z ∈ Metric.ball (0 : ℂ) R,
      ‖(a s : ℂ) ^ 2 * z‖ ≤ 1 - δ := fun s hs z hz => by
    obtain ⟨h1, h2⟩ := mem_of_Ioo hr hp ha hγ hs
    rw [mem_ball_zero_iff] at hz
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h1.1.le, hδ, sub_sub_cancel]
    exact mul_le_mul (pow_le_pow_left₀ h1.1.le h2.le 2) hz.le (norm_nonneg _) (by positivity)
  have hslit : ∀ s ∈ Set.Ioo γ (r 0), ∀ z ∈ Metric.ball (0 : ℂ) R,
      1 - (a s : ℂ) ^ 2 * z ∈ Complex.slitPlane := fun s hs z hz => by
    refine Or.inl ?_
    have h1 := (Complex.re_le_norm _).trans (hbase s hs z hz)
    rw [Complex.sub_re, Complex.one_re]
    linarith
  have hlow : ∀ s ∈ Set.Ioo γ (r 0), ∀ z ∈ Metric.ball (0 : ℂ) R,
      δ ≤ ‖1 - (a s : ℂ) ^ 2 * z‖ := fun s hs z hz => by
    have h1 := norm_sub_norm_le (1 : ℂ) ((a s : ℂ) ^ 2 * z)
    rw [norm_one] at h1
    linarith [hbase s hs z hz]
  set F' : ℂ → ℝ → ℂ := fun z s => (((-1 / 2 : ℝ)) : ℂ) *
    (1 - (a s : ℂ) ^ 2 * z) ^ ((((-1 / 2 : ℝ)) : ℂ) - 1) * (-((a s : ℂ) ^ 2 * 1)) with hF'
  have hexp : ((((-1 / 2 : ℝ)) : ℂ) - 1) = ((-3 / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  have hF'm : ∀ z, AEStronglyMeasurable (F' z) (volume.restrict (Set.Ioo γ (r 0))) := fun z => by
    refine AEMeasurable.aestronglyMeasurable ?_
    exact ((((hmeas.pow_const 2).mul_const z).const_sub 1).pow_const _ |>.const_mul _).mul
      (((hmeas.pow_const 2).mul_const 1).neg)
  have hFm : ∀ z, AEStronglyMeasurable (fun s => (1 - (a s : ℂ) ^ 2 * z) ^ (((-1 / 2 : ℝ)) : ℂ))
      (volume.restrict (Set.Ioo γ (r 0))) := fun z =>
    ((((hmeas.pow_const 2).mul_const z).const_sub 1).pow_const _).aestronglyMeasurable
  have hz : z₀ ∈ Metric.ball (0 : ℂ) R := mem_ball_zero_iff.2 hR1
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioo γ (r 0)))
    (F := fun z s => (1 - (a s : ℂ) ^ 2 * z) ^ (((-1 / 2 : ℝ)) : ℂ)) (F' := F') (x₀ := z₀)
    (bound := fun _ => δ ^ (-3 / 2 : ℝ)) (Metric.isOpen_ball.mem_nhds hz)
    (Eventually.of_forall hFm) ?_ (hF'm z₀) ?_ (integrable_const _) ?_
  · exact key.2.differentiableAt.differentiableWithinAt
  · refine Integrable.mono' (integrable_const (δ ^ (-1 / 2 : ℝ))) (hFm z₀) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs => ?_)
    rw [Complex.norm_cpow_real]
    exact Real.rpow_le_rpow_of_nonpos hδ0 (hlow s hs z₀ hz) (by norm_num)
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs z hz' => ?_)
    obtain ⟨h1, -⟩ := mem_of_Ioo hr hp ha hγ hs
    rw [hF']
    rw [hexp, norm_mul, norm_mul, Complex.norm_cpow_real, norm_neg, mul_one, norm_pow,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h1.1.le]
    have h2 := Real.rpow_le_rpow_of_nonpos hδ0 (hlow s hs z hz') (show (-3 / 2 : ℝ) ≤ 0 by norm_num)
    have h3 : ‖(-1 / 2 : ℝ)‖ ≤ 1 := by norm_num [Real.norm_eq_abs, abs_div]
    have h4 : a s ^ 2 ≤ 1 := pow_le_one₀ h1.1.le h1.2.le
    have h5 : 0 ≤ ‖1 - (a s : ℂ) ^ 2 * z‖ ^ (-3 / 2 : ℝ) := by positivity
    calc _ ≤ 1 * ‖1 - (a s : ℂ) ^ 2 * z‖ ^ (-3 / 2 : ℝ) * 1 := by gcongr
      _ ≤ δ ^ (-3 / 2 : ℝ) := by linarith
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs z hz' => ?_)
    exact (((hasDerivAt_id z).const_mul ((a s : ℂ) ^ 2)).const_sub 1).cpow_const (hslit s hs z hz')

include hr hp ha hγ in
theorem innerSum_eq_binomSum {x : ℝ} (hx : x ∈ Set.Ioo (a γ) 1) :
    innerSum r a γ x = (binomSum r a γ ((1 / x ^ 2 : ℝ) : ℂ)).re := by
  have hA := (ha γ hγ).1.1
  have hx0 : 0 < x := hA.trans hx.1
  have h1 : binomSum r a γ ((1 / x ^ 2 : ℝ) : ℂ) = ((innerSum r a γ x : ℝ) : ℂ) := by
    rw [binomSum, innerSum, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    obtain ⟨h2, h3⟩ := mem_of_Ioo hr hp ha hγ hs
    have h4 : a s < x := h3.trans hx.1
    have h5 : 0 < x ^ 2 - a s ^ 2 := by nlinarith [h2.1]
    have h6 : 1 - a s ^ 2 * (1 / x ^ 2) = (x ^ 2 - a s ^ 2) / x ^ 2 := by field_simp
    have h7 : 0 < (x ^ 2 - a s ^ 2) / x ^ 2 := by positivity
    rw [abs_of_pos hx0, gapRatio, ite_eq_left h4]
    have h8 : (1 : ℂ) - (a s : ℂ) ^ 2 * ((1 / x ^ 2 : ℝ) : ℂ) =
        (((x ^ 2 - a s ^ 2) / x ^ 2 : ℝ) : ℂ) := by
      rw [← h6]
      push_cast
      ring
    rw [h8, ← Complex.ofReal_cpow h7.le]
    congr 1
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg h7.le, ← Real.sqrt_eq_rpow,
      Real.sqrt_div h5.le, Real.sqrt_sq hx0.le, inv_div]
  rw [h1, Complex.ofReal_re]

include hr hp ha hγ in
theorem analyticOnNhd_innerSum : AnalyticOnNhd ℝ (innerSum r a γ) (Set.Ioo (a γ) 1) := by
  have hA := (ha γ hγ).1.1
  intro x hx
  have hx0 : 0 < x := hA.trans hx.1
  have h1 : ((1 / x ^ 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (1 / a γ ^ 2) := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_left₀ hx.1 hA.le two_ne_zero)
  have h2 : AnalyticAt ℂ (binomSum r a γ) ((1 / x ^ 2 : ℝ) : ℂ) :=
    (differentiableOn_binomSum hr hp ha hγ).analyticOnNhd Metric.isOpen_ball _ h1
  have h3 : AnalyticAt ℝ (fun x : ℝ => 1 / x ^ 2) x :=
    analyticAt_const.div (by fun_prop) (by positivity)
  have h4 := AnalyticAt.comp (f := fun x : ℝ => 1 / x ^ 2) h2.re_ofReal h3
  refine h4.congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact (innerSum_eq_binomSum hr hp ha hγ hy).symm

include hr hp hρ ha hγ in
/-- On an interval to the right of `a(γ)`, `(h_γ - ρ)/η` is at most a constant times `√(γ - G(x))`, where
`G` is `innerMean r`. This bound tends to `0` at `a(γ)`, because `G` is continuous there and `G(a(γ)) = γ`. -/
theorem inner_excess_le : ∃ L > 0, ∃ c ∈ Set.Ioo (a γ) 1, ∀ x ∈ Set.Ioo (a γ) c,
    r 0 - innerSum r a γ x - r x ≤ 2 * √L * √(γ - innerMean r x) := by
  obtain ⟨hA, hGA⟩ := ha γ hγ
  set c := (a γ + 1) / 2 with hc
  have hc1 : a γ < c := by linarith [hA.2]
  have hc2 : c < 1 := by linarith [hA.2]
  obtain ⟨L, hL, h⟩ := innerMean_lipschitz hr hρ (c := c) ⟨hA.1.trans hc1, hc2⟩
  refine ⟨L, hL, c, ⟨hc1, hc2⟩, fun x hx => ?_⟩
  have hx0 : 0 < x := hA.1.trans hx.1
  have hx1 : x < 1 := hx.2.trans hc2
  have hxm : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
  have hxc := Set.Ioo_subset_Icc_self hxm
  obtain ⟨h1, h2⟩ := integral_gapRatio_inv hr hp ha hxm
  set g := innerMean r x with hg
  have hg1 : 1 ≤ g := by
    rw [← innerMean_one hr hp]
    exact innerMean_antitoneOn hr hp hxc ⟨zero_le_one, le_rfl⟩ hx1.le
  have hgγ : g < γ := by
    rw [hg, ← hGA]
    exact innerMean_lt hr hp (Set.Ioo_subset_Icc_self hA) hxc hx.1 (by
      have := innerMean_antitoneOn hr hp (Set.Ioo_subset_Icc_self hA) hxc hx.1.le
      rw [hGA] at this
      linarith [hγ.2])
  -- the part of the integral over `(1, γ]`
  have h3 : r 0 - innerSum r a γ x - r x = ∫ s in Set.Ioc 1 γ, gapRatio x (a s) := by
    have h4 : Set.Ioo 1 (r 0) = Set.Ioc 1 γ ∪ Set.Ioo γ (r 0) :=
      (Set.Ioc_union_Ioo_eq_Ioo hγ.1.le hγ.2).symm
    rw [h4, setIntegral_union (Set.disjoint_left.2 fun s hs hs' => hs'.1.not_ge hs.2)
      measurableSet_Ioo (h1.mono_set (Set.Ioc_subset_Ioo_right hγ.2))
      (h1.mono_set (Set.Ioo_subset_Ioo_left hγ.1.le))] at h2
    rw [innerSum, abs_of_pos hx0]
    linarith
  -- a bound for the integrand
  have h5 : ∀ s ∈ Set.Ioc 1 γ, gapRatio x (a s) ≤
      (Set.Ioc g γ).indicator (fun s => √L * (s - g) ^ (-1 / 2 : ℝ)) s := fun s hs => by
    have hs' : s ∈ Set.Ioo 1 (r 0) := ⟨hs.1, hs.2.trans_lt hγ.2⟩
    obtain ⟨h6, h7⟩ := ha s hs'
    by_cases h8 : a s < x
    · have h9 : g < s := by
        rw [hg, ← h7]
        exact innerMean_lt hr hp (Set.Ioo_subset_Icc_self h6) hxc h8 (by linarith [hγ.2])
      rw [Set.indicator_of_mem (show s ∈ Set.Ioc g γ from ⟨h9, hs.2⟩), gapRatio, ite_eq_left h8]
      have h10 := h (a s) ⟨h6.1.le, (h8.trans hx.2).le⟩ x ⟨hx0.le, hx.2.le⟩
      rw [h7, ← hg, abs_of_pos (sub_pos.2 h9), abs_sub_comm, abs_of_pos (sub_pos.2 h8)] at h10
      have h11 : 0 < s - g := sub_pos.2 h9
      have h12 : (s - g) * x ^ 2 ≤ L * (x ^ 2 - a s ^ 2) := by
        have : (s - g) * x ≤ L * (x ^ 2 - a s ^ 2) := by nlinarith [h6.1, sub_pos.2 h8]
        nlinarith [mul_pos h11 hx0]
      have h13 : 0 < x ^ 2 - a s ^ 2 := by nlinarith [h6.1]
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg h11.le, ← Real.sqrt_eq_rpow,
        ← div_eq_mul_inv, div_le_div_iff₀ (Real.sqrt_pos.2 h13) (Real.sqrt_pos.2 h11),
        ← Real.sqrt_mul hL.le]
      calc x * √(s - g) = √((s - g) * x ^ 2) := by
            rw [Real.sqrt_mul h11.le, Real.sqrt_sq hx0.le, mul_comm]
        _ ≤ _ := Real.sqrt_le_sqrt h12
    · rw [gapRatio, ite_eq_right h8]
      refine Set.indicator_nonneg (fun s hs => ?_) s
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (sub_nonneg.2 hs.1.le) _)
  have h6 : IntervalIntegrable (fun s : ℝ => √L * (s - g) ^ (-1 / 2 : ℝ)) volume g γ := by
    refine IntervalIntegrable.const_mul ?_ _
    have h7 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := γ - g)
      (show (-1 : ℝ) < -1 / 2 by norm_num)).comp_sub_right g
    simpa only [zero_add, sub_add_cancel] using h7
  have h7 : ∫ s in g..γ, √L * (s - g) ^ (-1 / 2 : ℝ) = 2 * √L * √(γ - g) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ (-1 / 2 : ℝ)) g, sub_self,
      integral_rpow (Or.inl (by norm_num)), show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      Real.zero_rpow (by norm_num), ← Real.sqrt_eq_rpow]
    ring
  have h6' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hgγ.le).1 h6
  rw [h3, ← h7, intervalIntegral.integral_of_le hgγ.le]
  refine (setIntegral_mono_on (h1.mono_set (Set.Ioc_subset_Ioo_right hγ.2)) ?_ measurableSet_Ioc
    h5).trans ?_
  · exact (h6'.integrable_indicator measurableSet_Ioc).integrableOn
  · rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 (Set.Ioc_subset_Ioc_left hg1)]

include hr hp hρ in
theorem exceptional_empty : exceptional r (density r) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem, exceptional_eq]
  rintro γ ⟨hγ1, k, hk⟩
  have hγ0 : 0 < γ := by linarith
  have hra := analyticOnNhd_ratio hρ
  rw [Measure.restrict_apply' measurableSet_Ioo] at hk
  have hae := (ae_restrict_iff' measurableSet_Ioo).1 (density_ge hr hγ1.le)
  -- `k ≥ 1`
  have hk1 : 1 ≤ k := by
    by_contra hcon
    have h1 : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
    refine hk.ne' (measure_mono_null (fun x hx => ?_) hae)
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall]
    refine ⟨hx.2, fun h2 => ?_⟩
    have h3 := hr.rho_pos hx.2
    have h4 : density r γ x = k * (2 * rho r x) := (div_eq_iff (by positivity)).1 hx.1
    nlinarith
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  rcases le_or_gt (ratioMax r) γ with h1 | h1
  · -- above the window `r` would be constant
    have h2 := (extremal_densities r hr).2.2 γ hγ0 (Or.inr h1)
    rw [ae_restrict_iff' measurableSet_Ioo] at h2
    have h3 : Set.EqOn r (fun _ => γ / (2 * k)) (Set.Ioo (-1) 1) := by
      refine eqOn_of_volume_pos hra analyticOnNhd_const ?_
      refine ne_of_gt (hk.trans_le (measure_mono_ae ?_))
      filter_upwards [h2] with x hx hxk
      have h4 := hr.rho_pos hxk.2
      have h5 : density r γ x = k * (2 * rho r x) := (div_eq_iff (by positivity)).1 hxk.1
      refine ⟨hxk.2, ?_⟩
      rw [hx hxk.2, rho] at h5
      have h6 : γ = k * (2 * r x) := mul_right_cancel₀ (arcsine_pos hxk.2).ne' (by linarith)
      rw [h6]
      field_simp
    obtain ⟨x, hx, h4⟩ := hp.not_constant
    have h5 : Set.EqOn r (fun _ => γ / (2 * k)) (Set.Icc (-1) 1) := by
      have := h3.of_subset_closure hr.continuousOn continuousOn_const Set.Ioo_subset_Icc_self
        (by rw [closure_Ioo (by norm_num)])
      exact this
    exact h4 ((h5 hx).trans (h5 ⟨by norm_num, zero_le_one⟩).symm)
  · -- inside the window
    rw [hp.ratioMax_eq hr] at h1
    have hγ' : γ ∈ Set.Ioo 1 (r 0) := ⟨hγ1, h1⟩
    have hex : ∀ s, ∃ y, s ∈ Set.Ioo 1 (r 0) → y ∈ Set.Ioo (0 : ℝ) 1 ∧ innerMean r y = s := fun s => by
      by_cases hs : s ∈ Set.Ioo 1 (r 0)
      · obtain ⟨y, hy, -⟩ := exists_innerMean hr hp hs
        exact ⟨y, fun _ => hy⟩
      · exact ⟨0, fun h => absurd h hs⟩
    choose a ha' using hex
    have ha : IsInnerInv r a := fun s hs => ha' s hs
    obtain ⟨hA, hGA⟩ := ha γ hγ'
    have h2 := (ae_restrict_iff' measurableSet_Ioo).1
      ((density_isExtremal hr hγ0).ae_eq hr (isExtremal_innerDensity hr hp ha hγ'))
    set E := {x | x ∈ Set.Ioo (a γ) 1 ∧ r 0 - innerSum r a γ x = 2 * k * r x} with hE
    have h3 : volume E ≠ 0 := by
      intro h0
      have h0' : volume (-E) = 0 := by rw [Measure.measure_neg, h0]
      refine hk.ne' (measure_mono_null (t := (E ∪ -E) ∪
        ({0}ᶜ ∩ {x | x ∈ Set.Ioo (-1 : ℝ) 1 → density r γ x = innerDensity r a γ x})ᶜ) ?_
        (measure_union_null (measure_union_null h0 h0') ?_))
      · intro x hx
        by_cases h4 : x ∈ ({0}ᶜ ∩ {x | x ∈ Set.Ioo (-1 : ℝ) 1 → density r γ x = innerDensity r a γ x})
        · refine Or.inl ?_
          have h5 := hr.rho_pos hx.2
          have h6 : density r γ x = k * (2 * rho r x) := (div_eq_iff (by positivity)).1 hx.1
          have h0x : x ≠ 0 := h4.1
          rw [h4.2 hx.2] at h6
          have h7 : r 0 - innerSum r a γ x = 2 * k * r x := by
            rw [innerDensity, rho] at h6
            exact mul_right_cancel₀ (arcsine_pos hx.2).ne' (by linarith)
          have h8 : a γ < |x| := (innerDensity_bounds hr hp ha hγ' hx.2 h0x).2.2 (by
            rw [h6]
            nlinarith)
          rcases lt_or_gt_of_ne h0x with h9 | h9
          · rw [abs_of_neg h9] at h8
            refine Or.inr ⟨⟨h8, by linarith [hx.2.1]⟩, ?_⟩
            rw [innerSum, abs_neg, ← innerSum, h7, hp.even x (Set.Ioo_subset_Icc_self hx.2)]
          · rw [abs_of_pos h9] at h8
            exact Or.inl ⟨⟨h8, hx.2.2⟩, h7⟩
        · exact Or.inr h4
      · rw [Set.compl_inter]
        exact measure_union_null (by rw [compl_compl]; exact measure_singleton _) h2
    have h4 : Set.EqOn (fun x => r 0 - innerSum r a γ x) (fun x => 2 * k * r x) (Set.Ioo (a γ) 1) := by
      refine eqOn_of_volume_pos (analyticOnNhd_const.sub (analyticOnNhd_innerSum hr hp ha hγ'))
        (analyticOnNhd_const.mul (hra.mono fun x hx => ⟨by linarith [hx.1, hA.1], hx.2⟩)) h3
    obtain ⟨L, hL, c, hc, h5⟩ := inner_excess_le hr hp hρ ha hγ'
    have hAcc := Set.Ioo_subset_Icc_self hA
    -- let `x` decrease to `a(γ)`
    have h6 : Tendsto r (𝓝[>] a γ) (𝓝 (r (a γ))) :=
      (hra _ ⟨by linarith [hA.1], hA.2⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h7 : Tendsto (innerMean r) (𝓝[>] a γ) (𝓝 γ) := by
      have h8 := (continuousOn_innerMean hr.continuousOn).continuousAt (Icc_mem_nhds hA.1 hA.2)
      have h9 := h8.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (a γ)))
      rwa [hGA] at h9
    have h8 : Tendsto (fun x => 2 * √L * √(γ - innerMean r x)) (𝓝[>] a γ) (𝓝 0) := by
      have h9 := ((Real.continuous_sqrt.tendsto _).comp (h7.const_sub γ)).const_mul (2 * √L)
      simpa using h9
    have h9 : r (a γ) ≤ 0 := by
      refine le_of_tendsto_of_tendsto h6 h8 ?_
      filter_upwards [Ioo_mem_nhdsGT hc.1] with x hx
      have h10 := h4 ⟨hx.1, hx.2.trans hc.2⟩
      simp only at h10
      have h11 := h5 x hx
      have h12 := hr.pos x ⟨by linarith [hx.1, hA.1], hx.2.trans hc.2⟩
      rw [h10] at h11
      nlinarith
    linarith [hr.pos (a γ) ⟨by linarith [hA.1], hA.2⟩]

end

/-- **Part (5), the exceptional ratios.** For every design density the set `𝓔` is at most countable.
It is empty if `ρ` is real analytic on `(-1, 1)` and `r` is even, nonincreasing on `[0, 1]` and not
constant. In particular it is empty for the constant density `1/2`. -/
theorem exceptional_ratios :
    (∀ r : ℝ → ℝ, IsDesign r → (exceptional r (density r)).Countable) ∧
      (∀ r : ℝ → ℝ, IsDesign r → IsPeaked r → AnalyticOnNhd ℝ (rho r) (Set.Ioo (-1) 1) →
        exceptional r (density r) = ∅) ∧
      exceptional equiRatio (density equiRatio) = ∅ := by
  refine ⟨fun r hr => countable_exceptional hr, fun r hr hp hρ => exceptional_empty hr hp hρ,
    exceptional_empty isDesign_equi isPeaked_equi ?_⟩
  exact (analyticOnNhd_const (v := (1 / 2 : ℝ))).congr isOpen_Ioo fun x hx => (equiRatio_mul_arcsine hx).symm

end ExponentialWindow
