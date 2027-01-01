/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.PeakMeasure
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The explicit rate for densities with one peak

For `1 < γ < γ₊` the function `h = η (r(0) - ∫_γ^{γ₊} ω_{a(s)}/η ds)` is the extremal density, where
`ω_a` is the equilibrium density of `{a ≤ |x| ≤ 1}`. This is formula (2.2) of the written proof. Its
potential is a constant minus `∫_γ^{γ₊} g_{a(s)}(x) ds`, which gives the rate. The case `γ < 1`
follows by duality and a quarter turn of the circle, in place of formula (2.3) of the written proof.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

variable {r a : ℝ → ℝ}

/-! ## Potentials of even densities -/

theorem potential_even {h : ℝ → ℝ} {C : ℝ} (hm : IsCirc (ang h) C) (he : ∀ t, h (-t) = h t) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    IntegrableOn (fun t => Real.log |x ^ 2 - t ^ 2| * h t) (Set.Ioo 0 1) ∧
      potential h x = ∫ t in Set.Ioo (0 : ℝ) 1, Real.log |x ^ 2 - t ^ 2| * h t := by
  have hi := potential_integrable hm (Real.arccos x)
  rw [Real.cos_arccos hx.1 hx.2] at hi
  have h1 : IntervalIntegrable (fun t => Real.log |x - t| * h t) volume 0 1 :=
    hi.mono_set (by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc_left (by norm_num))
  have h2 : IntervalIntegrable (fun t => Real.log |x - t| * h t) volume (-1) 0 :=
    hi.mono_set (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc_right (by norm_num))
  have h3 : IntervalIntegrable (fun t => Real.log |x + t| * h t) volume 0 1 := by
    have h4 := (h2.comp_sub_left 0).symm
    simp only [zero_sub, sub_neg_eq_add, sub_zero, he, zero_add] at h4
    exact h4
  have h5 : ∀ᵐ t : ℝ, Real.log |x - t| * h t + Real.log |x + t| * h t =
      Real.log |x ^ 2 - t ^ 2| * h t := by
    filter_upwards [Measure.ae_ne volume x, Measure.ae_ne volume (-x)] with t a1 a2
    have b1 : |x - t| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 (Ne.symm a1))
    have b2 : |x + t| ≠ 0 := abs_ne_zero.2 fun h => a2 (by linarith)
    rw [show x ^ 2 - t ^ 2 = (x - t) * (x + t) by ring, abs_mul, Real.log_mul b1 b2]
    ring
  have h6 : IntervalIntegrable (fun t => Real.log |x ^ 2 - t ^ 2| * h t) volume 0 1 :=
    (h1.add h3).congr_ae (ae_restrict_of_ae h5)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 h6, ?_⟩
  rw [potential, ← intervalIntegral.integral_add_adjacent_intervals h2 h1,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_congr_ae (h5.mono fun t h _ => h), intervalIntegral.integral_add h1 h3,
    add_comm]
  congr 1
  have h7 := intervalIntegral.integral_comp_neg (a := 0) (b := 1) fun t => Real.log |x - t| * h t
  simp only [sub_neg_eq_add, he, neg_zero] at h7
  exact h7.symm

theorem arcsine_neg (t : ℝ) : arcsine (-t) = arcsine t := by
  rw [arcsine, arcsine, neg_sq]

theorem isCirc_ang_arcsine : IsCirc (ang arcsine) 1 :=
  isCirc_ang intervalIntegrable_arcsine ((ae_restrict_iff' measurableSet_Ioo).2
    (Eventually.of_forall fun x hx => by rw [abs_of_pos (arcsine_pos hx), one_mul]))

/-! ## The extremal density -/

/-- `k(x) = ∫_γ^{γ₊} ω_{a(s)}(x)/η(x) ds`. -/
def innerSum (r a : ℝ → ℝ) (γ x : ℝ) : ℝ := ∫ s in Set.Ioo γ (r 0), gapRatio |x| (a s)

/-- The density `(r(0) - k) η`. -/
def innerDensity (r a : ℝ → ℝ) (γ x : ℝ) : ℝ := (r 0 - innerSum r a γ x) * arcsine x

theorem innerDensity_neg (r a : ℝ → ℝ) (γ x : ℝ) : innerDensity r a γ (-x) = innerDensity r a γ x := by
  rw [innerDensity, innerDensity, innerSum, innerSum, abs_neg, arcsine_neg]

section

variable (hr : IsDesign r) (hp : IsPeaked r) (ha : IsInnerInv r a) {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 (r 0))
include hr hp ha hγ

theorem Ioo_sub_Ioo : Set.Ioo γ (r 0) ⊆ Set.Ioo 1 (r 0) := by
  have := hr
  have := hp
  have := ha
  exact Set.Ioo_subset_Ioo_left hγ.1.le

theorem innerSum_facts {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (h0 : x ≠ 0) :
    IntegrableOn (fun s => gapRatio |x| (a s)) (Set.Ioo γ (r 0)) ∧ 0 ≤ innerSum r a γ x ∧
      innerSum r a γ x ≤ r 0 - r x ∧ (|x| ≤ a γ → innerSum r a γ x = r 0 - r x) := by
  have hx' : |x| ∈ Set.Ioo (0 : ℝ) 1 := ⟨abs_pos.2 h0, abs_lt.2 hx⟩
  obtain ⟨h1, h2⟩ := integral_gapRatio_inv hr hp ha hx'
  rw [hp.abs (Set.Ioo_subset_Icc_self hx)] at h2
  have h3 := h1.mono_set (Ioo_sub_Ioo hr hp ha hγ)
  have h4 : ∀ s, 0 ≤ gapRatio |x| (a s) := fun s => gapRatio_nonneg hx'.1.le _
  refine ⟨h3, setIntegral_nonneg measurableSet_Ioo fun s _ => h4 s, ?_, fun h5 => ?_⟩
  · rw [← h2]
    exact setIntegral_mono_set h1 (Eventually.of_forall h4) (Ioo_sub_Ioo hr hp ha hγ).eventuallyLE
  · rw [← h2, innerSum]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
      (f := fun s => gapRatio |x| (a s)) (s := Set.Ioo γ (r 0)) measurableSet_Ioo
      (Ioo_sub_Ioo hr hp ha hγ) fun s hs => ?_).symm
    have h6 : s ≤ γ := by
      by_contra h
      exact hs.2 ⟨not_le.1 h, hs.1.2⟩
    have h7 := (ha.antitoneOn hr hp).antitoneOn hs.1 hγ h6
    rw [gapRatio, ite_eq_right (by linarith)]

theorem aesm_gap (μ : Measure ℝ) [SFinite μ] :
    AEStronglyMeasurable (fun z : ℝ × ℝ => gapRatio |z.1| (a z.2))
      (μ.prod (volume.restrict (Set.Ioo γ (r 0)))) := by
  have h1 : AEMeasurable a (volume.restrict (Set.Ioo γ (r 0))) :=
    (ha.aemeasurable hr hp).mono_measure (Measure.restrict_mono (Ioo_sub_Ioo hr hp ha hγ) le_rfl)
  have h2 : Measurable fun z : ℝ × ℝ => gapRatio z.1 z.2 := by
    unfold gapRatio
    exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst) (by fun_prop)
      measurable_const
  have h3 : AEMeasurable (fun z : ℝ × ℝ => (|z.1|, a z.2))
      (μ.prod (volume.restrict (Set.Ioo γ (r 0)))) :=
    (continuous_abs.measurable.comp measurable_fst).aemeasurable.prodMk (h1.comp_snd)
  exact (h2.comp_aemeasurable h3).aestronglyMeasurable

theorem innerDensity_bounds {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (h0 : x ≠ 0) :
    rho r x ≤ innerDensity r a γ x ∧ |innerDensity r a γ x| ≤ r 0 * arcsine x ∧
      (rho r x < innerDensity r a γ x → a γ < |x|) := by
  obtain ⟨-, h1, h2, h3⟩ := innerSum_facts hr hp ha hγ hx h0
  have h4 := arcsine_pos hx
  have h5 := hr.nonneg (Set.Ioo_subset_Icc_self hx)
  have h6 : rho r x ≤ innerDensity r a γ x := by
    rw [rho, innerDensity]
    exact mul_le_mul_of_nonneg_right (by linarith) h4.le
  refine ⟨h6, ?_, fun h => ?_⟩
  · rw [abs_of_nonneg ((mul_nonneg h5 h4.le).trans h6), innerDensity]
    exact mul_le_mul_of_nonneg_right (by linarith) h4.le
  · by_contra h7
    rw [rho, innerDensity, h3 (not_lt.1 h7), sub_sub_cancel] at h
    exact lt_irrefl _ h

theorem ae_Ioo_ne_zero {P : ℝ → Prop} (h : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, x ≠ 0 → P x) :
    ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), P x := by
  have := hr
  have := hp
  have := ha
  have := hγ
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x h1 h2 using h x h2 h1

theorem innerDensity_integrable : IntervalIntegrable (innerDensity r a γ) volume (-1) 1 := by
  have h1 : AEStronglyMeasurable (innerSum r a γ) (volume.restrict (Set.uIoc (-1 : ℝ) 1)) :=
    (aesm_gap hr hp ha hγ _).integral_prod_right'
  have h2 : AEStronglyMeasurable (innerDensity r a γ) (volume.restrict (Set.uIoc (-1 : ℝ) 1)) := by
    refine (aestronglyMeasurable_const.sub h1).mul ?_
    exact (intervalIntegrable_iff.1 intervalIntegrable_arcsine).aestronglyMeasurable
  refine (intervalIntegrable_arcsine.const_mul (r 0)).mono_fun' h2 ?_
  have h3 := ae_Ioo_ne_zero hr hp ha hγ (P := fun x => ‖innerDensity r a γ x‖ ≤ r 0 * arcsine x)
    fun x hx h0 => (innerDensity_bounds hr hp ha hγ hx h0).2.1
  rwa [Set.uIoc_of_le (by norm_num), ← restrict_Ioo_eq_restrict_Ioc]

theorem isCirc_innerDensity : IsCirc (ang (innerDensity r a γ)) (r 0) :=
  isCirc_ang (innerDensity_integrable hr hp ha hγ) (ae_Ioo_ne_zero hr hp ha hγ fun _ hx h0 =>
    (innerDensity_bounds hr hp ha hγ hx h0).2.1)

/-- Integrals against `innerDensity` over `(0, 1)`, by Fubini's theorem. -/
theorem integral_innerDensity {L : ℝ → ℝ}
    (hi : IntegrableOn (fun t => L t * arcsine t) (Set.Ioo 0 1)) :
    IntegrableOn (fun s => ∫ t in Set.Ioo (0 : ℝ) 1, L t * (gapRatio t (a s) * arcsine t))
        (Set.Ioo γ (r 0)) ∧
      ∫ t in Set.Ioo (0 : ℝ) 1, L t * innerDensity r a γ t =
        r 0 * (∫ t in Set.Ioo (0 : ℝ) 1, L t * arcsine t) -
          ∫ s in Set.Ioo γ (r 0), ∫ t in Set.Ioo (0 : ℝ) 1, L t * (gapRatio t (a s) * arcsine t) := by
  set μ := volume.restrict (Set.Ioo (0 : ℝ) 1) with hμ
  set ν := volume.restrict (Set.Ioo γ (r 0)) with hν
  set F : ℝ × ℝ → ℝ := fun z => L z.1 * arcsine z.1 * gapRatio |z.1| (a z.2) with hF
  have hsub : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∈ Set.Ioo (-1 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hFm : AEStronglyMeasurable F (μ.prod ν) :=
    (hi.aestronglyMeasurable.comp_fst).mul (aesm_gap hr hp ha hγ μ)
  have hin : ∀ t, ∫ s, F (t, s) ∂ν = L t * arcsine t * innerSum r a γ t := fun t => by
    simp only [hF]
    rw [integral_const_mul, innerSum]
  have hbd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖L t * arcsine t * innerSum r a γ t‖ ≤
      ‖r 0 * (L t * arcsine t)‖ := fun t ht => by
    obtain ⟨-, h1, h2, -⟩ := innerSum_facts hr hp ha hγ (hsub t ht) ht.1.ne'
    have h3 := hr.nonneg (Set.Ioo_subset_Icc_self (hsub t ht))
    rw [norm_mul, norm_mul (r 0), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg (by linarith)]
    linarith
  have hFi : Integrable F (μ.prod ν) := by
    rw [integrable_prod_iff hFm]
    constructor
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht => ?_)
      change Integrable (fun s => L t * arcsine t * gapRatio |t| (a s)) ν
      exact (innerSum_facts hr hp ha hγ (hsub t ht) ht.1.ne').1.const_mul _
    · refine (hi.const_mul (r 0)).norm.mono' hFm.norm.integral_prod_right' ?_
      refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht => ?_)
      have h1 : ∫ s, ‖F (t, s)‖ ∂ν = ‖L t * arcsine t * innerSum r a γ t‖ := by
        obtain ⟨-, h1, -⟩ := innerSum_facts hr hp ha hγ (hsub t ht) ht.1.ne'
        rw [norm_mul _ (innerSum r a γ t), Real.norm_of_nonneg h1, innerSum, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        simp only [hF]
        rw [norm_mul _ (gapRatio _ _), Real.norm_of_nonneg (gapRatio_nonneg (abs_nonneg t) _)]
      rw [Real.norm_of_nonneg (integral_nonneg fun s => norm_nonneg _), h1]
      exact hbd t ht
  have hcong : ∀ s, ∫ t, F (t, s) ∂μ = ∫ t in Set.Ioo (0 : ℝ) 1, L t * (gapRatio t (a s) * arcsine t) :=
    fun s => setIntegral_congr_fun measurableSet_Ioo fun t ht => by
      simp only [hF, abs_of_pos ht.1]
      ring
  have h1 : Integrable (fun s => ∫ t, F (t, s) ∂μ) ν := hFi.integral_prod_right
  simp only [hcong] at h1
  refine ⟨h1, ?_⟩
  have h2 := integral_integral_swap (f := fun t s => F (t, s)) hFi
  simp only [hin, hcong] at h2
  have h3 : Integrable (fun t => L t * arcsine t * innerSum r a γ t) μ := by
    have := hFi.integral_prod_left
    simpa only [hin] using this
  rw [← h2, ← integral_const_mul, ← integral_sub (hi.const_mul (r 0)) h3]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [innerDensity]
  ring

theorem mem_of_Ioo {s : ℝ} (hs : s ∈ Set.Ioo γ (r 0)) : a s ∈ Set.Ioo (0 : ℝ) 1 ∧ a s < a γ :=
  ⟨(ha s (Ioo_sub_Ioo hr hp ha hγ hs)).1,
    ha.antitoneOn hr hp hγ (Ioo_sub_Ioo hr hp ha hγ hs) hs.1⟩

theorem integrableOn_comp {f : ℝ → ℝ} {C : ℝ} (hf : Measurable f)
    (hb : ∀ b ∈ Set.Ioo 0 (a γ), |f b| ≤ C) : IntegrableOn (fun s => f (a s)) (Set.Ioo γ (r 0)) := by
  have h1 : AEMeasurable a (volume.restrict (Set.Ioo γ (r 0))) :=
    (ha.aemeasurable hr hp).mono_measure (Measure.restrict_mono (Ioo_sub_Ioo hr hp ha hγ) le_rfl)
  refine Integrable.mono' (integrable_const C) (hf.comp_aemeasurable h1).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs => ?_)
  obtain ⟨h2, h3⟩ := mem_of_Ioo hr hp ha hγ hs
  exact hb _ ⟨h2.1, h3⟩

theorem mass_innerDensity : ∫ x in (-1 : ℝ)..1, innerDensity r a γ x = γ := by
  have hi := innerDensity_integrable hr hp ha hγ
  have h1 : IntervalIntegrable (innerDensity r a γ) volume 0 1 := hi.mono_set (by
    rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc_left (by norm_num))
  have h2 : IntervalIntegrable (innerDensity r a γ) volume (-1) 0 := hi.mono_set (by
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc_right (by norm_num))
  have h3 := intervalIntegral.integral_comp_neg (a := 0) (b := 1) (innerDensity r a γ)
  simp only [innerDensity_neg, neg_zero] at h3
  have he : IntegrableOn (fun t => (1 : ℝ) * arcsine t) (Set.Ioo 0 1) := by
    simp only [one_mul]
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1
      intervalIntegrable_arcsine).mono_set (Set.Ioo_subset_Ioo_left (by norm_num))
  obtain ⟨-, h4⟩ := integral_innerDensity hr hp ha hγ (L := fun _ => 1) he
  have h5 : ∫ t in Set.Ioo (0 : ℝ) 1, arcsine t = 1 / 2 := by
    have := integral_gapRatio_one le_rfl zero_lt_one
    rw [← this]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have h0 : 0 < t := ht.1
    rw [gapRatio, ite_eq_left h0, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq h0.le, div_self h0.ne',
      one_mul]
  have h6 : ∫ s in Set.Ioo γ (r 0), ∫ t in Set.Ioo (0 : ℝ) 1, gapRatio t (a s) * arcsine t =
      ∫ s in Set.Ioo γ (r 0), (1 / 2 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs => by
      obtain ⟨h7, -⟩ := mem_of_Ioo hr hp ha hγ hs
      exact integral_gapRatio_one h7.1.le h7.2
  simp only [one_mul] at h4
  rw [h5, h6, setIntegral_const, Real.volume_real_Ioo_of_le hγ.2.le, smul_eq_mul] at h4
  rw [← intervalIntegral.integral_add_adjacent_intervals h2 h1, ← h3,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, h4]
  ring

theorem measurable_gapGreen (x : ℝ) : Measurable fun b => gapGreen b x := by
  have := hr
  have := hp
  have := ha
  have := hγ
  have h1 : Measurable Real.arcosh := by
    unfold Real.arcosh
    fun_prop
  unfold gapGreen
  exact (h1.comp (by fun_prop)).div_const 2

theorem integrableOn_gapGreen (x : ℝ) :
    IntegrableOn (fun s => gapGreen (a s) x) (Set.Ioo γ (r 0)) := by
  refine integrableOn_comp hr hp ha hγ (C := Real.artanh (a γ)) (measurable_gapGreen hr hp ha hγ x)
    fun b hb => ?_
  have h1 := (ha γ hγ).1
  rw [abs_of_nonneg (gapGreen_nonneg _ _)]
  exact (gapGreen_le hb.1.le (hb.2.trans h1.2) x).trans
    (Real.artanh_le_artanh (by linarith [hb.1]) h1.2 hb.2.le)

/-- The potential is a constant minus `∫_γ^{γ₊} g_{a(s)}(x) ds`. -/
theorem exists_potential_innerDensity : ∃ K : ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
    potential (innerDensity r a γ) x = K - ∫ s in Set.Ioo γ (r 0), gapGreen (a s) x := by
  refine ⟨-(r 0 * Real.log 2) - ∫ s in Set.Ioo γ (r 0), (Real.log (1 - a s ^ 2) / 2 - Real.log 2),
    fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := potential_even isCirc_ang_arcsine arcsine_neg hx
  obtain ⟨-, h3⟩ := potential_even (isCirc_innerDensity hr hp ha hγ) (innerDensity_neg r a γ) hx
  obtain ⟨h4, h5⟩ := integral_innerDensity hr hp ha hγ
    (L := fun t => Real.log |x ^ 2 - t ^ 2|) h1
  have h6 : ∀ s ∈ Set.Ioo γ (r 0), ∫ t in Set.Ioo (0 : ℝ) 1,
      Real.log |x ^ 2 - t ^ 2| * (gapRatio t (a s) * arcsine t) =
      Real.log (1 - a s ^ 2) / 2 - Real.log 2 + gapGreen (a s) x := fun s hs => by
    obtain ⟨h7, -⟩ := mem_of_Ioo hr hp ha hγ hs
    exact integral_log_gapRatio h7.1.le h7.2 hx
  have h7 := integrableOn_gapGreen hr hp ha hγ x
  have h8 := h4.congr_fun h6 measurableSet_Ioo
  have h9 : IntegrableOn (fun s => Real.log (1 - a s ^ 2) / 2 - Real.log 2) (Set.Ioo γ (r 0)) := by
    refine (h8.sub h7).congr (Eventually.of_forall fun s => ?_)
    simp only [Pi.sub_apply, add_sub_cancel_right]
  rw [h3, h5, ← h2, potential_arcsine hx, setIntegral_congr_fun measurableSet_Ioo h6,
    integral_add h9 h7]
  ring

theorem isExtremal_innerDensity : IsExtremal r γ (innerDensity r a γ) := by
  refine ⟨innerDensity_integrable hr hp ha hγ, ⟨r 0, ae_Ioo_ne_zero hr hp ha hγ fun _ hx h0 =>
    (innerDensity_bounds hr hp ha hγ hx h0).2.1⟩, mass_innerDensity hr hp ha hγ, fun _ => ⟨?_, ?_⟩,
    fun h => absurd h hγ.1.not_gt, fun h => absurd h hγ.1.ne'⟩
  · exact ae_Ioo_ne_zero hr hp ha hγ fun _ hx h0 => (innerDensity_bounds hr hp ha hγ hx h0).1
  · refine ae_Ioo_ne_zero hr hp ha hγ fun x hx h0 h y hy => ?_
    obtain ⟨K, hK⟩ := exists_potential_innerDensity hr hp ha hγ
    have h1 := (innerDensity_bounds hr hp ha hγ hx h0).2.2 h
    rw [hK y hy, hK x (Set.Ioo_subset_Icc_self hx)]
    have h2 : ∫ s in Set.Ioo γ (r 0), gapGreen (a s) x = 0 := by
      rw [setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioo fun s hs => ?_, integral_zero]
      obtain ⟨h7, h8⟩ := mem_of_Ioo hr hp ha hγ hs
      exact gapGreen_eq_zero h7.1.le h7.2 (h8.trans h1).le
    have h3 : 0 ≤ ∫ s in Set.Ioo γ (r 0), gapGreen (a s) y :=
      setIntegral_nonneg measurableSet_Ioo fun s _ => gapGreen_nonneg _ _
    rw [h2]
    linarith

theorem integrableOn_artanh : IntegrableOn (fun s => Real.artanh (a s)) (Set.Ioo γ (r 0)) := by
  refine (integrableOn_gapGreen hr hp ha hγ 0).congr_fun (fun s hs => ?_) measurableSet_Ioo
  obtain ⟨h7, -⟩ := mem_of_Ioo hr hp ha hγ hs
  exact gapGreen_zero h7.1.le h7.2

/-- **The first formula of part (3).** -/
theorem rate_inner : IntervalIntegrable (fun s => Real.artanh (a s)) volume γ (r 0) ∧
    rate r γ = 2 * ∫ s in γ..r 0, Real.artanh (a s) := by
  have hi := integrableOn_artanh hr hp ha hγ
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hγ.2.le).2 hi, ?_⟩
  have h0 : 0 < γ := by linarith [hγ.1]
  obtain ⟨K, hK⟩ := exists_potential_innerDensity hr hp ha hγ
  have h1 := potential_congr_ae ((density_isExtremal hr h0).ae_eq hr
    (isExtremal_innerDensity hr hp ha hγ))
  have h2 : ∀ x : ℝ, 0 ≤ ∫ s in Set.Ioo γ (r 0), gapGreen (a s) x := fun x =>
    setIntegral_nonneg measurableSet_Ioo fun s _ => gapGreen_nonneg _ _
  have h3 : ∫ s in Set.Ioo γ (r 0), gapGreen (a s) 1 = 0 := by
    rw [setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioo fun s hs => ?_, integral_zero]
    obtain ⟨h7, h8⟩ := mem_of_Ioo hr hp ha hγ hs
    exact gapGreen_eq_zero h7.1.le h7.2 (by rw [abs_one]; exact h7.2.le)
  have h4 : ∫ s in Set.Ioo γ (r 0), gapGreen (a s) 0 = ∫ s in Set.Ioo γ (r 0), Real.artanh (a s) :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs => by
      obtain ⟨h7, -⟩ := mem_of_Ioo hr hp ha hγ hs
      exact gapGreen_zero h7.1.le h7.2
  have h5 : IsGreatest (potential (innerDensity r a γ) '' Set.Icc (-1) 1) K := by
    refine ⟨⟨1, ⟨by norm_num, le_rfl⟩, by rw [hK 1 ⟨by norm_num, le_rfl⟩, h3, sub_zero]⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [hK x hx]
    linarith [h2 x]
  have h6 : IsLeast (potential (innerDensity r a γ) '' Set.Icc (-1) 1)
      (K - ∫ s in Set.Ioo γ (r 0), Real.artanh (a s)) := by
    refine ⟨⟨0, ⟨by norm_num, zero_le_one⟩, by rw [hK 0 ⟨by norm_num, zero_le_one⟩, h4]⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [hK x hx]
    refine sub_le_sub_left (setIntegral_mono_on (integrableOn_gapGreen hr hp ha hγ x) hi
      measurableSet_Ioo fun s hs => ?_) K
    obtain ⟨h7, -⟩ := mem_of_Ioo hr hp ha hγ hs
    exact gapGreen_le h7.1.le h7.2 x
  rw [rate, h1, h5.csSup_eq, h6.csInf_eq, intervalIntegral.integral_of_le hγ.2.le,
    integral_Ioc_eq_integral_Ioo]
  ring

end

end ExponentialWindow
