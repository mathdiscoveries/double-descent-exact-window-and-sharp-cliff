/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.InvInterpProps
public import ExponentialWindowDoubleDescentPolynomialRegression.Extremal
public import ExponentialWindowDoubleDescentPolynomialRegression.JacobiSpec

/-!
# The integrals of the two limits, and the exceptional ratios

The integrands of `varLimit` and `biasLimit` are bounded functions times the weight. The set of
exceptional ratios is at most countable, because the sets `{h_γ = 2 k ρ}` for one `k` and different
`γ` are disjoint up to null sets.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-! ## Bounded functions times the weight -/

theorem IsWeight.intervalIntegrable_mul {w g : ℝ → ℝ} (hw : IsWeight w)
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Ioo (-1 : ℝ) 1))) {C : ℝ}
    (hb : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), |g x| ≤ C) :
    IntervalIntegrable (fun x => g x * w x) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1 hw.integrable).bdd_mul hg
    (hb.mono fun x h => by rwa [Real.norm_eq_abs])

theorem measurable_invInterp : Measurable invInterp := by
  unfold invInterp
  fun_prop

theorem IsDesign.aestronglyMeasurable {r : ℝ → ℝ} (hr : IsDesign r) :
    AEStronglyMeasurable r (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
  (hr.continuousOn.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo

theorem arcsine_aesm : AEStronglyMeasurable arcsine (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1
    intervalIntegrable_arcsine).aestronglyMeasurable

theorem density_aesm {r : ℝ → ℝ} (hr : IsDesign r) {γ : ℝ} (hγ : 0 < γ) :
    AEStronglyMeasurable (density r γ) (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1
    (density_isExtremal hr hγ).integrable).aestronglyMeasurable

theorem one_le_div_ratio {r : ℝ → ℝ} (hr : IsDesign r) {γ : ℝ} (hγ : ratioMax r ≤ γ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : 1 ≤ γ / r x :=
  (one_le_div (hr.pos x hx)).2 ((hr.le_ratioMax (Set.Ioo_subset_Icc_self hx)).trans hγ)

/-- The factor `1 - 1/(1 + 2⌊m⌋)` of the bias limit, used at `m = h/(2ρ)`. -/
def biasFactor (m : ℝ) : ℝ := 1 - 1 / (1 + 2 * (⌊m⌋ : ℝ))

theorem biasFactor_mem {m : ℝ} (hm : 0 ≤ m) : biasFactor m ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : (0 : ℝ) ≤ ⌊m⌋ := by exact_mod_cast Int.floor_nonneg.2 hm
  have h2 : 1 / (1 + 2 * (⌊m⌋ : ℝ)) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have h3 : 0 ≤ 1 / (1 + 2 * (⌊m⌋ : ℝ)) := by positivity
  exact ⟨by rw [biasFactor]; linarith, by rw [biasFactor]; linarith⟩

theorem biasFactor_mono {m m' : ℝ} (hm : 0 ≤ m) (h : m ≤ m') : biasFactor m ≤ biasFactor m' := by
  have h1 : (0 : ℝ) ≤ ⌊m⌋ := by exact_mod_cast Int.floor_nonneg.2 hm
  have h2 : (⌊m⌋ : ℝ) ≤ ⌊m'⌋ := by exact_mod_cast Int.floor_mono h
  rw [biasFactor, biasFactor]
  gcongr

theorem measurable_biasFactor : Measurable biasFactor := by
  unfold biasFactor
  fun_prop

theorem half_ratio_nonneg {r : ℝ → ℝ} (hr : IsDesign r) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), 0 ≤ density r γ x / (2 * rho r x) := by
  have h1 : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), 0 ≤ density r γ x := by
    refine (ae_ang_le (h := fun _ => 0)).2 ?_
    filter_upwards [dens_nonneg_le hr hγ] with θ a
    rw [ang, mul_zero]
    exact a.1
  filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with x a b
  exact div_nonneg a (by linarith [hr.rho_pos b])

theorem ratio_aesm {r : ℝ → ℝ} (hr : IsDesign r) {γ : ℝ} (hγ : 0 < γ) :
    AEStronglyMeasurable (fun x => density r γ x / (2 * rho r x))
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
  ((density_aesm hr hγ).aemeasurable.div
    ((hr.aestronglyMeasurable.aemeasurable.mul arcsine_aesm.aemeasurable).const_mul 2)).aestronglyMeasurable

theorem exists_abs_eval_le (f : ℝ[X]) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f.eval x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun x => f.eval x)
    (s := Set.Icc (-1 : ℝ) 1) f.continuous.continuousOn
  exact ⟨C, (norm_nonneg _).trans (hC 0 ⟨by norm_num, zero_le_one⟩), hC⟩

theorem bias_integrable {r w : ℝ → ℝ} (hr : IsDesign r) (hw : IsWeight w) (f : ℝ[X]) {γ : ℝ}
    (hγ : 0 < γ) : IntervalIntegrable
      (fun x => f.eval x ^ 2 * biasFactor (density r γ x / (2 * rho r x)) * w x) volume (-1) 1 := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_eval_le f
  refine hw.intervalIntegrable_mul (C := C ^ 2) ?_ ?_
  · exact ((f.continuous.pow 2).measurable.aemeasurable.mul
      (measurable_biasFactor.comp_aemeasurable (ratio_aesm hr hγ).aemeasurable)).aestronglyMeasurable
  · filter_upwards [half_ratio_nonneg hr hγ, ae_restrict_mem measurableSet_Ioo] with x a b
    have h1 := biasFactor_mem a
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hC x (Set.Ioo_subset_Icc_self b)) 2
    rw [abs_mul, abs_of_nonneg h1.1, abs_pow]
    calc |f.eval x| ^ 2 * _ ≤ C ^ 2 * 1 := mul_le_mul h2 h1.2 h1.1 (by positivity)
      _ = C ^ 2 := mul_one _

/-- **The integrals of the two limits converge.** For a design density and a Jacobi weight with
exponents at least `-1/2`, the integrands of `varLimit` for `γ ≥ γ₊` and of `biasLimit` for
`h = h_γ` with `γ ≥ 1` are integrable on `(-1, 1)`. -/
theorem integrals_converge (r : ℝ → ℝ) (hr : IsDesign r) (α β : ℝ) (hα : -1 / 2 ≤ α)
    (hβ : -1 / 2 ≤ β) :
    (∀ γ : ℝ, ratioMax r ≤ γ →
        IntervalIntegrable (fun x => invInterp (γ / r x) * jacobi α β x) volume (-1) 1) ∧
      ∀ (f : ℝ[X]) (γ : ℝ), 1 ≤ γ →
        IntervalIntegrable
          (fun x => f.eval x ^ 2 *
            (1 - 1 / (1 + 2 * (⌊density r γ x / (2 * rho r x)⌋ : ℝ))) * jacobi α β x)
          volume (-1) 1 := by
  have hw := isWeight_jacobi hα hβ
  refine ⟨fun γ hγ => ?_, fun f γ hγ => bias_integrable hr hw f (by linarith)⟩
  refine hw.intervalIntegrable_mul (C := 1) ?_ ?_
  · exact (measurable_invInterp.comp_aemeasurable
      (aemeasurable_const.div hr.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h1 := one_le_div_ratio hr hγ hx
    rw [abs_of_nonneg (invInterp_nonneg h1)]
    exact invInterp_le_one h1

/-! ## The exceptional ratios are countable -/

/-- Lemma 1(a) of the written proof: where `h_γ > ρ`, a larger ratio gives a larger density. -/
theorem density_add_le {r : ℝ → ℝ} (hr : IsDesign r) {γ γ' : ℝ} (h1 : 1 ≤ γ) (h : γ < γ') :
    ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), rho r x < density r γ x →
      density r γ x + (γ' - γ) * arcsine x ≤ density r γ' x := by
  have h0 : 0 < γ := by linarith
  have h0' : 0 < γ' := by linarith
  have H := Upper.add_le (isCirc_dens hr h0) (isCirc_dens hr h0') (dens_upper hr h1)
    (dens_upper hr (h1.trans h.le)) (by rwa [cavg_dens hr h0, cavg_dens hr h0'])
  rw [cavg_dens hr h0, cavg_dens hr h0'] at H
  refine ae_cos_iff.2 ?_
  filter_upwards [H, ang_rho r, ae_sin_ne_zero] with θ a b c d
  rw [← ang_lt_iff c, b] at d
  have h2 := a d
  have h3 := ang_mul_arcsine (fun _ => γ' - γ) c
  have h4 : 0 < Real.pi * |Real.sin θ| := mul_pos Real.pi_pos (abs_pos.2 c)
  refine le_of_mul_le_mul_left ?_ h4
  simp only [ang, dens] at h2 h3
  rw [mul_add, h3]
  exact h2

theorem density_ge {r : ℝ → ℝ} (hr : IsDesign r) {γ : ℝ} (h1 : 1 ≤ γ) :
    ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), rho r x ≤ density r γ x := by
  rcases h1.eq_or_lt with rfl | h1
  · exact ((density_isExtremal hr one_pos).at_one rfl).mono fun x h => h.ge
  · exact ((density_isExtremal hr (by linarith)).above h1).1

/-- The set where `h_γ = 2 k ρ`. -/
def exceptionalSet (r : ℝ → ℝ) (k : ℤ) (γ : ℝ) : Set ℝ :=
  {x | density r γ x / (2 * rho r x) = k}

theorem exceptional_eq (r : ℝ → ℝ) : exceptional r (density r) =
    {γ | 1 < γ ∧ ∃ k : ℤ, 0 < volume.restrict (Set.Ioo (-1 : ℝ) 1) (exceptionalSet r k γ)} := by
  ext γ
  simp only [exceptional, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => ?_
  have h1 : {x : ℝ | x ∈ Set.Ioo (-1 : ℝ) 1 ∧ ∃ k : ℤ, density r γ x / (2 * rho r x) = k} =
      ⋃ k : ℤ, exceptionalSet r k γ ∩ Set.Ioo (-1 : ℝ) 1 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exceptionalSet]
    constructor
    · rintro ⟨h2, k, h3⟩
      exact ⟨k, h3, h2⟩
    · rintro ⟨k, h3, h2⟩
      exact ⟨h2, k, h3⟩
  rw [h1]
  simp only [Measure.restrict_apply' measurableSet_Ioo]
  constructor
  · intro h2
    by_contra h3
    push Not at h3
    exact h2.ne' (measure_iUnion_null fun k => nonpos_iff_eq_zero.1 (h3 k))
  · rintro ⟨k, h2⟩
    exact h2.trans_le (measure_mono (Set.subset_iUnion_of_subset k subset_rfl))

theorem countable_exceptional {r : ℝ → ℝ} (hr : IsDesign r) :
    (exceptional r (density r)).Countable := by
  set μ := volume.restrict (Set.Ioo (-1 : ℝ) 1) with hμ
  have h1 : ∀ k : ℤ, {γ : Set.Ioi (1 : ℝ) | 0 < μ (exceptionalSet r k γ)}.Countable := by
    intro k
    refine Measure.countable_meas_pos_of_disjoint_iUnion₀ (fun γ => ?_) ?_
    · exact nullMeasurableSet_eq_fun
        (ratio_aesm hr (one_pos.trans (Set.mem_Ioi.1 γ.2))).aemeasurable aemeasurable_const
    · have key : ∀ γ γ' : Set.Ioi (1 : ℝ), γ < γ' →
          AEDisjoint μ (exceptionalSet r k γ) (exceptionalSet r k γ') := fun γ γ' h => by
        have hγ : 1 ≤ (γ : ℝ) := (Set.mem_Ioi.1 γ.2).le
        refine measure_eq_zero_iff_ae_notMem.2 ?_
        filter_upwards [density_add_le hr hγ h, density_ge hr hγ, ae_restrict_mem measurableSet_Ioo]
          with x a b c hx
        have h2 := hr.rho_pos c
        have h3 := arcsine_pos c
        have h4 : density r γ x = k * (2 * rho r x) := (div_eq_iff (by positivity)).1 hx.1
        have h5 : density r γ' x = k * (2 * rho r x) := (div_eq_iff (by positivity)).1 hx.2
        rcases b.eq_or_lt with h6 | h6
        · have h7 : (1 : ℝ) = k * 2 := by
            refine mul_right_cancel₀ h2.ne' ?_
            linarith
          have h8 : (1 : ℤ) = k * 2 := by exact_mod_cast h7
          omega
        · have h7 := a h6
          have h8 : 0 < ((γ' : ℝ) - γ) * arcsine x := mul_pos (sub_pos.2 h) h3
          linarith
      intro γ γ' h
      rcases lt_or_gt_of_ne h with h2 | h2
      · exact key γ γ' h2
      · exact (key γ' γ h2).symm
  rw [exceptional_eq]
  have h2 : {γ : ℝ | 1 < γ ∧ ∃ k : ℤ, 0 < μ (exceptionalSet r k γ)} ⊆
      ⋃ k : ℤ, Subtype.val '' {γ : Set.Ioi (1 : ℝ) | 0 < μ (exceptionalSet r k γ)} := by
    rintro γ ⟨h3, k, h4⟩
    exact Set.mem_iUnion.2 ⟨k, ⟨γ, h3⟩, h4, rfl⟩
  exact (Set.countable_iUnion fun k => (h1 k).image _).mono h2

end ExponentialWindow
