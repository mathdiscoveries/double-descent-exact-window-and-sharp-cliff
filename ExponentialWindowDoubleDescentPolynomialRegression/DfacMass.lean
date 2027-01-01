/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Labels
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The integral of the factor over the frequency

The identity (5.10) of the written proof, in the form of an upper bound: `∫ d_ξ(m) dξ ≤ m - 1` for `m ≥ 1`. For
`m ≥ 1` the sum of `d_ξ(m)` over the integer translates of `ξ` is `J_ξ - 1` for almost every `ξ`.
It gives the upper bound `γ - 1` for the integral of `Φ(ξ)` over all frequencies, for a design density, `γ ≥ 1` and a
square-integrable `ψ` with `ψ² ≤ A` almost everywhere (`lintegral_phiLim`).
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

theorem labLo_add (ξ m : ℝ) (k : ℤ) : labLo (ξ + k) m = labLo ξ m - k := by
  rw [labLo, labLo, show -(m / 2) - (ξ + k) = -(m / 2) - ξ - k by ring, Int.floor_sub_intCast]
  ring

theorem labHi_add (ξ m : ℝ) (k : ℤ) : labHi (ξ + k) m = labHi ξ m - k := by
  rw [labHi, labHi, show m / 2 - (ξ + k) = m / 2 - ξ - k by ring, Int.ceil_sub_intCast]

theorem labN_add (ξ m : ℝ) (k : ℤ) : labN (ξ + k) m = labN ξ m := by
  rw [labN, labN, labLo_add, labHi_add]
  congr 1
  ring

theorem ae_adm (m : ℝ) : ∀ᵐ s : ℝ, AdmF s m := by
  have h1 : ∀ k : ℤ, ∀ᵐ s : ℝ, m / 2 + s ≠ k := fun k => by
    have : ∀ᵐ s : ℝ, s ≠ k - m / 2 := by simp [ae_iff, measure_singleton]
    filter_upwards [this] with s hs h
    exact hs (by linarith)
  have h2 : ∀ k : ℤ, ∀ᵐ s : ℝ, m / 2 - s ≠ k := fun k => by
    have : ∀ᵐ s : ℝ, s ≠ m / 2 - k := by simp [ae_iff, measure_singleton]
    filter_upwards [this] with s hs h
    exact hs (by linarith)
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2] with s a b
  exact ⟨a, b⟩

/-- The integral of `d_ξ(m)` over all frequencies is at most `m - 1`. -/
theorem lintegral_dfac {m : ℝ} (hm : 1 ≤ m) : ∫⁻ ξ, ENNReal.ofReal (dfac ξ m) ≤ ENNReal.ofReal (m - 1) := by
  set g : ℝ → ENNReal := fun ξ => if |ξ| < m / 2 then ENNReal.ofReal (1 / (labN ξ m : ℝ)) else 0 with hg
  have hN : Measurable fun ξ : ℝ => labN ξ m := measurable_labN.comp (measurable_id.prodMk measurable_const)
  have hS : MeasurableSet {ξ : ℝ | |ξ| < m / 2} := (isOpen_lt continuous_abs continuous_const).measurableSet
  have hgm : Measurable g := Measurable.ite hS
    (measurable_const.div ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp hN)).ennreal_ofReal
    measurable_const
  have h1 : 1 ≤ ∫⁻ ξ, g ξ := by
    rw [lintegral_unfold hgm]
    have h2 : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) 1), 1 ≤ ∑' k : ℤ, g (s + k) := by
      filter_upwards [ae_restrict_of_ae (ae_adm m)] with s hs
      refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.Ico (labLo s m) (labHi s m)))
      have h3 : ∀ k ∈ Finset.Ico (labLo s m) (labHi s m), g (s + k) = ENNReal.ofReal (1 / (labN s m : ℝ)) :=
        fun k hk => by
          rw [Finset.mem_Ico] at hk
          have a1 : (labLo s m : ℝ) ≤ k := by exact_mod_cast hk.1
          have a2 : (k : ℝ) + 1 ≤ labHi s m := by exact_mod_cast hk.2
          have a3 := lo_gt s m
          have a4 := hi_lt s m
          simp only [hg]
          rw [ite_eq_left (abs_lt.2 ⟨by linarith, by linarith⟩), labN_add]
      have h4 : (0 : ℝ) < labN s m := by exact_mod_cast hs.labN_pos hm
      rw [Finset.sum_congr rfl h3, Finset.sum_const, Int.card_Ico]
      change 1 ≤ labN s m • ENNReal.ofReal (1 / (labN s m : ℝ))
      rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul h4.le, mul_one_div_cancel h4.ne',
        ENNReal.ofReal_one]
    calc (1 : ENNReal) = ∫⁻ _ in Set.Ioc (0 : ℝ) 1, 1 := by simp
      _ ≤ _ := lintegral_mono_ae h2
  have h5 : (∫⁻ ξ, ENNReal.ofReal (dfac ξ m)) + ∫⁻ ξ, g ξ ≤ ENNReal.ofReal m := by
    rw [← lintegral_add_right _ hgm]
    calc ∫⁻ ξ, (ENNReal.ofReal (dfac ξ m) + g ξ) ≤ ∫⁻ ξ, {ξ : ℝ | |ξ| < m / 2}.indicator 1 ξ := by
          refine lintegral_mono fun ξ => ?_
          simp only [hg, dfac, Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
          split_ifs with h
          · have h6 : (1 : ℝ) / (labN ξ m : ℝ) ≤ 1 := by
              rcases Nat.eq_zero_or_pos (labN ξ m) with h7 | h7
              · rw [h7]; simp
              · exact (div_le_one (by exact_mod_cast h7)).2 (by exact_mod_cast h7)
            rw [← ENNReal.ofReal_add (by linarith) (by positivity), sub_add_cancel, ENNReal.ofReal_one]
          · simp
      _ = ENNReal.ofReal m := by
        rw [lintegral_indicator_one hS]
        have : {ξ : ℝ | |ξ| < m / 2} = Set.Ioo (-(m / 2)) (m / 2) := by ext; simp [abs_lt]
        rw [this, Real.volume_Ioo]
        congr 1
        ring
  rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one]
  refine ENNReal.le_sub_of_add_le_right ENNReal.one_ne_top ?_
  exact (add_le_add_right h1 _).trans h5

variable {r : ℝ → ℝ} (hr : IsDesign r) {γ : ℝ} (hγ : 1 ≤ γ)
include hr

omit hr in
theorem integral_angM_even {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) (hf' : ∀ θ, f (-θ) = f θ) :
    ∫ θ, f θ ∂angM = Real.pi * cavg f := by
  have hpi := Real.pi_pos
  have h1 : ∀ θ, f (2 * Real.pi - θ) = f θ := fun θ => by
    rw [← hf' θ, ← hf (-θ)]
    congr 1
    ring
  rw [integral_angM, cavg, integral_two_pi h1]
  field_simp

theorem integral_adens : ∫ θ, adens r θ ∂angM = 1 := by
  have hpi := Real.pi_pos
  unfold adens
  rw [integral_div]
  have h := integral_angM_even (f := circRatio r) hr.isCirc.periodic (circRatio_neg r)
  rw [hr.cavg_circRatio, mul_one] at h
  unfold circRatio at h
  rw [h, div_self hpi.ne']

theorem adens_integrable : Integrable (adens r) angM :=
  ((continuous_adens hr).integrableOn_Icc (a := 0) (b := Real.pi)).mono_set Set.Ioo_subset_Icc_self

include hγ

theorem integral_adens_mrat : Integrable (fun θ => adens r θ * (mrat r γ θ - 1)) angM ∧
    ∫ θ, adens r θ * (mrat r γ θ - 1) ∂angM = γ - 1 := by
  have hpi := Real.pi_pos
  have h0 := isCirc_dens hr (zero_lt_one.trans_le hγ)
  have h1 : ∀ᵐ θ ∂angM, dens r γ θ / Real.pi - adens r θ = adens r θ * (mrat r γ θ - 1) :=
    ae_angM.2 (Eventually.of_forall fun θ hθ => by
      have := hr.pos _ (cos_mem_Ioo hθ)
      rw [mrat, adens]
      field_simp)
  have hi : Integrable (dens r γ) angM := by
    have h3 := (h0.intervalIntegrable 0 Real.pi).1
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo] at h3
  have hi2 : Integrable (fun θ => dens r γ θ / Real.pi - adens r θ) angM :=
    (hi.div_const _).sub (adens_integrable hr)
  refine ⟨hi2.congr h1, ?_⟩
  rw [← integral_congr_ae h1, integral_sub (hi.div_const _) (adens_integrable hr), integral_adens hr, integral_div,
    integral_angM_even h0.periodic (ang_neg _), cavg_dens hr (zero_lt_one.trans_le hγ)]
  field_simp

/-- Almost every frequency is admissible at almost every point. -/
theorem ae_ae_adm : ∀ᵐ ξ : ℝ, ∀ᵐ θ ∂angM, AdmF ξ (mrat r γ θ) := by
  obtain ⟨hm, -⟩ := mrat_facts hr hγ
  set m := hm.mk with hmdef
  have hmm : Measurable m := hm.stronglyMeasurable_mk.measurable
  have hS : MeasurableSet {q : ℝ × ℝ | AdmF q.1 (m q.2)} := by
    have h1 : {q : ℝ × ℝ | AdmF q.1 (m q.2)} = (⋂ k : ℤ, {q : ℝ × ℝ | m q.2 / 2 + q.1 = k}ᶜ) ∩
        ⋂ k : ℤ, {q : ℝ × ℝ | m q.2 / 2 - q.1 = k}ᶜ := by
      ext q
      simp [AdmF]
    rw [h1]
    have h2 : Measurable fun q : ℝ × ℝ => m q.2 / 2 := (hmm.comp measurable_snd).div_const 2
    exact (MeasurableSet.iInter fun k => (measurableSet_eq_fun (h2.add measurable_fst) measurable_const).compl).inter
      (MeasurableSet.iInter fun k => (measurableSet_eq_fun (h2.sub measurable_fst) measurable_const).compl)
  have h3 : ∀ᵐ θ ∂angM, ∀ᵐ ξ : ℝ, AdmF ξ (m θ) := Eventually.of_forall fun θ => ae_adm _
  have h4 := (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := angM) (p := fun ξ θ => AdmF ξ (m θ)) hS).2 h3
  filter_upwards [h4] with ξ h5
  filter_upwards [h5, hm.ae_eq_mk] with θ h6 h7
  rw [h7]
  exact h6

/-- The function `Φ(ξ) = ∫ ψ² d_ξ dθ` of the written proof. -/
def phiLim (r : ℝ → ℝ) (γ : ℝ) (ψ : ℝ → ℝ) (ξ : ℝ) : ℝ := ∫ θ, ψ θ ^ 2 * dfac ξ (mrat r γ θ) ∂angM

theorem phiLim_facts {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 angM) : AEMeasurable (phiLim r γ ψ) volume ∧
    ∀ ξ, 0 ≤ phiLim r γ ψ ξ ∧ phiLim r γ ψ ξ ≤ ∫ θ, ψ θ ^ 2 ∂angM ∧
      Integrable (fun θ => ψ θ ^ 2 * dfac ξ (mrat r γ θ)) angM := by
  obtain ⟨hm, -⟩ := mrat_facts hr hγ
  have hi : ∀ ξ, Integrable (fun θ => ψ θ ^ 2 * dfac ξ (mrat r γ θ)) angM := fun ξ =>
    hψ.integrable_sq.mul_bdd (c := 1) (aesm_dfac ξ hm) (Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (dfac_mem _ _).1]
      exact (dfac_mem _ _).2)
  constructor
  · have h1 : AEStronglyMeasurable (fun q : ℝ × ℝ => ψ q.2 ^ 2 * dfac q.1 (mrat r γ q.2)) (volume.prod angM) := by
      refine AEStronglyMeasurable.mul ?_ ?_
      · exact (hψ.aestronglyMeasurable.comp_snd).pow 2
      · exact (measurable_dfac.comp_aemeasurable
          (measurable_fst.aemeasurable.prodMk hm.aemeasurable.comp_snd)).aestronglyMeasurable
    exact h1.integral_prod_right'.aemeasurable
  · intro ξ
    refine ⟨integral_nonneg fun θ => mul_nonneg (sq_nonneg _) (dfac_mem _ _).1,
      integral_mono (hi ξ) hψ.integrable_sq fun θ => ?_, hi ξ⟩
    exact mul_le_of_le_one_right (sq_nonneg _) (dfac_mem _ _).2

/-- The upper bound for the integral of `Φ` over all frequencies, from (5.10) of the written proof. -/
theorem lintegral_phiLim {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 angM) (hA : ∀ᵐ θ ∂angM, ψ θ ^ 2 ≤ adens r θ) :
    ∫⁻ ξ, ENNReal.ofReal (phiLim r γ ψ ξ) ≤ ENNReal.ofReal (γ - 1) := by
  obtain ⟨hm, hm1⟩ := mrat_facts hr hγ
  have h1 : ∀ ξ, ENNReal.ofReal (phiLim r γ ψ ξ) =
      ∫⁻ θ, ENNReal.ofReal (ψ θ ^ 2) * ENNReal.ofReal (dfac ξ (mrat r γ θ)) ∂angM := fun ξ => by
    rw [phiLim, ofReal_integral_eq_lintegral_ofReal ((phiLim_facts hr hγ hψ).2 ξ).2.2
      (Eventually.of_forall fun θ => mul_nonneg (sq_nonneg _) (dfac_mem _ _).1)]
    exact lintegral_congr fun θ => ENNReal.ofReal_mul (sq_nonneg _)
  simp only [h1]
  have h2 : AEMeasurable (fun q : ℝ × ℝ => ENNReal.ofReal (ψ q.2 ^ 2) * ENNReal.ofReal (dfac q.1 (mrat r γ q.2)))
      (volume.prod angM) := by
    have a1 : AEMeasurable (fun q : ℝ × ℝ => ENNReal.ofReal (ψ q.2 ^ 2)) (volume.prod angM) :=
      ((hψ.aestronglyMeasurable.aemeasurable.comp_snd).pow_const 2).ennreal_ofReal
    have a2 : AEMeasurable (fun q : ℝ × ℝ => ENNReal.ofReal (dfac q.1 (mrat r γ q.2))) (volume.prod angM) :=
      (measurable_dfac.comp_aemeasurable
        (measurable_fst.aemeasurable.prodMk hm.aemeasurable.comp_snd)).ennreal_ofReal
    exact a1.mul a2
  rw [lintegral_lintegral_swap h2, ← (integral_adens_mrat hr hγ).2]
  refine le_trans (lintegral_mono_ae ?_) (le_of_eq (ofReal_integral_eq_lintegral_ofReal
    (integral_adens_mrat hr hγ).1 ?_).symm)
  · filter_upwards [hm1, hA] with θ a1 a2
    have a3 : Measurable fun ξ => ENNReal.ofReal (dfac ξ (mrat r γ θ)) :=
      (measurable_dfac.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
    rw [lintegral_const_mul _ a3, ENNReal.ofReal_mul ((sq_nonneg _).trans a2)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal a2) (lintegral_dfac a1)
  · filter_upwards [hm1, hA] with θ a1 a2
    exact mul_nonneg ((sq_nonneg _).trans a2) (by linarith)

end

end ExponentialWindow
