/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.NullFunctional
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Algebra.Order.Interval.Set.Group

/-!
# The substitution by the phase

The substitution `t = 1 - R(cos θ)`, with the distribution function `R` of the nodes, turns the waves
in the phase into ordinary exponentials. It gives the limit (5.3) of the written proof, by the
lemma of Riemann and Lebesgue, and the identity of Plancherel used for (5.9), which is proved here
from Parseval's identity on `(0, 1]` by summing over the integer translates of the frequency.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

/-- The level `t = 1 - R(cos θ)` of the point `cos θ`, counted from the right end. -/
def tph (r : ℝ → ℝ) (θ : ℝ) : ℝ := 1 - cdf r (Real.cos θ)

/-- The density of `t` with respect to the angle: `r(cos θ)/π`. -/
def adens (r : ℝ → ℝ) (θ : ℝ) : ℝ := r (Real.cos θ) / Real.pi

/-- The shift of the phase: `0` for the closed and `1/2` for the open rule. -/
def shf (closed : Bool) : ℝ := if closed = true then 0 else 1 / 2

theorem phs_eq (r : ℝ → ℝ) (closed : Bool) (n : ℕ) (θ : ℝ) :
    phs r closed n θ = levN closed n * tph r θ - shf closed := rfl

theorem wave_add (ξ s t : ℝ) : wave ξ (s + t) = wave ξ s * wave ξ t := by
  rw [wave, wave, wave, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem wave_add_left (ξ η s : ℝ) : wave (ξ + η) s = wave ξ s * wave η s := by
  rw [wave, wave, wave, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem wave_phs (r : ℝ → ℝ) (closed : Bool) (n : ℕ) (ξ θ : ℝ) :
    wave ξ (phs r closed n θ) = wave ξ (-shf closed) * wave (ξ * levN closed n) (tph r θ) := by
  rw [phs_eq, sub_eq_add_neg, wave_add, mul_comm]
  congr 1
  rw [wave, wave]
  congr 3
  ring

variable {r : ℝ → ℝ} (hr : IsDesign r)
include hr

theorem adens_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) : 0 < adens r θ :=
  div_pos (hr.pos _ (cos_mem_Ioo hθ)) Real.pi_pos

theorem continuous_adens : Continuous (adens r) := (continuous_circRatio hr.continuousOn).div_const _

theorem continuous_tph : Continuous (tph r) := continuous_const.sub (continuous_cdf_cos hr)

theorem hasDerivAt_cdf {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : HasDerivAt (cdf r) (rho r x) x := by
  have hc : ContinuousOn (rho r) (Set.Ioo (-1) 1) :=
    (hr.continuousOn.mono Set.Ioo_subset_Icc_self).mul continuousOn_arcsine
  refine intervalIntegral.integral_hasDerivAt_right
    (hr.intervalIntegrable (by norm_num) ⟨hx.1.le, hx.2.le⟩) ?_
    (hc.continuousAt (Ioo_mem_nhds hx.1 hx.2))
  exact hc.stronglyMeasurableAtFilter isOpen_Ioo x hx

theorem hasDerivAt_tph {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) : HasDerivAt (tph r) (adens r θ) θ := by
  have h := ((hasDerivAt_cdf hr (cos_mem_Ioo hθ)).comp θ (Real.hasDerivAt_cos θ)).const_sub 1
  refine h.congr_deriv ?_
  have hs := Real.sin_pos_of_mem_Ioo hθ
  rw [rho, arcsine_cos, abs_of_pos hs, adens]
  field_simp

theorem injOn_tph : Set.InjOn (tph r) (Set.Ioo 0 Real.pi) := by
  intro a ha b hb h
  have h1 : cdf r (Real.cos a) = cdf r (Real.cos b) := by simpa [tph] using h
  have h2 := hr.strictMonoOn_cdf.injOn (cos_mem_Icc a) (cos_mem_Icc b) h1
  exact Real.injOn_cos ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩ h2

theorem image_tph : tph r '' Set.Ioo 0 Real.pi = Set.Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    have h := cdf_mem hr (cos_mem_Ioo hθ)
    exact ⟨by rw [tph]; linarith [h.2], by rw [tph]; linarith [h.1]⟩
  · intro ht
    obtain ⟨x, hx, h⟩ := hr.surjOn_cdf (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨Real.arccos x, ⟨Real.arccos_pos.2 (lt_of_le_of_ne hx.2 ?_), lt_of_le_of_ne (Real.arccos_le_pi x) ?_⟩, ?_⟩
    · rintro rfl
      rw [hr.cdf_one] at h
      linarith [ht.1]
    · intro h1
      have h2 : x = -1 := by rw [← Real.cos_arccos hx.1 hx.2, h1, Real.cos_pi]
      rw [h2, cdf_neg_one] at h
      linarith [ht.2]
    · rw [tph, Real.cos_arccos hx.1 hx.2, h]
      ring

/-- The substitution: an integrable `G` on `(0, π)` becomes a function `F` on `(0, 1)`. -/
theorem exists_subst (G : ℝ → ℂ) : ∃ F : ℝ → ℂ, (∀ θ ∈ Set.Ioo 0 Real.pi, G θ = adens r θ • F (tph r θ)) ∧
    (IntegrableOn F (Set.Ioo 0 1) ↔ Integrable G angM) ∧
    (∀ a : ℝ → ℂ, ∫ θ, G θ * a (tph r θ) ∂angM = ∫ t in Set.Ioo (0 : ℝ) 1, F t * a t) := by
  have hd : ∀ θ ∈ Set.Ioo 0 Real.pi, HasDerivWithinAt (tph r) (adens r θ) (Set.Ioo 0 Real.pi) θ :=
    fun θ hθ => (hasDerivAt_tph hr hθ).hasDerivWithinAt
  have hF : ∀ θ ∈ Set.Ioo 0 Real.pi, G θ = adens r θ •
      (fun t => (adens r (Function.invFunOn (tph r) (Set.Ioo 0 Real.pi) t))⁻¹ •
        G (Function.invFunOn (tph r) (Set.Ioo 0 Real.pi) t)) (tph r θ) := fun θ hθ => by
    simp only
    rw [(injOn_tph hr).leftInvOn_invFunOn hθ, smul_smul, mul_inv_cancel₀ (adens_pos hr hθ).ne', one_smul]
  set F : ℝ → ℂ := fun t => (adens r (Function.invFunOn (tph r) (Set.Ioo 0 Real.pi) t))⁻¹ •
        G (Function.invFunOn (tph r) (Set.Ioo 0 Real.pi) t)
  refine ⟨F, hF, ?_, fun a => ?_⟩
  · rw [← image_tph hr, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd (injOn_tph hr),
      angM]
    refine integrableOn_congr_fun (fun θ hθ => ?_) measurableSet_Ioo
    rw [abs_of_pos (adens_pos hr hθ), ← hF θ hθ]
  · rw [← image_tph hr, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd (injOn_tph hr), angM]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    beta_reduce
    rw [abs_of_pos (adens_pos hr hθ), hF θ hθ, smul_mul_assoc]

/-- The limit (5.3) of the written proof: `∫ G e_k(s_n) dθ → 0` for `k ≠ 0`. -/
theorem tendsto_integral_wave {G : ℝ → ℂ} {k : ℝ} (hk : k ≠ 0) (closed : Bool) :
    Tendsto (fun n : ℕ => ∫ θ, G θ * wave k (phs r closed n θ) ∂angM) atTop (𝓝 0) := by
  obtain ⟨F, -, -, h2⟩ := exists_subst hr G
  have hN : Tendsto (fun n : ℕ => levN closed n) atTop atTop :=
    tendsto_atTop_mono (fun n => (levN_bounds closed n).1)
      (tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop)
  have hq : Tendsto (fun n : ℕ => ‖-(k * levN closed n)‖) atTop atTop := by
    simp only [norm_neg, norm_mul, Real.norm_eq_abs]
    exact (tendsto_abs_atTop_atTop.comp hN).const_mul_atTop (abs_pos.2 hk)
  have h3 := (Real.tendsto_integral_exp_smul_cocompact ((Set.Ioo (0 : ℝ) 1).indicator F)).comp
    ((by rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]; exact hq) :
      Tendsto (fun n : ℕ => -(k * levN closed n)) atTop (cocompact ℝ))
  have h4 := h3.norm
  rw [norm_zero] at h4
  · refine squeeze_zero_norm (fun n => le_of_eq ?_) h4
    have h5 : ∫ θ, G θ * wave k (phs r closed n θ) ∂angM =
        wave k (-shf closed) * ∫ t in Set.Ioo (0 : ℝ) 1, F t * wave (k * levN closed n) t := by
      rw [← h2, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
      beta_reduce
      rw [wave_phs]
      ring
    rw [h5, norm_mul, norm_wave, one_mul, ← integral_indicator measurableSet_Ioo]
    simp only [Function.comp]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    beta_reduce
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Circle.smul_def, Real.fourierChar_apply,
        smul_eq_mul, mul_comm, wave]
      congr 2
      push_cast
      ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]

end

section

/-- The integral over the line as an integral over a period of the sums over the translates. -/
theorem lintegral_unfold {g : ℝ → ENNReal} (hg : Measurable g) :
    ∫⁻ ξ, g ξ = ∫⁻ s in Set.Ioc (0 : ℝ) 1, ∑' k : ℤ, g (s + k) := by
  have h0 : ∀ k : ℤ, AEMeasurable (fun s : ℝ => g (s + k)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    fun k => (hg.comp (measurable_id.add_const (k : ℝ))).aemeasurable
  rw [lintegral_tsum h0, ← setLIntegral_univ,
    ← iUnion_Ioc_add_intCast (0 : ℝ), lintegral_iUnion (fun _ => measurableSet_Ioc)
      (Set.pairwise_disjoint_Ioc_add_intCast (0 : ℝ))]
  refine tsum_congr fun k => ?_
  have h := (measurePreserving_add_right (volume : Measure ℝ) (k : ℝ)).setLIntegral_comp_preimage
    (s := Set.Ioc (0 + (k : ℝ)) (0 + k + 1)) measurableSet_Ioc hg
  rw [← h]
  congr 2
  ext s
  simp only [Set.mem_preimage, Set.mem_Ioc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Parseval's identity on `(0, 1)` at a shifted frequency. -/
theorem tsum_wave_sq {F : ℝ → ℂ} (hF : MemLp F 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) (s : ℝ) :
    ∑' k : ℤ, ENNReal.ofReal (‖∫ t in Set.Ioc (0 : ℝ) 1, F t * wave (s + k) t‖ ^ 2) =
      ENNReal.ofReal (∫ t in Set.Ioc (0 : ℝ) 1, ‖F t‖ ^ 2) := by
  have hF' : MemLp (fun t => F t * wave s t) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine hF.congr_norm (hF.aestronglyMeasurable.mul (continuous_wave s).aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
    rw [norm_mul, norm_wave, mul_one]
  have hS := hasSum_sq_fourierCoeffOn zero_lt_one hF'
  simp only [sub_zero, inv_one, one_smul, norm_mul, norm_wave, mul_one] at hS
  have h1 := ENNReal.ofReal_tsum_of_nonneg (fun k => sq_nonneg _) hS.summable
  rw [hS.tsum_eq, intervalIntegral.integral_of_le zero_le_one] at h1
  rw [h1, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k => ?_
  congr 3
  rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul, intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  beta_reduce
  rw [fourier_coe_apply, smul_eq_mul, wave_add_left, Equiv.neg_apply]
  have h2 : Complex.exp (2 * Real.pi * Complex.I * (-k : ℤ) * t / (1 : ℝ)) = wave (-k : ℤ) t := by
    rw [wave]
    congr 1
    push_cast
    ring
  rw [h2]
  ring

theorem continuous_integral_wave {F : ℝ → ℂ} {μ : Measure ℝ} (hF : Integrable F μ) {c : ℝ → ℝ}
    (hc : Measurable c) : Continuous fun ξ : ℝ => ∫ t, F t * wave ξ (c t) ∂μ := by
  have hw : ∀ ξ : ℝ, Measurable fun t => wave ξ (c t) := fun ξ => (continuous_wave ξ).measurable.comp hc
  refine continuous_of_dominated (bound := fun t => ‖F t‖) (fun ξ => hF.1.mul (hw ξ).aestronglyMeasurable)
    (fun ξ => Eventually.of_forall fun t => ?_) hF.norm (Eventually.of_forall fun t => ?_)
  · rw [norm_mul, norm_wave, mul_one]
  · refine continuous_const.mul ?_
    unfold wave
    fun_prop

variable {r : ℝ → ℝ} (hr : IsDesign r)
include hr

/-- Plancherel's identity for the waves in the phase. -/
theorem lintegral_wave_sq {G : ℝ → ℂ} (hG : Integrable G angM)
    (hG2 : Integrable (fun θ => ‖G θ‖ ^ 2 / adens r θ) angM) (closed : Bool) {n : ℕ} (hn : 2 ≤ n) :
    ∫⁻ ξ, ENNReal.ofReal (‖∫ θ, G θ * wave ξ (phs r closed n θ) ∂angM‖ ^ 2) =
      ENNReal.ofReal (1 / levN closed n * ∫ θ, ‖G θ‖ ^ 2 / adens r θ ∂angM) := by
  obtain ⟨F, h0, h1, h2⟩ := exists_subst hr G
  have hN : 0 < levN closed n := by
    have := (levN_bounds closed n).1
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hFi := h1.2 hG
  have hFi' : IntegrableOn F (Set.Ioc 0 1) := by rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  -- the squared norm
  have hd : ∀ θ ∈ Set.Ioo 0 Real.pi, HasDerivWithinAt (tph r) (adens r θ) (Set.Ioo 0 Real.pi) θ :=
    fun θ hθ => (hasDerivAt_tph hr hθ).hasDerivWithinAt
  have e1 : ∀ θ ∈ Set.Ioo 0 Real.pi, |adens r θ| • ‖F (tph r θ)‖ ^ 2 = ‖G θ‖ ^ 2 / adens r θ := fun θ hθ => by
    have h := adens_pos hr hθ
    rw [h0 θ hθ, norm_smul, Real.norm_eq_abs, abs_of_pos h, smul_eq_mul]
    field_simp
  have hF2 : IntegrableOn (fun t => ‖F t‖ ^ 2) (Set.Ioo 0 1) := by
    rw [← image_tph hr, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd (injOn_tph hr)]
    exact (integrableOn_congr_fun e1 measurableSet_Ioo).2 hG2
  have hF3 : ∫ t in Set.Ioc (0 : ℝ) 1, ‖F t‖ ^ 2 = ∫ θ, ‖G θ‖ ^ 2 / adens r θ ∂angM := by
    rw [integral_Ioc_eq_integral_Ioo, ← image_tph hr,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd (injOn_tph hr), angM]
    exact setIntegral_congr_fun measurableSet_Ioo e1
  have hFm : MemLp F 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    rw [memLp_two_iff_integrable_sq_norm hFi'.1]
    rwa [← IntegrableOn, integrableOn_Ioc_iff_integrableOn_Ioo]
  set g : ℝ → ENNReal := fun ξ => ENNReal.ofReal (‖∫ t in Set.Ioc (0 : ℝ) 1, F t * wave ξ t‖ ^ 2) with hg
  have hgm : Measurable g :=
    ((continuous_integral_wave hFi' measurable_id).norm.pow 2).measurable.ennreal_ofReal
  have e2 : ∀ ξ, ENNReal.ofReal (‖∫ θ, G θ * wave ξ (phs r closed n θ) ∂angM‖ ^ 2) =
      g (levN closed n * ξ) := fun ξ => by
    rw [hg]
    have h5 : ∫ θ, G θ * wave ξ (phs r closed n θ) ∂angM =
        wave ξ (-shf closed) * ∫ t in Set.Ioc (0 : ℝ) 1, F t * wave (levN closed n * ξ) t := by
      rw [integral_Ioc_eq_integral_Ioo, ← h2, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
      beta_reduce
      rw [wave_phs, mul_comm ξ (levN closed n)]
      ring
    rw [h5, norm_mul, norm_wave, one_mul]
  simp only [e2]
  have e3 : ∫⁻ ξ, g (levN closed n * ξ) = ENNReal.ofReal (1 / levN closed n) * ∫⁻ ξ, g ξ := by
    have h6 := Real.smul_map_volume_mul_left hN.ne'
    conv_rhs => rw [← h6]
    rw [lintegral_smul_measure, lintegral_map hgm (measurable_const_mul _), smul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), abs_of_pos hN, one_div, inv_mul_cancel₀ hN.ne',
      ENNReal.ofReal_one, one_mul]
  rw [e3, lintegral_unfold hgm, ENNReal.ofReal_mul (by positivity), ← hF3]
  congr 1
  simp only [hg]
  simp only [tsum_wave_sq hFm]
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]

end

end ExponentialWindow
