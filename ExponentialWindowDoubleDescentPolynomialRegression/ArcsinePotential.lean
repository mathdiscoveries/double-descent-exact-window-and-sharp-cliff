/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The arcsine density and its potential

The arcsine density has the mass `1`, and its logarithmic potential is `-log 2` on `[-1, 1]`. With
`x = cos φ` and `t = cos θ` this is Jensen's formula for the two points `e^{±iφ}` of the circle.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory Filter Topology

theorem arcsine_eq (x : ℝ) : arcsine x = 1 / Real.pi * (1 / √(1 - x ^ 2)) := by
  rw [arcsine, one_div_mul_one_div]

theorem sqrt_pos_of_mem {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : 0 < √(1 - x ^ 2) :=
  Real.sqrt_pos.2 (by nlinarith [hx.1, hx.2])

theorem arcsine_pos {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : 0 < arcsine x := by
  have := sqrt_pos_of_mem hx
  rw [arcsine]
  positivity

theorem intervalIntegrable_arcsine : IntervalIntegrable arcsine volume (-1) 1 := by
  have h : IntervalIntegrable (fun x : ℝ => 1 / √(1 - x ^ 2)) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine intervalIntegral.integrableOn_deriv_of_nonneg Real.continuous_arcsin.continuousOn
      (fun x hx => Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne) fun x _ => by positivity
  rw [funext arcsine_eq]
  exact h.const_mul _

theorem integral_arcsine : ∫ x in (-1 : ℝ)..1, arcsine x = 1 := by
  have h : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (fun x => 1 / Real.pi * Real.arcsin x) (arcsine x) x := fun x hx => by
    rw [arcsine_eq]
    exact (Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne).const_mul _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
    (Real.continuous_arcsin.const_mul _).continuousOn h intervalIntegrable_arcsine]
  simp only [Real.arcsin_one, Real.arcsin_neg]
  field_simp
  norm_num

/-- The product of the distances of `e^{iθ}` to `e^{iφ}` and `e^{-iφ}`. -/
theorem norm_mul_norm_circle (θ φ : ℝ) :
    ‖circleMap 0 1 θ - circleMap 0 1 φ‖ * ‖circleMap 0 1 θ - circleMap 0 1 (-φ)‖ =
      2 * |Real.cos φ - Real.cos θ| := by
  have hz : ∀ t : ℝ, circleMap 0 1 t = ⟨Real.cos t, Real.sin t⟩ := fun t => by
    apply Complex.ext <;> simp [circleMap, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 := Real.sin_sq_add_cos_sq φ
  rw [← norm_mul]
  have h : ‖(circleMap 0 1 θ - circleMap 0 1 φ) * (circleMap 0 1 θ - circleMap 0 1 (-φ))‖ ^ 2 =
      (2 * |Real.cos φ - Real.cos θ|) ^ 2 := by
    rw [norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm, hz, hz, hz, mul_pow, sq_abs,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Real.cos_neg, Real.sin_neg]
    have e1 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith
    have e2 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linarith
    linear_combination (Real.sin θ ^ 2 - 2 * Real.sin φ ^ 2 + 1 - Real.cos θ ^ 2 +
      2 * (Real.cos θ - Real.cos φ) ^ 2) * e1 + (Real.sin φ ^ 2 + 1 - Real.cos φ ^ 2 -
      2 * (1 - Real.cos θ ^ 2) + 2 * (Real.cos θ - Real.cos φ) ^ 2) * e2
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h

theorem integral_log_circle (φ : ℝ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Real.log ‖circleMap 0 1 θ - circleMap 0 1 φ‖ = 0 := by
  have h := circleAverage_log_norm_sub_const_eq_posLog (a := circleMap 0 1 φ)
  rw [Real.circleAverage_def, smul_eq_mul] at h
  have hn : ‖circleMap 0 1 φ‖ = 1 := by simp
  rw [hn, Real.posLog_one] at h
  exact (mul_eq_zero.1 h).resolve_left (by positivity)

theorem intervalIntegrable_log_circle (φ : ℝ) :
    IntervalIntegrable (fun θ => Real.log ‖circleMap 0 1 θ - circleMap 0 1 φ‖) volume 0
      (2 * Real.pi) :=
  MeromorphicOn.circleIntegrable_log_norm (f := fun z => z - circleMap 0 1 φ) (c := 0) (R := 1)
    fun _ _ => by fun_prop

/-- Almost every `θ` has `cos θ ≠ cos φ`. -/
theorem ae_cos_ne (φ : ℝ) : ∀ᵐ θ : ℝ, Real.cos φ ≠ Real.cos θ := by
  have h : {θ : ℝ | ¬ Real.cos φ ≠ Real.cos θ}.Countable := by
    have : {θ : ℝ | ¬ Real.cos φ ≠ Real.cos θ} ⊆
        (Set.range fun k : ℤ => 2 * k * Real.pi + φ) ∪ Set.range fun k : ℤ => 2 * k * Real.pi - φ := by
      intro θ hθ
      simp only [Set.mem_ofPred_eq, not_not] at hθ
      obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 hθ
      · exact Or.inl ⟨k, hk.symm⟩
      · exact Or.inr ⟨k, hk.symm⟩
    exact ((Set.countable_range _).union (Set.countable_range _)).mono this
  exact h.measure_zero volume

theorem log_cos_sub_ae (φ : ℝ) : ∀ᵐ θ : ℝ, Real.log |Real.cos φ - Real.cos θ| =
    Real.log ‖circleMap 0 1 θ - circleMap 0 1 φ‖ +
      Real.log ‖circleMap 0 1 θ - circleMap 0 1 (-φ)‖ - Real.log 2 := by
  filter_upwards [ae_cos_ne φ] with θ hθ
  have h := norm_mul_norm_circle θ φ
  have h0 : 0 < |Real.cos φ - Real.cos θ| := abs_pos.2 (sub_ne_zero.2 hθ)
  have h1 : ‖circleMap 0 1 θ - circleMap 0 1 φ‖ ≠ 0 := fun h' => by
    rw [h', zero_mul] at h; linarith
  have h2 : ‖circleMap 0 1 θ - circleMap 0 1 (-φ)‖ ≠ 0 := fun h' => by
    rw [h', mul_zero] at h; linarith
  rw [← Real.log_mul h1 h2, h, Real.log_mul two_ne_zero h0.ne']
  ring

theorem intervalIntegrable_log_cos_sub (φ : ℝ) :
    IntervalIntegrable (fun θ => Real.log |Real.cos φ - Real.cos θ|) volume 0 (2 * Real.pi) := by
  refine (((intervalIntegrable_log_circle φ).add (intervalIntegrable_log_circle (-φ))).sub
    (intervalIntegrable_const (c := Real.log 2))).congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [log_cos_sub_ae φ] with θ hθ
  simpa using hθ.symm

theorem integral_log_cos_sub (φ : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.log |Real.cos φ - Real.cos θ| = -(Real.pi * Real.log 2) := by
  have hi := intervalIntegrable_log_cos_sub φ
  have hpi := Real.pi_pos
  have h1 : ∫ θ in (0 : ℝ)..2 * Real.pi, Real.log |Real.cos φ - Real.cos θ| =
      -(2 * Real.pi * Real.log 2) := by
    rw [intervalIntegral.integral_congr_ae ((log_cos_sub_ae φ).mono fun θ h _ => h),
      intervalIntegral.integral_sub ((intervalIntegrable_log_circle φ).add
        (intervalIntegrable_log_circle (-φ))) intervalIntegrable_const,
      intervalIntegral.integral_add (intervalIntegrable_log_circle φ)
        (intervalIntegrable_log_circle (-φ)), integral_log_circle, integral_log_circle]
    simp
  have ha : IntervalIntegrable (fun θ => Real.log |Real.cos φ - Real.cos θ|) volume 0 Real.pi :=
    hi.mono_set (by
      rw [Set.uIcc_of_le hpi.le, Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc_right (by linarith))
  have hb : IntervalIntegrable (fun θ => Real.log |Real.cos φ - Real.cos θ|) volume Real.pi
      (2 * Real.pi) := hi.mono_set (by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc_left hpi.le)
  have h2 : ∫ θ in Real.pi..2 * Real.pi, Real.log |Real.cos φ - Real.cos θ| =
      ∫ θ in (0 : ℝ)..Real.pi, Real.log |Real.cos φ - Real.cos θ| := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi)
      (fun θ => Real.log |Real.cos φ - Real.cos θ|) (2 * Real.pi)
    rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [Real.cos_two_pi_sub]
  rw [← intervalIntegral.integral_add_adjacent_intervals ha hb, h2] at h1
  linarith

theorem image_cos_Ioo : Real.cos '' Set.Ioo 0 Real.pi = Set.Ioo (-1) 1 := by
  ext t
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    constructor
    · rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
    · rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
  · intro ht
    exact ⟨Real.arccos t, ⟨Real.arccos_pos.2 ht.2, Real.arccos_lt_pi.2 ht.1⟩,
      Real.cos_arccos ht.1.le ht.2.le⟩

/-- Integration against the arcsine density in the angle `t = cos θ`. -/
theorem integral_mul_arcsine (g : ℝ → ℝ) :
    ∫ t in (-1 : ℝ)..1, g t * arcsine t =
      1 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) := by
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo, ← image_cos_Ioo,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt)
      (Real.injOn_cos.mono Set.Ioo_subset_Icc_self), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hq : √(1 - Real.cos θ ^ 2) = Real.sin θ := by
    rw [← Real.sin_sq, Real.sqrt_sq hs.le]
  simp only [smul_eq_mul, abs_neg, abs_of_pos hs, arcsine, hq]
  field_simp

/-- The potential of the arcsine density is constant on `[-1, 1]`. -/
theorem potential_arcsine {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    potential arcsine x = -Real.log 2 := by
  have h := integral_mul_arcsine fun t => Real.log |x - t|
  rw [potential, h]
  rw [← Real.cos_arccos hx.1 hx.2, integral_log_cos_sub]
  field_simp

theorem potential_const_mul (c : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    potential (fun t => c * h t) x = c * potential h x := by
  rw [potential, potential, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ => by ring

/-- Densities that agree almost everywhere on `(-1, 1)` have the same potential. -/
theorem potential_congr_ae {h h' : ℝ → ℝ}
    (hh : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), h x = h' x) : potential h = potential h' := by
  ext x
  rw [potential, potential, intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [hh] with t ht
  rw [ht]

end ExponentialWindow
