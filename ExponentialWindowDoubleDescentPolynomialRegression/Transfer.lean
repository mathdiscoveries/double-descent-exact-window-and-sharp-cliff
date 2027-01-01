/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.ArcsinePotential
public import ExponentialWindowDoubleDescentPolynomialRegression.CircleExistence

/-!
# From the interval to the circle

With `x = cos θ` a density `h` on `(-1, 1)` with `|h| ≤ C η` becomes the bounded even function
`ang h θ = π |sin θ| h(cos θ)` on the circle, which is the ratio `h/η` at `cos θ`. Its average is the
mass of `h`, and `U^h(cos φ) = 2 cpot 0 (ang h) φ - (log 2) ∫ h`. The bounds between densities in
Section 1 of the written proof are read off from this dictionary.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-! ## Null sets -/

/-- Null sets of `x` and null sets of `θ` correspond under `x = cos θ`. -/
theorem ae_cos_iff {P : ℝ → Prop} :
    (∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), P x) ↔ ∀ᵐ θ : ℝ, P (Real.cos θ) := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  constructor
  · intro h
    have h1 : volume (Real.arccos '' {x | x ∈ Set.Ioo (-1 : ℝ) 1 ∧ ¬ P x}) = 0 := by
      refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (fun x hx => (Real.differentiableAt_arccos.2 ⟨hx.1.1.ne', hx.1.2.ne⟩).differentiableWithinAt) ?_
      refine measure_mono_null (fun x hx => ?_) h
      exact fun h2 => hx.2 (h2 hx.1)
    have h2 : ∀ᵐ θ : ℝ, θ ∈ Set.Ioo 0 Real.pi → P (Real.cos θ) := by
      refine measure_mono_null (fun θ hθ => ?_) h1
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hθ
      obtain ⟨hθ, hP⟩ := hθ
      exact ⟨Real.cos θ, ⟨image_cos_Ioo ▸ ⟨θ, hθ, rfl⟩, hP⟩, Real.arccos_cos hθ.1.le hθ.2.le⟩
    refine ae_of_periodic (fun θ => by rw [Real.cos_add_two_pi]) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    have h3 := ae_shift (ae_refl h2) (-(2 * Real.pi))
    filter_upwards [h2, h3, Measure.ae_ne volume Real.pi, Measure.ae_ne volume (2 * Real.pi)]
      with θ a1 a2 a3 a4 hθ
    rcases lt_or_gt_of_ne a3 with h4 | h4
    · exact a1 ⟨hθ.1, h4⟩
    · have := a2 ⟨by linarith [lt_of_le_of_ne hθ.2 a4], by linarith⟩
      rwa [show -(-(2 * Real.pi) + θ) = -(θ - 2 * Real.pi) by ring, Real.cos_neg,
        Real.cos_sub_two_pi] at this
  · intro h
    have h1 : volume (Real.cos '' {θ | ¬ P (Real.cos θ)}) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (Real.differentiable_cos.differentiableOn) h
    refine measure_mono_null (fun x hx => ?_) h1
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hx
    obtain ⟨hx, hP⟩ := hx
    have hc : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1.le hx.2.le
    exact ⟨Real.arccos x, by simpa only [Set.mem_ofPred_eq, hc] using hP, hc⟩

theorem ae_sin_ne_zero : ∀ᵐ θ : ℝ, Real.sin θ ≠ 0 := by
  have h : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), 1 - x ^ 2 ≠ 0 :=
    (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx => by
      nlinarith [hx.1, hx.2])
  filter_upwards [ae_cos_iff.1 h] with θ hθ h0
  apply hθ
  have := Real.sin_sq_add_cos_sq θ
  rw [h0] at this
  linarith

/-! ## Averages over half of the circle -/

theorem integral_two_pi {f : ℝ → ℝ} (hf : ∀ θ, f (2 * Real.pi - θ) = f θ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, f θ = 2 * ∫ θ in (0 : ℝ)..Real.pi, f θ := by
  have hp := Real.pi_pos
  by_cases h : IntervalIntegrable f volume 0 Real.pi
  · have h1 : IntervalIntegrable f volume Real.pi (2 * Real.pi) := by
      have h2 := (h.comp_sub_left (2 * Real.pi)).symm
      rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at h2
      exact h2.congr (fun θ _ => hf θ)
    rw [← intervalIntegral.integral_add_adjacent_intervals h h1]
    have h2 : ∫ θ in Real.pi..2 * Real.pi, f θ = ∫ θ in (0 : ℝ)..Real.pi, f θ := by
      have h3 := intervalIntegral.integral_comp_sub_left (a := Real.pi) (b := 2 * Real.pi) f
        (2 * Real.pi)
      simp only [hf] at h3
      rw [h3]
      congr 1 <;> ring
    rw [h2]
    ring
  · rw [intervalIntegral.integral_undef h, intervalIntegral.integral_undef, mul_zero]
    exact fun h1 => h (h1.mono_set (by
      rw [Set.uIcc_of_le hp.le, Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc_right (by linarith)))

theorem intervalIntegrable_two_pi {f : ℝ → ℝ} (hf : ∀ θ, f (2 * Real.pi - θ) = f θ) :
    IntervalIntegrable f volume 0 (2 * Real.pi) ↔ IntervalIntegrable f volume 0 Real.pi := by
  have hp := Real.pi_pos
  constructor
  · exact fun h1 => h1.mono_set (by
      rw [Set.uIcc_of_le hp.le, Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc_right (by linarith))
  · intro h
    have h2 := (h.comp_sub_left (2 * Real.pi)).symm
    rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at h2
    exact h.trans (h2.congr (fun θ _ => hf θ))

/-! ## The dictionary -/

/-- `ang h θ = π |sin θ| h(cos θ)`, the ratio of `h` to the arcsine density at `cos θ`. -/
def ang (h : ℝ → ℝ) (θ : ℝ) : ℝ := Real.pi * |Real.sin θ| * h (Real.cos θ)

theorem ang_periodic (h : ℝ → ℝ) : Function.Periodic (ang h) (2 * Real.pi) := fun θ => by
  simp only [ang, Real.sin_add_two_pi, Real.cos_add_two_pi]

theorem ang_neg (h : ℝ → ℝ) (θ : ℝ) : ang h (-θ) = ang h θ := by
  simp only [ang, Real.sin_neg, Real.cos_neg, abs_neg]

theorem arcsine_cos (θ : ℝ) : arcsine (Real.cos θ) = 1 / (Real.pi * |Real.sin θ|) := by
  rw [arcsine, ← Real.sin_sq, Real.sqrt_sq_eq_abs]

/-- `ang (g η) = g ∘ cos`, up to the zeros of the sine. -/
theorem ang_mul_arcsine (g : ℝ → ℝ) {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    ang (fun x => g x * arcsine x) θ = g (Real.cos θ) := by
  have h1 := abs_pos.2 hθ
  simp only [ang, arcsine_cos]
  field_simp

theorem ang_rho (r : ℝ → ℝ) : ∀ᵐ θ : ℝ, ang (rho r) θ = r (Real.cos θ) :=
  ae_sin_ne_zero.mono fun _ hθ => ang_mul_arcsine r hθ

/-- Comparisons of densities carry over. -/
theorem ae_ang_le {h h' : ℝ → ℝ} :
    (∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), h x ≤ h' x) ↔ ∀ᵐ θ : ℝ, ang h θ ≤ ang h' θ := by
  rw [ae_cos_iff]
  constructor
  · exact fun H => H.mono fun θ hθ => mul_le_mul_of_nonneg_left hθ (by positivity)
  · intro H
    filter_upwards [H, ae_sin_ne_zero] with θ h1 h2
    exact le_of_mul_le_mul_left h1 (mul_pos Real.pi_pos (abs_pos.2 h2))

theorem ang_lt_iff {h h' : ℝ → ℝ} {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    ang h θ < ang h' θ ↔ h (Real.cos θ) < h' (Real.cos θ) :=
  mul_lt_mul_iff_right₀ (mul_pos Real.pi_pos (abs_pos.2 hθ))

theorem ae_ang_eq {h h' : ℝ → ℝ} :
    (∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), h x = h' x) ↔ ∀ᵐ θ : ℝ, ang h θ = ang h' θ := by
  constructor
  · exact fun H => (ae_cos_iff.1 H).mono fun θ hθ => by rw [ang, ang, hθ]
  · intro H
    filter_upwards [ae_ang_le.2 (H.mono fun θ h => h.le), ae_ang_le.2 (H.mono fun θ h => h.ge)]
      with x h1 h2
    exact le_antisymm h1 h2

/-- A density `h` with `|h| ≤ C η` becomes a bounded function on the circle. -/
theorem isCirc_ang {h : ℝ → ℝ} (hi : IntervalIntegrable h volume (-1) 1) {C : ℝ}
    (hb : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), |h x| ≤ C * arcsine x) :
    IsCirc (ang h) C := by
  refine ⟨ang_periodic h, ?_, ?_⟩
  · have h1 : AEStronglyMeasurable h (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
      hi.1.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono Set.Ioo_subset_Ioc_self le_rfl)
    obtain ⟨g, hg, hgh⟩ := h1
    refine ⟨ang g, ?_, ae_ang_eq.1 hgh⟩
    have : Measurable (ang g) := by
      unfold ang
      exact (measurable_const.mul Real.continuous_sin.abs.measurable).mul
        (hg.measurable.comp Real.measurable_cos)
    exact this.stronglyMeasurable
  · filter_upwards [ae_cos_iff.1 hb, ae_sin_ne_zero] with θ h1 h2
    have h3 := abs_pos.2 h2
    rw [arcsine_cos] at h1
    rw [ang, abs_mul, abs_of_pos (mul_pos Real.pi_pos h3)]
    calc Real.pi * |Real.sin θ| * |h (Real.cos θ)|
        ≤ Real.pi * |Real.sin θ| * (C * (1 / (Real.pi * |Real.sin θ|))) := by gcongr
      _ = C := by field_simp

/-- Integrals against a density are averages over the circle. -/
theorem integral_mul_eq_cavg (g h : ℝ → ℝ) :
    ∫ t in (-1 : ℝ)..1, g t * h t = cavg fun θ => g (Real.cos θ) * ang h θ := by
  rw [cavg, integral_two_pi (fun θ => by
    simp only [ang, Real.cos_two_pi_sub, Real.sin_two_pi_sub, abs_neg])]
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo, ← image_cos_Ioo,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt)
      (Real.injOn_cos.mono Set.Ioo_subset_Icc_self), ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  have := Real.pi_pos
  simp only [smul_eq_mul, abs_neg, ang]
  field_simp

theorem integral_eq_cavg (h : ℝ → ℝ) : ∫ t in (-1 : ℝ)..1, h t = cavg (ang h) := by
  have := integral_mul_eq_cavg (fun _ => 1) h
  simpa only [one_mul] using this

theorem integrable_mul_iff (g h : ℝ → ℝ) :
    IntervalIntegrable (fun t => g t * h t) volume (-1) 1 ↔
      IntervalIntegrable (fun θ => g (Real.cos θ) * ang h θ) volume 0 (2 * Real.pi) := by
  rw [intervalIntegrable_two_pi (fun θ => by
    simp only [ang, Real.cos_two_pi_sub, Real.sin_two_pi_sub, abs_neg])]
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num),
    intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le, ← image_cos_Ioo,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt)
      (Real.injOn_cos.mono Set.Ioo_subset_Icc_self)]
  have h1 : (fun θ => g (Real.cos θ) * ang h θ) =
      fun θ => Real.pi * (|-Real.sin θ| • (g (Real.cos θ) * h (Real.cos θ))) := by
    ext θ
    simp only [smul_eq_mul, abs_neg, ang]
    ring
  rw [h1, IntegrableOn, IntegrableOn, integrable_const_mul_iff (isUnit_iff_ne_zero.2 Real.pi_ne_zero)]

/-! ## The potential -/

theorem lk_zero_eq (t : ℝ) : lk 0 t = Real.log |2 * Real.sin (t / 2)| := by
  rw [lk, show 2 * Real.cosh 0 - 2 * Real.cos t = (2 * Real.sin (t / 2)) ^ 2 by
    have h1 : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h2 := Real.cos_sq (t / 2)
      have h3 := Real.sin_sq_add_cos_sq (t / 2)
      rw [mul_div_cancel₀ t two_ne_zero] at h2
      linarith
    rw [h1, Real.cosh_zero]
    ring, Real.log_pow, Real.log_abs]
  push_cast
  ring

theorem log_cos_sub {φ θ : ℝ} (h : Real.cos φ ≠ Real.cos θ) :
    Real.log |Real.cos φ - Real.cos θ| = lk 0 (φ - θ) + lk 0 (φ + θ) - Real.log 2 := by
  have h1 : Real.cos φ - Real.cos θ =
      -2 * Real.sin ((φ + θ) / 2) * Real.sin ((φ - θ) / 2) := Real.cos_sub_cos φ θ
  have h2 : Real.sin ((φ + θ) / 2) ≠ 0 := fun h0 => h (sub_eq_zero.1 (by rw [h1, h0]; ring))
  have h3 : Real.sin ((φ - θ) / 2) ≠ 0 := fun h0 => h (sub_eq_zero.1 (by rw [h1, h0]; ring))
  rw [lk_zero_eq, lk_zero_eq, Real.log_abs, Real.log_abs, Real.log_abs, h1,
    Real.log_mul (mul_ne_zero (by norm_num) h2) h3, Real.log_mul (by norm_num) h2,
    Real.log_mul two_ne_zero h3, Real.log_mul two_ne_zero h2, Real.log_neg_eq_log]
  ring

variable {h : ℝ → ℝ} {C : ℝ}

theorem cpot_ang_neg (hm : IsCirc (ang h) C) (s φ : ℝ) :
    cavg (fun θ => lk s (φ + θ) * ang h θ) = cpot s (ang h) φ := by
  rw [cpot_eq hm, ← cavg_neg (f := fun θ => lk s (φ - θ) * ang h θ) (fun θ => by
    change lk s (φ - (θ + 2 * Real.pi)) * ang h (θ + 2 * Real.pi) = lk s (φ - θ) * ang h θ
    rw [ang_periodic, show φ - (θ + 2 * Real.pi) = φ - θ - 2 * Real.pi by ring,
      (lk_periodic s).sub_eq])]
  simp only [ang_neg, sub_neg_eq_add]

theorem lk_sub_integrable (hm : IsCirc (ang h) C) (φ a b : ℝ) :
    IntervalIntegrable (fun θ => lk 0 (φ - θ) * ang h θ) volume a b ∧
      IntervalIntegrable (fun θ => lk 0 (φ + θ) * ang h θ) volume a b := by
  constructor
  · refine hm.mul_integrable ?_
    have := (intervalIntegrable_lk 0 (φ - a) (φ - b)).comp_sub_left φ
    simpa only [sub_sub_cancel] using this
  · refine hm.mul_integrable ?_
    have := (intervalIntegrable_lk 0 (φ + a) (φ + b)).comp_add_left φ
    simpa only [add_sub_cancel_left] using this

/-- **The potential on the circle.** -/
theorem potential_cos (hm : IsCirc (ang h) C) (φ : ℝ) :
    potential h (Real.cos φ) = 2 * cpot 0 (ang h) φ - Real.log 2 * ∫ t in (-1 : ℝ)..1, h t := by
  have hne : ∀ᵐ θ : ℝ, Real.cos φ ≠ Real.cos θ := ae_cos_ne φ
  obtain ⟨h1, h2⟩ := lk_sub_integrable hm φ 0 (2 * Real.pi)
  rw [potential, integral_mul_eq_cavg (fun t => Real.log |Real.cos φ - t|) h, integral_eq_cavg h]
  have h3 : cavg (fun θ => Real.log |Real.cos φ - Real.cos θ| * ang h θ) =
      cavg fun θ => (lk 0 (φ - θ) * ang h θ + lk 0 (φ + θ) * ang h θ) - Real.log 2 * ang h θ :=
    cavg_congr_ae (hne.mono fun θ hθ => by rw [log_cos_sub hθ]; ring)
  rw [h3, cavg_sub (h1.add h2) ((hm.intervalIntegrable _ _).const_mul _), cavg_add h1 h2,
    cavg_const_mul, cpot_ang_neg hm, ← cpot_eq hm]
  ring

theorem potential_integrable (hm : IsCirc (ang h) C) (φ : ℝ) :
    IntervalIntegrable (fun t => Real.log |Real.cos φ - t| * h t) volume (-1) 1 := by
  rw [integrable_mul_iff (fun t => Real.log |Real.cos φ - t|) h]
  obtain ⟨h1, h2⟩ := lk_sub_integrable hm φ 0 (2 * Real.pi)
  refine ((h1.add h2).sub ((hm.intervalIntegrable _ _).const_mul (Real.log 2))).congr_ae ?_
  refine ae_restrict_of_ae ((ae_cos_ne φ).mono fun θ hθ => ?_)
  change lk 0 (φ - θ) * ang h θ + lk 0 (φ + θ) * ang h θ - Real.log 2 * ang h θ =
    Real.log |Real.cos φ - Real.cos θ| * ang h θ
  rw [log_cos_sub hθ]
  ring

/-- **The potential.** If `h` is integrable on `(-1, 1)` and `|h| ≤ C η` almost everywhere there for
some real `C`, then for every `x ∈ [-1, 1]` the function `log|x-t| h(t)` is integrable on `(-1, 1)`,
and `U^h` is continuous on `[-1, 1]`. -/
theorem potential_spec (h : ℝ → ℝ) (hi : IntervalIntegrable h volume (-1) 1) (c : ℝ)
    (hb : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), |h x| ≤ c * arcsine x) :
    (∀ x ∈ Set.Icc (-1 : ℝ) 1,
      IntervalIntegrable (fun t => Real.log |x - t| * h t) volume (-1) 1) ∧
      ContinuousOn (potential h) (Set.Icc (-1) 1) := by
  have hm := isCirc_ang hi hb
  constructor
  · intro x hx
    rw [← Real.cos_arccos hx.1 hx.2]
    exact potential_integrable hm _
  · have h1 : ContinuousOn (fun x => 2 * cpot 0 (ang h) (Real.arccos x) -
        Real.log 2 * ∫ t in (-1 : ℝ)..1, h t) (Set.Icc (-1) 1) :=
      (((continuous_cpot_zero hm).comp Real.continuous_arccos).const_mul 2
        |>.sub continuous_const).continuousOn
    refine h1.congr fun x hx => ?_
    change potential h x = 2 * cpot 0 (ang h) (Real.arccos x) - _
    rw [← potential_cos hm, Real.cos_arccos hx.1 hx.2]

/-- The image of `[-1, 1]` under the potential is an affine image of the range on the circle. -/
theorem image_potential (hm : IsCirc (ang h) C) :
    potential h '' Set.Icc (-1) 1 =
      (fun u => 2 * u - Real.log 2 * ∫ t in (-1 : ℝ)..1, h t) '' Set.range (cpot 0 (ang h)) := by
  ext v
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Real.arccos x, by rw [← potential_cos hm, Real.cos_arccos hx.1 hx.2]⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨Real.cos φ, ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩, potential_cos hm φ⟩

theorem osc_potential (hm : IsCirc (ang h) C) :
    sSup (potential h '' Set.Icc (-1) 1) - sInf (potential h '' Set.Icc (-1) 1) =
      2 * osc (ang h) := by
  have hmono : Monotone fun u => 2 * u - Real.log 2 * ∫ t in (-1 : ℝ)..1, h t :=
    fun a b hab => by simpa using hab
  have h1 := (hmono.map_isGreatest (isGreatest_pmax hm)).csSup_eq
  have h2 := (hmono.map_isLeast (isLeast_pmin hm)).csInf_eq
  rw [image_potential hm, h1, h2, osc]
  ring

/-- Points of `[-1, 1]` where the potential is maximal. -/
theorem isMax_potential_iff (hm : IsCirc (ang h) C) (θ : ℝ) :
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, potential h y ≤ potential h (Real.cos θ)) ↔
      ∀ φ, cpot 0 (ang h) φ ≤ cpot 0 (ang h) θ := by
  constructor
  · intro H φ
    have := H (Real.cos φ) ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩
    rw [potential_cos hm, potential_cos hm] at this
    linarith
  · intro H y hy
    rw [← Real.cos_arccos hy.1 hy.2, potential_cos hm, potential_cos hm]
    linarith [H (Real.arccos y)]

theorem isMin_potential_iff (hm : IsCirc (ang h) C) (θ : ℝ) :
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, potential h (Real.cos θ) ≤ potential h y) ↔
      ∀ φ, cpot 0 (ang h) θ ≤ cpot 0 (ang h) φ := by
  constructor
  · intro H φ
    have := H (Real.cos φ) ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩
    rw [potential_cos hm, potential_cos hm] at this
    linarith
  · intro H y hy
    rw [← Real.cos_arccos hy.1 hy.2, potential_cos hm, potential_cos hm]
    linarith [H (Real.arccos y)]

/-- Every even bounded function on the circle comes from a density. -/
theorem exists_ang {m : ℝ → ℝ} (hm : IsCirc m C) (he : ∀ᵐ θ : ℝ, m (-θ) = m θ) :
    ∃ h : ℝ → ℝ, IntervalIntegrable h volume (-1) 1 ∧
      (∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), |h x| ≤ C * arcsine x) ∧
      ∀ᵐ θ : ℝ, ang h θ = m θ := by
  set h : ℝ → ℝ := fun x => m (Real.arccos x) * arcsine x with hh
  have h0 : ∀ᵐ θ : ℝ, ang h θ = m θ := by
    refine ae_of_periodic (fun θ => by rw [ang_periodic, hm.periodic]) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [he, ae_sin_ne_zero] with θ h1 h2 hθ
    rw [hh, ang_mul_arcsine (fun x => m (Real.arccos x)) h2]
    rcases le_or_gt θ Real.pi with h3 | h3
    · rw [Real.arccos_cos hθ.1.le h3]
    · rw [← Real.cos_two_pi_sub, Real.arccos_cos (by linarith [hθ.2]) (by linarith),
        show 2 * Real.pi - θ = -θ + 2 * Real.pi by ring, hm.periodic, h1]
  refine ⟨h, ?_, ?_, h0⟩
  · have h1 := (integrable_mul_iff (fun _ => 1) h).2 (by
      simp only [one_mul]
      exact (hm.intervalIntegrable _ _).congr_ae (ae_restrict_of_ae (h0.mono fun θ h => h.symm)))
    simpa only [one_mul] using h1
  · rw [ae_cos_iff]
    filter_upwards [h0, hm.bdd, ae_sin_ne_zero] with θ h1 h2 h3
    have h4 := abs_pos.2 h3
    rw [← h1, ang, abs_mul, abs_of_pos (mul_pos Real.pi_pos h4)] at h2
    rw [arcsine_cos, mul_one_div, le_div_iff₀ (mul_pos Real.pi_pos h4)]
    linarith

end ExponentialWindow
