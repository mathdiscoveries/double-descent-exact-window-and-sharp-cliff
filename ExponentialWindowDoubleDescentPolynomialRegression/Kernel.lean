/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.ArcsinePotential
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The logarithmic kernel on the circle

In the angle `x = cos θ` a density on `[-1, 1]` becomes a bounded function on the circle, and its
potential becomes a convolution with `lk 0 t = log|2 sin(t/2)|`. The kernels `lk s` are the values of
the same potential off the circle. For `s ≥ 0` their averages are `s/2`, which gives the bound `abs_cpot_zero_sub_le` for the
difference of a potential at two points.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-- The average over the circle, in the angle. -/
def cavg (f : ℝ → ℝ) : ℝ := (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, f θ

/-- The kernel `(1/2) log(2 cosh s - 2 cos t)`. For `s = 0` it is `log|2 sin(t/2)|`. -/
def lk (s t : ℝ) : ℝ := Real.log (2 * Real.cosh s - 2 * Real.cos t) / 2

theorem lk_periodic (s : ℝ) : Function.Periodic (lk s) (2 * Real.pi) := fun t => by
  simp only [lk, Real.cos_add_two_pi]

theorem lk_neg (s t : ℝ) : lk s (-t) = lk s t := by simp only [lk, Real.cos_neg]

theorem lk_abs (s t : ℝ) : lk |s| t = lk s t := by simp only [lk, Real.cosh_abs]

theorem measurable_lk (s : ℝ) : Measurable (lk s) := by
  unfold lk
  fun_prop

theorem kernel_nonneg (s t : ℝ) : 0 ≤ 2 * Real.cosh s - 2 * Real.cos t := by
  linarith [Real.one_le_cosh s, Real.cos_le_one t]

theorem kernel_pos {s : ℝ} (hs : s ≠ 0) (t : ℝ) : 0 < 2 * Real.cosh s - 2 * Real.cos t := by
  linarith [Real.one_lt_cosh.2 hs, Real.cos_le_one t]

theorem norm_circle_sub_sq (s t : ℝ) :
    ‖circleMap 0 1 t - (Real.exp (-s) : ℂ)‖ ^ 2 =
      Real.exp (-s) * (2 * Real.cosh s - 2 * Real.cos t) := by
  have hz : circleMap 0 1 t = ⟨Real.cos t, Real.sin t⟩ := by
    apply Complex.ext <;> simp [circleMap, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have h1 := Real.sin_sq_add_cos_sq t
  have h2 : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
  rw [hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Real.cosh_eq]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination h1 - h2

theorem log_norm_circle_sub (s t : ℝ) (h : s ≠ 0 ∨ Real.cos t ≠ 1) :
    Real.log ‖circleMap 0 1 t - (Real.exp (-s) : ℂ)‖ = lk s t - s / 2 := by
  have hpos : 0 < 2 * Real.cosh s - 2 * Real.cos t := by
    rcases h with h | h
    · exact kernel_pos h t
    · have := lt_of_le_of_ne (Real.cos_le_one t) h
      linarith [Real.one_le_cosh s]
  have h2 := congrArg Real.log (norm_circle_sub_sq s t)
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp] at h2
  rw [lk]
  rw [Nat.cast_ofNat] at h2
  linarith

theorem countable_cos_eq (φ : ℝ) : {θ : ℝ | Real.cos θ = Real.cos φ}.Countable := by
  have : {θ : ℝ | Real.cos θ = Real.cos φ} ⊆
      (Set.range fun k : ℤ => 2 * k * Real.pi + φ) ∪ Set.range fun k : ℤ => 2 * k * Real.pi - φ := by
    intro θ hθ
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 (Eq.symm hθ)
    · exact Or.inl ⟨k, hk.symm⟩
    · exact Or.inr ⟨k, hk.symm⟩
  exact ((Set.countable_range _).union (Set.countable_range _)).mono this

theorem ae_cos_ne_one : ∀ᵐ t : ℝ, Real.cos t ≠ 1 := by
  have h := (countable_cos_eq 0).measure_zero volume
  rw [Real.cos_zero] at h
  exact measure_eq_zero_iff_ae_notMem.1 h

theorem intervalIntegrable_lk (s a b : ℝ) : IntervalIntegrable (lk s) volume a b := by
  have h0 : IntervalIntegrable (lk s) volume 0 (0 + 2 * Real.pi) := by
    rw [zero_add]
    have h : IntervalIntegrable (fun θ => Real.log ‖circleMap 0 1 θ - (Real.exp (-s) : ℂ)‖) volume 0
        (2 * Real.pi) :=
      MeromorphicOn.circleIntegrable_log_norm (f := fun z => z - (Real.exp (-s) : ℂ)) (c := 0)
        (R := 1) fun _ _ => by fun_prop
    refine (h.add (intervalIntegrable_const (c := s / 2))).congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_cos_ne_one] with t ht
    rw [log_norm_circle_sub s t (Or.inr ht)]
    ring
  exact (lk_periodic s).intervalIntegrable (by positivity) h0 a b

theorem integral_lk {s : ℝ} (hs : 0 ≤ s) :
    ∫ t in (0 : ℝ)..2 * Real.pi, lk s t = Real.pi * s := by
  have h := circleAverage_log_norm_sub_const_eq_posLog (a := (Real.exp (-s) : ℂ))
  have hn : ‖(Real.exp (-s) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (by linarith)
  rw [Real.circleAverage_def, smul_eq_mul,
    (Real.posLog_eq_zero_iff _).2 (by rwa [abs_of_nonneg (norm_nonneg _)])] at h
  have h1 := (mul_eq_zero.1 h).resolve_left (by positivity)
  rw [intervalIntegral.integral_congr_ae (g := fun t => lk s t - s / 2)
    (ae_cos_ne_one.mono fun t ht _ => log_norm_circle_sub s t (Or.inr ht)),
    intervalIntegral.integral_sub (intervalIntegrable_lk s _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith

theorem lk_mono {s s' : ℝ} (h0 : 0 ≤ s) (h : s ≤ s') {t : ℝ} (ht : Real.cos t ≠ 1) :
    lk s t ≤ lk s' t := by
  have h1 : Real.cosh s ≤ Real.cosh s' :=
    Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg h0, abs_of_nonneg (h0.trans h)])
  have h2 := lt_of_le_of_ne (Real.cos_le_one t) ht
  have h3 := Real.one_le_cosh s
  unfold lk
  have := Real.log_le_log (by linarith : 0 < 2 * Real.cosh s - 2 * Real.cos t)
    (by linarith : 2 * Real.cosh s - 2 * Real.cos t ≤ 2 * Real.cosh s' - 2 * Real.cos t)
  linarith

/-! ## Averages of periodic functions -/

theorem cavg_const (c : ℝ) : cavg (fun _ => c) = c := by
  have := Real.pi_pos
  simp only [cavg, intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

theorem cavg_lk {s : ℝ} (hs : 0 ≤ s) : cavg (lk s) = s / 2 := by
  have := Real.pi_pos
  rw [cavg, integral_lk hs]
  field_simp

theorem cavg_shift {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) (a : ℝ) :
    cavg (fun t => f (a + t)) = cavg f := by
  rw [cavg, cavg, intervalIntegral.integral_comp_add_left (fun x => f x), add_zero]
  have := hf.intervalIntegral_add_eq a 0
  rw [zero_add] at this
  rw [this]

theorem cavg_neg {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) :
    cavg (fun t => f (-t)) = cavg f := by
  rw [cavg, cavg, intervalIntegral.integral_comp_neg (fun x => f x), neg_zero]
  have := hf.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  rw [zero_add, neg_add_cancel] at this
  rw [this]

theorem cavg_add {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 (2 * Real.pi))
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) :
    cavg (fun t => f t + g t) = cavg f + cavg g := by
  rw [cavg, intervalIntegral.integral_add hf hg, mul_add]; rfl

theorem cavg_sub {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 (2 * Real.pi))
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) :
    cavg (fun t => f t - g t) = cavg f - cavg g := by
  rw [cavg, intervalIntegral.integral_sub hf hg, mul_sub]; rfl

theorem cavg_const_mul (c : ℝ) (f : ℝ → ℝ) : cavg (fun t => c * f t) = c * cavg f := by
  rw [cavg, intervalIntegral.integral_const_mul, cavg]; ring

theorem cavg_congr_ae {f g : ℝ → ℝ} (h : ∀ᵐ t : ℝ, f t = g t) : cavg f = cavg g := by
  rw [cavg, cavg, intervalIntegral.integral_congr_ae (h.mono fun t ht _ => ht)]

theorem cavg_mono_ae {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 (2 * Real.pi))
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) (h : ∀ᵐ t : ℝ, f t ≤ g t) :
    cavg f ≤ cavg g := by
  have := Real.pi_pos
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_ae (by positivity) hf hg h)
    (by positivity)

theorem abs_cavg_le (f : ℝ → ℝ) : |cavg f| ≤ cavg fun t => |f t| := by
  have := Real.pi_pos
  rw [cavg, cavg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.abs_integral_le_integral_abs (by positivity)) (by positivity)

/-! ## Bounded functions on the circle -/

/-- `m` is a measurable function on the circle, written as a `2π`-periodic function of the angle,
with `|m| ≤ B` almost everywhere. -/
structure IsCirc (m : ℝ → ℝ) (B : ℝ) : Prop where
  /-- `m` has the period `2π`. -/
  periodic : Function.Periodic m (2 * Real.pi)
  /-- `m` is measurable up to a null set. -/
  aesm : AEStronglyMeasurable m volume
  /-- `|m| ≤ B` almost everywhere. -/
  bdd : ∀ᵐ θ : ℝ, |m θ| ≤ B

theorem ae_shift {P : ℝ → Prop} (h : ∀ᵐ θ : ℝ, P θ) (a : ℝ) : ∀ᵐ t : ℝ, P (a + t) :=
  (measurePreserving_add_left volume a).quasiMeasurePreserving.ae h

theorem ae_refl {P : ℝ → Prop} (h : ∀ᵐ θ : ℝ, P θ) : ∀ᵐ t : ℝ, P (-t) :=
  (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h

namespace IsCirc

variable {m m' : ℝ → ℝ} {B B' : ℝ}

theorem bound_nonneg (h : IsCirc m B) : 0 ≤ B := by
  obtain ⟨θ, hθ⟩ := h.bdd.exists
  exact (abs_nonneg _).trans hθ

theorem shift (h : IsCirc m B) (a : ℝ) : IsCirc (fun t => m (a + t)) B := by
  refine ⟨fun t => ?_, ?_, ae_shift h.bdd a⟩
  · rw [← add_assoc, h.periodic]
  · exact h.aesm.comp_quasiMeasurePreserving
      (measurePreserving_add_left volume a).quasiMeasurePreserving

theorem const (c : ℝ) : IsCirc (fun _ => c) |c| :=
  ⟨fun _ => rfl, aestronglyMeasurable_const, Eventually.of_forall fun _ => le_rfl⟩

theorem sub (h : IsCirc m B) (h' : IsCirc m' B') : IsCirc (fun t => m t - m' t) (B + B') := by
  refine ⟨fun t => ?_, h.aesm.sub h'.aesm, ?_⟩
  · simp only [h.periodic t, h'.periodic t]
  · filter_upwards [h.bdd, h'.bdd] with t h1 h2
    exact (abs_sub _ _).trans (add_le_add h1 h2)

theorem add (h : IsCirc m B) (h' : IsCirc m' B') : IsCirc (fun t => m t + m' t) (B + B') := by
  refine ⟨fun t => ?_, h.aesm.add h'.aesm, ?_⟩
  · simp only [h.periodic t, h'.periodic t]
  · filter_upwards [h.bdd, h'.bdd] with t h1 h2
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

theorem const_mul (h : IsCirc m B) (c : ℝ) : IsCirc (fun t => c * m t) (|c| * B) := by
  refine ⟨fun t => ?_, h.aesm.const_mul c, ?_⟩
  · simp only [h.periodic t]
  · filter_upwards [h.bdd] with t h1
    rw [abs_mul]
    gcongr

theorem mono (h : IsCirc m B) (hB : B ≤ B') : IsCirc m B' :=
  ⟨h.periodic, h.aesm, h.bdd.mono fun _ ht => ht.trans hB⟩

theorem mul_integrable (h : IsCirc m B) {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) : IntervalIntegrable (fun t => f t * m t) volume a b := by
  rw [intervalIntegrable_iff] at hf ⊢
  exact hf.mul_bdd (c := B) h.aesm.restrict (ae_restrict_of_ae (by simpa using h.bdd))

theorem intervalIntegrable (h : IsCirc m B) (a b : ℝ) : IntervalIntegrable m volume a b := by
  simpa using h.mul_integrable (intervalIntegrable_const (c := (1 : ℝ)) (a := a) (b := b))

end IsCirc

/-- A product with `|m| ≤ B` has an average of at most `B` times that of the other factor. -/
theorem abs_cavg_mul_le {f m : ℝ → ℝ} {B : ℝ} (hm : IsCirc m B)
    (hf : IntervalIntegrable f volume 0 (2 * Real.pi)) :
    |cavg fun t => f t * m t| ≤ B * cavg fun t => |f t| := by
  refine (abs_cavg_le _).trans ?_
  rw [← cavg_const_mul]
  refine cavg_mono_ae (hm.mul_integrable hf).abs (hf.abs.const_mul B) ?_
  filter_upwards [hm.bdd] with t ht
  rw [abs_mul, mul_comm]
  gcongr

/-! ## Potentials on the circle -/

/-- The potential `cavg_t (lk s t) m(φ + t)` of a function `m` on the circle, at the point with the
angle `φ` and the height `s`. -/
def cpot (s : ℝ) (m : ℝ → ℝ) (φ : ℝ) : ℝ := cavg fun t => lk s t * m (φ + t)

section
variable {m m' : ℝ → ℝ} {B B' : ℝ}

theorem cpot_integrable (hm : IsCirc m B) (s φ a b : ℝ) :
    IntervalIntegrable (fun t => lk s t * m (φ + t)) volume a b :=
  (hm.shift φ).mul_integrable (intervalIntegrable_lk s a b)

/-- The potential as a convolution. -/
theorem cpot_eq (hm : IsCirc m B) (s φ : ℝ) : cpot s m φ = cavg fun θ => lk s (φ - θ) * m θ := by
  have h := cavg_shift (f := fun θ => lk s (φ - θ) * m θ) (fun θ => by
    simp only [hm.periodic θ]
    rw [show φ - (θ + 2 * Real.pi) = φ - θ - 2 * Real.pi by ring, (lk_periodic s).sub_eq]) φ
  rw [← h, cpot]
  congr 1
  ext t
  rw [sub_add_cancel_left, lk_neg]

theorem cpot_periodic (hm : IsCirc m B) (s : ℝ) :
    Function.Periodic (cpot s m) (2 * Real.pi) := fun φ => by
  unfold cpot
  congr 1
  ext t
  rw [add_right_comm, hm.periodic]

theorem cpot_shift (s a φ : ℝ) : cpot s (fun t => m (a + t)) φ = cpot s m (a + φ) := by
  simp only [cpot, add_assoc]

theorem cpot_sub (hm : IsCirc m B) (hm' : IsCirc m' B') (s φ : ℝ) :
    cpot s (fun t => m t - m' t) φ = cpot s m φ - cpot s m' φ := by
  rw [cpot, cpot, cpot, ← cavg_sub (cpot_integrable hm s φ _ _) (cpot_integrable hm' s φ _ _)]
  congr 1
  ext t
  ring

theorem cpot_add (hm : IsCirc m B) (hm' : IsCirc m' B') (s φ : ℝ) :
    cpot s (fun t => m t + m' t) φ = cpot s m φ + cpot s m' φ := by
  rw [cpot, cpot, cpot, ← cavg_add (cpot_integrable hm s φ _ _) (cpot_integrable hm' s φ _ _)]
  congr 1
  ext t
  ring

theorem cpot_const_mul (c s φ : ℝ) :
    cpot s (fun t => c * m t) φ = c * cpot s m φ := by
  rw [cpot, cpot, ← cavg_const_mul]
  congr 1
  ext t
  ring

theorem cpot_const {s : ℝ} (hs : 0 ≤ s) (c φ : ℝ) : cpot s (fun _ => c) φ = c * (s / 2) := by
  rw [cpot, ← cavg_lk hs, ← cavg_const_mul]
  congr 1
  ext t
  ring

theorem cpot_congr_ae (h : ∀ᵐ θ : ℝ, m θ = m' θ) (s φ : ℝ) : cpot s m φ = cpot s m' φ :=
  cavg_congr_ae ((ae_shift h φ).mono fun t ht => by simp only [ht])

/-- Off the circle the potential differs by at most `B s/2`. -/
theorem abs_cpot_sub_le (hm : IsCirc m B) {s : ℝ} (hs : 0 ≤ s) (φ : ℝ) :
    |cpot s m φ - cpot 0 m φ| ≤ B * (s / 2) := by
  have hi : IntervalIntegrable (fun t => lk s t - lk 0 t) volume 0 (2 * Real.pi) :=
    (intervalIntegrable_lk s _ _).sub (intervalIntegrable_lk 0 _ _)
  rw [cpot, cpot, ← cavg_sub (cpot_integrable hm s φ _ _) (cpot_integrable hm 0 φ _ _)]
  have h := abs_cavg_mul_le (hm.shift φ) hi
  simp only [sub_mul] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [cavg_congr_ae (g := fun t => lk s t - lk 0 t) (ae_cos_ne_one.mono fun t ht =>
    abs_of_nonneg (sub_nonneg.2 (lk_mono le_rfl hs ht))),
    cavg_sub (intervalIntegrable_lk s _ _) (intervalIntegrable_lk 0 _ _), cavg_lk hs,
    cavg_lk le_rfl]
  ring

/-- `lk s` is Lipschitz with the constant `1/(2s)`. -/
theorem abs_lk_sub_le {s : ℝ} (hs : 0 < s) (t t' : ℝ) :
    |lk s t - lk s t'| ≤ 1 / (2 * s) * |t - t'| := by
  have hd : ∀ u : ℝ, HasDerivAt (lk s)
      (2 * Real.sin u / (2 * Real.cosh s - 2 * Real.cos u) / 2) u := fun u => by
    have h := ((Real.hasDerivAt_cos u).const_mul 2).const_sub (2 * Real.cosh s)
    have := (h.log (kernel_pos hs.ne' u).ne').div_const 2
    rw [show -(2 * -Real.sin u) = 2 * Real.sin u by ring] at this
    exact this
  have hb : ∀ u : ℝ, ‖2 * Real.sin u / (2 * Real.cosh s - 2 * Real.cos u) / 2‖ ≤ 1 / (2 * s) := by
    intro u
    have h1 : 0 < 2 * Real.cosh s - 2 * Real.cos u := kernel_pos hs.ne' u
    have e1 : Real.cosh s = 1 + 2 * Real.sinh (s / 2) ^ 2 := by
      have := Real.cosh_two_mul (s / 2)
      have h3 := Real.cosh_sq (s / 2)
      rw [mul_div_cancel₀ s two_ne_zero] at this
      rw [this, h3]; ring
    have e2 : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
      have := Real.cos_two_mul (u / 2)
      have h3 := Real.sin_sq_add_cos_sq (u / 2)
      rw [mul_div_cancel₀ u two_ne_zero] at this
      rw [this]; linear_combination 2 * h3
    have e3 : |Real.sin u| ≤ 2 * |Real.sin (u / 2)| := by
      have := Real.sin_two_mul (u / 2)
      rw [mul_div_cancel₀ u two_ne_zero] at this
      rw [this, abs_mul, abs_mul, abs_two]
      have := Real.abs_cos_le_one (u / 2)
      nlinarith [abs_nonneg (Real.sin (u / 2))]
    have e4 : s / 2 ≤ Real.sinh (s / 2) := Real.self_le_sinh_iff.2 (by linarith)
    rw [Real.norm_eq_abs, abs_div, abs_div, abs_mul, abs_two, abs_of_pos h1, div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 := abs_nonneg (Real.sin (u / 2))
    have h6 := sq_abs (Real.sin (u / 2))
    nlinarith [sq_nonneg (Real.sinh (s / 2) - |Real.sin (u / 2)|), mul_le_mul_of_nonneg_right e4 h5,
      mul_le_mul_of_nonneg_right e3 hs.le]
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := lk s)
    (s := Set.univ) (fun u _ => (hd u).hasDerivWithinAt) (fun u _ => hb u) convex_univ
    (Set.mem_univ t') (Set.mem_univ t)
  simpa using this

/-- The potential on the circle is Hölder continuous with the exponent `1/2`. -/
theorem abs_cpot_zero_sub_le (hm : IsCirc m B) (φ φ' : ℝ) :
    |cpot 0 m φ - cpot 0 m φ'| ≤ 2 * B * √|φ - φ'| := by
  have hB := hm.bound_nonneg
  rcases eq_or_ne φ φ' with h | h
  · subst h
    simp
  set δ := |φ - φ'| with hδ
  have hδ0 : 0 < δ := abs_pos.2 (sub_ne_zero.2 h)
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ0
  have h1 := abs_cpot_sub_le hm hs.le φ
  have h2 := abs_cpot_sub_le hm hs.le φ'
  have h3 : |cpot (√δ) m φ - cpot (√δ) m φ'| ≤ B * (√δ / 2) := by
    have e1 : ∀ c, IntervalIntegrable (fun θ => lk (√δ) (c - θ)) volume 0 (2 * Real.pi) := fun c => by
      have := (intervalIntegrable_lk (√δ) c (c - 2 * Real.pi)).comp_sub_left c
      simpa using this
    rw [cpot_eq hm, cpot_eq hm, ← cavg_sub (hm.mul_integrable (e1 φ)) (hm.mul_integrable (e1 φ'))]
    have h := abs_cavg_mul_le hm ((e1 φ).sub (e1 φ'))
    simp only [sub_mul] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hB)
    rw [← cavg_const (√δ / 2)]
    refine cavg_mono_ae ((e1 φ).sub (e1 φ')).abs intervalIntegrable_const
      (Eventually.of_forall fun θ => ?_)
    refine (abs_lk_sub_le hs _ _).trans ?_
    rw [sub_sub_sub_cancel_right, ← hδ]
    have := Real.mul_self_sqrt hδ0.le
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have := abs_le.1 h1
  have := abs_le.1 h2
  have := abs_le.1 h3
  rw [abs_le]
  constructor <;> nlinarith

theorem continuous_cpot_zero (hm : IsCirc m B) : Continuous (cpot 0 m) := by
  refine continuous_iff_continuousAt.2 fun φ => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun φ' => abs_cpot_zero_sub_le hm φ' φ) ?_
  have : Continuous fun φ' : ℝ => 2 * B * √|φ' - φ| := by fun_prop
  simpa using this.tendsto φ

/-- The bound `B` of `|m|` bounds the size of the potential of `m`. -/
theorem abs_cpot_zero_le (hm : IsCirc m B) (φ : ℝ) :
    |cpot 0 m φ| ≤ B * cavg fun t => |lk 0 t| :=
  abs_cavg_mul_le (hm.shift φ) (intervalIntegrable_lk 0 _ _)

end

end ExponentialWindow
