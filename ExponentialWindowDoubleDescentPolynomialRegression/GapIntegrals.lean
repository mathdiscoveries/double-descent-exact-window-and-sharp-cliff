/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Transfer
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Integrals for two symmetric intervals

For `0 ≤ a < 1` the equilibrium density of `{a ≤ |x| ≤ 1}` is `t η(t)/√(t² - a²)` at `t = |x| > a`.
This file has its potential, by the substitution `t² = (1+a²)/2 + ((1-a²)/2) cos θ`, and the integral
that Section 2 of the written proof uses for formula (2.1).
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-! ## The substitution -/

/-- `t(θ) = √((1+a²)/2 + ((1-a²)/2) cos θ)`, which runs from `1` down to `a` for `0 ≤ θ ≤ π`. -/
def gapSub (a θ : ℝ) : ℝ := √((1 + a ^ 2) / 2 + (1 - a ^ 2) / 2 * Real.cos θ)

/-- The ratio of the equilibrium density of `{b ≤ |x| ≤ 1}` to the arcsine density, at `t > 0`. -/
def gapRatio (t b : ℝ) : ℝ := if b < t then t / √(t ^ 2 - b ^ 2) else 0

theorem gapRatio_nonneg {t : ℝ} (ht : 0 ≤ t) (b : ℝ) : 0 ≤ gapRatio t b := by
  rw [gapRatio]
  split_ifs <;> positivity

theorem gapSub_sq (a θ : ℝ) :
    gapSub a θ ^ 2 = (1 + a ^ 2) / 2 + (1 - a ^ 2) / 2 * Real.cos θ := by
  refine Real.sq_sqrt ?_
  nlinarith [Real.neg_one_le_cos θ, Real.cos_le_one θ, sq_nonneg a]

theorem gapSub_mem {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    gapSub a θ ∈ Set.Ioo a 1 := by
  have hs := gapSub_sq a θ
  have hn : 0 ≤ gapSub a θ := Real.sqrt_nonneg _
  have hc1 : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1
  have hc2 : -1 < Real.cos θ := by
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2
  have ha : 0 < 1 - a ^ 2 := by nlinarith
  constructor
  · refine lt_of_pow_lt_pow_left₀ 2 hn ?_
    nlinarith
  · refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
    nlinarith

theorem image_gapSub {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) :
    gapSub a '' Set.Ioo 0 Real.pi = Set.Ioo a 1 := by
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun θ hθ => gapSub_mem h0 h1 hθ) fun t ht => ?_
  have ha : 0 < 1 - a ^ 2 := by nlinarith
  set c := (2 * t ^ 2 - 1 - a ^ 2) / (1 - a ^ 2) with hc
  have h2 : (1 - a ^ 2) * c = 2 * t ^ 2 - 1 - a ^ 2 := mul_div_cancel₀ _ ha.ne'
  have ht0 : 0 < t := h0.trans_lt ht.1
  have hc1 : -1 < c := by
    rw [hc, lt_div_iff₀ ha]
    nlinarith [ht.1]
  have hc2 : c < 1 := by
    rw [hc, div_lt_one ha]
    nlinarith [ht.2]
  refine ⟨Real.arccos c, ⟨Real.arccos_pos.2 hc2, ?_⟩, ?_⟩
  · refine lt_of_le_of_ne (Real.arccos_le_pi _) fun h => ?_
    rw [Real.arccos_eq_pi] at h
    linarith
  · rw [gapSub, Real.cos_arccos hc1.le hc2.le,
      show (1 + a ^ 2) / 2 + (1 - a ^ 2) / 2 * c = t ^ 2 by linarith, Real.sqrt_sq ht0.le]

theorem injOn_gapSub {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) :
    Set.InjOn (gapSub a) (Set.Ioo 0 Real.pi) := by
  intro θ hθ θ' hθ' h
  have h2 := congrArg (· ^ 2) h
  simp only [gapSub_sq] at h2
  have ha : 0 < 1 - a ^ 2 := by nlinarith
  refine Real.injOn_cos (Set.Ioo_subset_Icc_self hθ) (Set.Ioo_subset_Icc_self hθ') ?_
  have h3 : (1 - a ^ 2) / 2 * Real.cos θ = (1 - a ^ 2) / 2 * Real.cos θ' := by linarith
  exact mul_left_cancel₀ (by positivity) h3

/-- The substitution formula. -/
theorem integral_gapRatio {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) (f : ℝ → ℝ) :
    ∫ t in Set.Ioo (0 : ℝ) 1, f t * (gapRatio t a * arcsine t) =
      1 / (2 * Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f (gapSub a θ) := by
  have ha : 0 < 1 - a ^ 2 := by nlinarith
  have hd : ∀ θ ∈ Set.Ioo 0 Real.pi, HasDerivWithinAt (gapSub a)
      ((1 - a ^ 2) / 2 * (-Real.sin θ) / (2 * gapSub a θ)) (Set.Ioo 0 Real.pi) θ := fun θ hθ => by
    have h2 : 0 < gapSub a θ := h0.trans_lt (gapSub_mem h0 h1 hθ).1
    have h3 : (1 + a ^ 2) / 2 + (1 - a ^ 2) / 2 * Real.cos θ ≠ 0 := by
      rw [← gapSub_sq a]
      positivity
    exact ((((Real.hasDerivAt_cos θ).const_mul _).const_add _).sqrt h3).hasDerivWithinAt
  have h2 : ∫ t in Set.Ioo (0 : ℝ) 1, f t * (gapRatio t a * arcsine t) =
      ∫ t in Set.Ioo a 1, f t * (gapRatio t a * arcsine t) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
      (f := fun t => f t * (gapRatio t a * arcsine t)) (s := Set.Ioo a 1) measurableSet_Ioo
      (Set.Ioo_subset_Ioo_left h0) fun t ht => ?_
    have h3 : ¬ a < t := fun h => ht.2 ⟨h, ht.1.2⟩
    rw [gapRatio, ite_eq_right h3, zero_mul, mul_zero]
  rw [h2, intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
    ← image_gapSub h0 h1, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd
      (injOn_gapSub h0 h1), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hm := gapSub_mem h0 h1 hθ
  have h3 : 0 < gapSub a θ := h0.trans_lt hm.1
  have hq := gapSub_sq a θ
  have hr : √(gapSub a θ ^ 2 - a ^ 2) * √(1 - gapSub a θ ^ 2) = (1 - a ^ 2) / 2 * Real.sin θ := by
    rw [← Real.sqrt_mul (by nlinarith [hm.1])]
    have h5 : (gapSub a θ ^ 2 - a ^ 2) * (1 - gapSub a θ ^ 2) =
        ((1 - a ^ 2) / 2 * Real.sin θ) ^ 2 := by
      rw [hq, mul_pow, Real.sin_sq]
      ring
    rw [h5, Real.sqrt_sq (by positivity)]
  have hr1 : 0 < √(gapSub a θ ^ 2 - a ^ 2) := Real.sqrt_pos.2 (by nlinarith [hm.1])
  have hr2 : 0 < √(1 - gapSub a θ ^ 2) := Real.sqrt_pos.2 (by nlinarith [hm.2])
  have hp := Real.pi_pos
  simp only [smul_eq_mul]
  rw [gapRatio, ite_eq_left hm.1, arcsine, abs_div, abs_mul, abs_neg, abs_of_pos hs,
    abs_of_pos (show 0 < 2 * gapSub a θ by positivity), abs_of_pos (show 0 < (1 - a ^ 2) / 2 by positivity),
    ← hr]
  field_simp

/-! ## The potential -/

/-- `(1/π) ∫_0^π log(cosh s - cos θ) dθ = s - log 2`. -/
theorem integral_log_cosh_sub {s : ℝ} (hs : 0 < s) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.log |Real.cosh s - Real.cos θ| = Real.pi * (s - Real.log 2) := by
  have h1 : ∀ θ, Real.log |Real.cosh s - Real.cos θ| = 2 * lk s θ - Real.log 2 := fun θ => by
    have h2 := kernel_pos hs.ne' θ
    rw [lk, abs_of_pos (by linarith), show 2 * Real.cosh s - 2 * Real.cos θ =
      2 * (Real.cosh s - Real.cos θ) by ring, Real.log_mul two_ne_zero (by linarith)]
    ring
  have h3 := integral_two_pi (f := lk s) (fun θ => by simp only [lk, Real.cos_two_pi_sub])
  rw [integral_lk hs.le] at h3
  simp only [h1]
  rw [intervalIntegral.integral_sub ((intervalIntegrable_lk _ _ _).const_mul _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul]
  linarith

/-- `g_a(x)`, the Green function of `{a ≤ |t| ≤ 1}` at a real `x ∈ [-1, 1]`. -/
def gapGreen (a x : ℝ) : ℝ :=
  Real.arcosh (max 1 ((1 + a ^ 2 - 2 * x ^ 2) / (1 - a ^ 2))) / 2

theorem gapGreen_nonneg (a x : ℝ) : 0 ≤ gapGreen a x :=
  div_nonneg (Real.arcosh_nonneg (le_max_left _ _)) zero_le_two

theorem gapGreen_eq_zero {a x : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) (hx : a ≤ |x|) : gapGreen a x = 0 := by
  have ha : 0 < 1 - a ^ 2 := by nlinarith
  have h2 : a ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ h0 hx 2
  rw [gapGreen, max_eq_left ((div_le_one ha).2 (by linarith)), Real.arcosh_zero, zero_div]

theorem gapGreen_zero {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) : gapGreen a 0 = Real.artanh a := by
  have ha : 0 < 1 - a ^ 2 := by nlinarith
  have h2 : 1 ≤ (1 + a ^ 2 - 2 * 0 ^ 2) / (1 - a ^ 2) := (one_le_div ha).2 (by nlinarith [sq_nonneg a])
  have h3 : (1 + a ^ 2 - 2 * 0 ^ 2) / (1 - a ^ 2) = Real.cosh (2 * Real.artanh a) := by
    have hm : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, h1⟩
    rw [Real.cosh_two_mul, Real.cosh_artanh hm, Real.sinh_artanh hm, div_pow, div_pow,
      Real.sq_sqrt ha.le]
    field_simp
    ring
  rw [gapGreen, max_eq_right h2, h3, Real.arcosh_cosh (by
    have := Real.artanh_nonneg h0
    linarith)]
  ring

theorem gapGreen_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) (x : ℝ) : gapGreen a x ≤ Real.artanh a := by
  have ha : 0 < 1 - a ^ 2 := by nlinarith
  rw [← gapGreen_zero h0 h1, gapGreen, gapGreen]
  gcongr
  refine (Real.arcosh_le_arcosh (one_pos.trans_le (le_max_left _ _))
    (one_pos.trans_le (le_max_left _ _))).2 (max_le_max_left _ ?_)
  refine div_le_div_of_nonneg_right ?_ ha.le
  nlinarith [sq_nonneg x]

/-- **The potential of the equilibrium density** of `{a ≤ |t| ≤ 1}` on `[-1, 1]`. -/
theorem integral_log_gapRatio {a x : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ t in Set.Ioo (0 : ℝ) 1, Real.log |x ^ 2 - t ^ 2| * (gapRatio t a * arcsine t) =
      Real.log (1 - a ^ 2) / 2 - Real.log 2 + gapGreen a x := by
  have ha : 0 < 1 - a ^ 2 := by nlinarith
  have hp := Real.pi_pos
  rw [integral_gapRatio h0 h1 fun t => Real.log |x ^ 2 - t ^ 2|]
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  set z := (1 + a ^ 2 - 2 * x ^ 2) / (1 - a ^ 2) with hz
  have hz' : (1 - a ^ 2) * z = 1 + a ^ 2 - 2 * x ^ 2 := mul_div_cancel₀ _ ha.ne'
  have h2 : ∀ θ, |x ^ 2 - gapSub a θ ^ 2| = (1 - a ^ 2) / 2 * |z + Real.cos θ| := fun θ => by
    rw [gapSub_sq a, ← abs_of_pos (show 0 < (1 - a ^ 2) / 2 by positivity), ← abs_mul,
      abs_of_pos (show 0 < (1 - a ^ 2) / 2 by positivity), ← abs_neg]
    congr 1
    linear_combination -(1 / 2) * hz'
  -- the reflection `θ ↦ π - θ`
  have h3 : ∫ θ in (0 : ℝ)..Real.pi, Real.log |x ^ 2 - gapSub a θ ^ 2| =
      ∫ θ in (0 : ℝ)..Real.pi, Real.log ((1 - a ^ 2) / 2 * |z - Real.cos θ|) := by
    have h4 := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi)
      (fun θ => Real.log ((1 - a ^ 2) / 2 * |z - Real.cos θ|)) Real.pi
    rw [sub_zero, sub_self] at h4
    rw [← h4]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [h2, Real.cos_pi_sub, sub_neg_eq_add]
  rw [h3]
  have hlog2 : Real.log ((1 - a ^ 2) / 2) = Real.log (1 - a ^ 2) - Real.log 2 :=
    Real.log_div ha.ne' two_ne_zero
  rcases le_or_gt z 1 with h4 | h4
  · have hz1 : -1 ≤ z := by
      rw [hz, le_div_iff₀ ha]
      linarith
    set φ := Real.arccos z
    have hφ : Real.cos φ = z := Real.cos_arccos hz1 h4
    have h5 : ∫ θ in (0 : ℝ)..Real.pi, Real.log ((1 - a ^ 2) / 2 * |z - Real.cos θ|) =
        ∫ θ in (0 : ℝ)..Real.pi, (Real.log ((1 - a ^ 2) / 2) +
          Real.log |Real.cos φ - Real.cos θ|) := by
      refine intervalIntegral.integral_congr_ae ((ae_cos_ne φ).mono fun θ hθ _ => ?_)
      rw [← hφ, Real.log_mul (by positivity) (abs_pos.2 (sub_ne_zero.2 hθ)).ne']
    rw [h5, intervalIntegral.integral_add intervalIntegrable_const
      ((intervalIntegrable_two_pi fun θ => by rw [Real.cos_two_pi_sub]).1
        (intervalIntegrable_log_cos_sub φ)), integral_log_cos_sub, intervalIntegral.integral_const,
      smul_eq_mul, gapGreen, max_eq_left h4, Real.arcosh_zero, hlog2]
    field_simp
    ring
  · set s := Real.arcosh z with hs
    have hs0 : 0 < s := Real.arcosh_pos h4
    have hcs : Real.cosh s = z := Real.cosh_arcosh h4.le
    have h6 : ∀ θ, 0 < |z - Real.cos θ| := fun θ =>
      abs_pos.2 (by linarith [Real.cos_le_one θ])
    have h5 : ∫ θ in (0 : ℝ)..Real.pi, Real.log ((1 - a ^ 2) / 2 * |z - Real.cos θ|) =
        ∫ θ in (0 : ℝ)..Real.pi, (Real.log ((1 - a ^ 2) / 2) + Real.log |Real.cosh s - Real.cos θ|) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [Real.log_mul (by positivity) (h6 θ).ne', hcs]
    rw [h5, intervalIntegral.integral_add intervalIntegrable_const ?_, integral_log_cosh_sub hs0,
      intervalIntegral.integral_const, smul_eq_mul, gapGreen, max_eq_right h4.le, ← hs, hlog2]
    · field_simp
      ring
    · refine Continuous.intervalIntegrable ?_ _ _
      refine Continuous.log (by fun_prop) fun θ => ?_
      rw [hcs]
      exact (h6 θ).ne'

theorem integral_gapRatio_one {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) :
    ∫ t in Set.Ioo (0 : ℝ) 1, gapRatio t a * arcsine t = 1 / 2 := by
  have h := integral_gapRatio h0 h1 fun _ => 1
  have hp := Real.pi_pos
  simp only [one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h
  rw [h]
  field_simp

/-! ## The inner integral of (2.1) -/

/-- The inner integral in the proof of (2.1), for `0 ≤ t < x`. The proof substitutes `σ = arccos(k sin u)`
with `k = √(1 - t²/x²)`. -/
theorem lintegral_gapRatio_sin {x t : ℝ} (ht : 0 ≤ t) (hx : t < x) :
    ∫⁻ σ in Set.Ioo 0 (Real.pi / 2), ENNReal.ofReal (gapRatio x (t / Real.sin σ)) =
      ENNReal.ofReal (Real.pi / 2) := by
  have hx0 : 0 < x := ht.trans_lt hx
  have hp := Real.pi_pos
  set q := t / x with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hx0).2 hx
  have hk0 : 0 < 1 - q ^ 2 := by nlinarith
  set k := √(1 - q ^ 2) with hk
  have hkpos : 0 < k := Real.sqrt_pos.2 hk0
  have hksq : k ^ 2 = 1 - q ^ 2 := Real.sq_sqrt hk0.le
  have hk1 : k ≤ 1 := by nlinarith [sq_nonneg q]
  set S := Set.Ioo 0 (Real.pi / 2) with hS
  set f : ℝ → ℝ := fun u => Real.arccos (k * Real.sin u) with hf
  have hsin : ∀ u ∈ S, 0 < Real.sin u ∧ Real.sin u < 1 ∧ 0 < Real.cos u := fun u hu => by
    refine ⟨Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2]), ?_,
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], hu.2⟩⟩
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hu.1]) le_rfl hu.2
  have hks : ∀ u ∈ S, 0 < k * Real.sin u ∧ k * Real.sin u < k := fun u hu =>
    ⟨mul_pos hkpos (hsin u hu).1, by nlinarith [(hsin u hu).2.1]⟩
  -- the image
  have himg : f '' S = {σ ∈ S | q < Real.sin σ} := by
    ext σ
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨a1, a2⟩ := hks u hu
      refine ⟨⟨Real.arccos_pos.2 (by linarith), Real.arccos_lt_pi_div_two.2 a1⟩, ?_⟩
      rw [hf]
      simp only
      rw [Real.sin_arccos]
      refine Real.lt_sqrt_of_sq_lt ?_
      nlinarith
    · rintro ⟨hσ, h1⟩
      have hc : 0 < Real.cos σ := (hsin σ hσ).2.2
      have h2 : Real.cos σ < k := by
        refine lt_of_pow_lt_pow_left₀ 2 hkpos.le ?_
        nlinarith [Real.sin_sq_add_cos_sq σ, (hsin σ hσ).1]
      have h3 : Real.cos σ / k < 1 := (div_lt_one hkpos).2 h2
      have h4 : 0 < Real.cos σ / k := by positivity
      refine ⟨Real.arcsin (Real.cos σ / k), ⟨Real.arcsin_pos.2 h4, Real.arcsin_lt_pi_div_two.2 h3⟩, ?_⟩
      rw [hf]
      simp only
      rw [Real.sin_arcsin (by linarith) h3.le, mul_div_cancel₀ _ hkpos.ne',
        Real.arccos_cos hσ.1.le (by linarith [hσ.2])]
  have hinj : Set.InjOn f S := by
    intro u hu v hv h
    have h1 := Real.arccos_injOn ⟨by linarith [(hks u hu).1], by linarith [(hks u hu).2]⟩
      ⟨by linarith [(hks v hv).1], by linarith [(hks v hv).2]⟩ h
    exact Real.injOn_sin ⟨by linarith [hu.1], hu.2.le⟩ ⟨by linarith [hv.1], hv.2.le⟩
      (mul_left_cancel₀ hkpos.ne' h1)
  have hd : ∀ u ∈ S, HasDerivWithinAt f
      (-(1 / √(1 - (k * Real.sin u) ^ 2)) * (k * Real.cos u)) S u := fun u hu => by
    obtain ⟨a1, a2⟩ := hks u hu
    exact ((Real.hasDerivAt_arccos (by linarith) (by linarith)).comp u
      ((Real.hasDerivAt_sin u).const_mul k)).hasDerivWithinAt
  -- outside of the image the integrand vanishes
  have h1 : ∫⁻ σ in S, ENNReal.ofReal (gapRatio x (t / Real.sin σ)) =
      ∫⁻ σ in {σ ∈ S | q < Real.sin σ}, ENNReal.ofReal (gapRatio x (t / Real.sin σ)) := by
    have hms : MeasurableSet {σ : ℝ | q < Real.sin σ} :=
      measurableSet_lt measurable_const Real.measurable_sin
    rw [← lintegral_inter_add_sdiff _ S hms]
    have h2 : ∫⁻ σ in S \ {σ : ℝ | q < Real.sin σ},
        ENNReal.ofReal (gapRatio x (t / Real.sin σ)) = 0 := by
      rw [setLIntegral_congr_fun (g := fun _ => 0) (measurableSet_Ioo.diff hms), lintegral_zero]
      intro σ hσ
      have hs := (hsin σ hσ.1).1
      have h2 : ¬ t / Real.sin σ < x := fun h => hσ.2 (by
        change q < Real.sin σ
        rw [hq, div_lt_iff₀ hx0]
        rw [div_lt_iff₀ hs] at h
        linarith)
      simp only
      rw [gapRatio, ite_eq_right h2, ENNReal.ofReal_zero]
    rw [h2, add_zero]
    rfl
  rw [h1, ← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hinj]
  have h2 : ∀ u ∈ S, ENNReal.ofReal |-(1 / √(1 - (k * Real.sin u) ^ 2)) * (k * Real.cos u)| *
      ENNReal.ofReal (gapRatio x (t / Real.sin (f u))) = 1 := fun u hu => by
    obtain ⟨a1, a2⟩ := hks u hu
    obtain ⟨b1, b2, b3⟩ := hsin u hu
    have hsf : Real.sin (f u) = √(1 - (k * Real.sin u) ^ 2) := Real.sin_arccos _
    set y := √(1 - (k * Real.sin u) ^ 2) with hy
    have hy2 : 0 < 1 - (k * Real.sin u) ^ 2 := by nlinarith
    have hy0 : 0 < y := Real.sqrt_pos.2 hy2
    have hysq : y ^ 2 = 1 - (k * Real.sin u) ^ 2 := Real.sq_sqrt hy2.le
    have hqy : q < y := Real.lt_sqrt_of_sq_lt (by nlinarith)
    have h3 : t / y < x := by
      rw [div_lt_iff₀ hy0]
      rw [hq, div_lt_iff₀ hx0] at hqy
      linarith
    have h4 : x ^ 2 - (t / y) ^ 2 = (x * k * Real.cos u / y) ^ 2 := by
      have ht' : t = q * x := by rw [hq, div_mul_cancel₀ _ hx0.ne']
      rw [ht']
      field_simp
      rw [hysq, mul_pow, hksq]
      nlinarith [Real.sin_sq_add_cos_sq u]
    rw [hsf, ← ENNReal.ofReal_mul (abs_nonneg _), gapRatio, ite_eq_left h3, h4,
      Real.sqrt_sq (by positivity), abs_mul, abs_neg, abs_of_pos (show 0 < 1 / y by positivity),
      abs_of_pos (show 0 < k * Real.cos u by positivity)]
    rw [show 1 / y * (k * Real.cos u) * (x / (x * k * Real.cos u / y)) = 1 by field_simp,
      ENNReal.ofReal_one]
  rw [setLIntegral_congr_fun measurableSet_Ioo h2, setLIntegral_one, Real.volume_Ioo, sub_zero]

theorem lintegral_gapRatio_sin_zero {x t : ℝ} (hx : 0 < x) (hxt : x ≤ t) :
    ∫⁻ σ in Set.Ioo 0 (Real.pi / 2), ENNReal.ofReal (gapRatio x (t / Real.sin σ)) = 0 := by
  rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioo, lintegral_zero]
  intro σ hσ
  have h1 : 0 < Real.sin σ := Real.sin_pos_of_pos_of_lt_pi hσ.1 (by linarith [hσ.2, Real.pi_pos])
  have h2 : ¬ t / Real.sin σ < x := by
    rw [not_lt, le_div_iff₀ h1]
    nlinarith [Real.sin_le_one σ]
  simp only
  rw [gapRatio, ite_eq_right h2, ENNReal.ofReal_zero]

end ExponentialWindow
