/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.NodeAngles
public import ExponentialWindowDoubleDescentPolynomialRegression.NodeLimits
public import ExponentialWindowDoubleDescentPolynomialRegression.TrigBernstein
public import ExponentialWindowDoubleDescentPolynomialRegression.VarianceLimits

/-!
# The phase of the nodes

The phase of Section 5 of the written proof, as a function of the angle `θ`: with `N = n - 1` or `N = n`
it is `N (1 - R(cos θ))`, minus `1/2` under the open rule, where `R` is the distribution function of the
nodes. It is continuous, and the nodes in `(-1, 1)` are the points `cos θ` at which it is an integer. On
short intervals it is close to a linear function if `r` is Hölder continuous.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

/-- The phase at the angle `θ`. -/
def phs (r : ℝ → ℝ) (closed : Bool) (n : ℕ) (θ : ℝ) : ℝ :=
  levN closed n * (1 - cdf r (Real.cos θ)) - if closed = true then 0 else 1 / 2

variable {r : ℝ → ℝ} (hr : IsDesign r)

include hr in
theorem continuous_cdf_cos : Continuous fun θ => cdf r (Real.cos θ) := by
  have h := hr.continuousOn_cdf
  exact h.comp_continuous Real.continuous_cos fun θ => ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩

include hr in
theorem continuous_phs (closed : Bool) (n : ℕ) : Continuous (phs r closed n) :=
  (continuous_const.mul (continuous_const.sub (continuous_cdf_cos hr))).sub continuous_const

include hr in
/-- The increments of the phase. -/
theorem phs_sub_bounds {closed : Bool} {n : ℕ} (hn : 1 ≤ n) {θ θ' m M : ℝ} (h0 : 0 ≤ θ) (h : θ ≤ θ')
    (h1 : θ' ≤ Real.pi) (hm : ∀ t ∈ Set.Icc θ θ', m ≤ r (Real.cos t)) (hM : ∀ t ∈ Set.Icc θ θ', r (Real.cos t) ≤ M) :
    levN closed n * (m * ((θ' - θ) / Real.pi)) ≤ phs r closed n θ' - phs r closed n θ ∧
      phs r closed n θ' - phs r closed n θ ≤ levN closed n * (M * ((θ' - θ) / Real.pi)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : 0 ≤ levN closed n := by linarith [(levN_bounds closed n).1]
  have hc : Real.cos θ' ≤ Real.cos θ := Real.cos_le_cos_of_nonneg_of_le_pi h0 h1 h
  have e : phs r closed n θ' - phs r closed n θ =
      levN closed n * (cdf r (Real.cos θ) - cdf r (Real.cos θ')) := by
    unfold phs
    ring
  have hmem : ∀ t ∈ Set.Icc (Real.cos θ') (Real.cos θ), Real.arccos t ∈ Set.Icc θ θ' ∧
      Real.cos (Real.arccos t) = t := fun t ht => by
    have ht1 : -1 ≤ t := (Real.neg_one_le_cos _).trans ht.1
    have ht2 : t ≤ 1 := ht.2.trans (Real.cos_le_one _)
    refine ⟨⟨?_, ?_⟩, Real.cos_arccos ht1 ht2⟩
    · rw [← Real.arccos_cos h0 (h.trans h1)]
      exact Real.arccos_le_arccos ht.2
    · rw [← Real.arccos_cos (h0.trans h) h1]
      exact Real.arccos_le_arccos ht.1
  have e1 : Real.arccos (Real.cos θ') - Real.arccos (Real.cos θ) = θ' - θ := by
    rw [Real.arccos_cos h0 (h.trans h1), Real.arccos_cos (h0.trans h) h1]
  rw [e]
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ hN
    have := le_cdf_sub hr (Real.neg_one_le_cos θ') hc (Real.cos_le_one θ) (M := m) fun t ht => by
      obtain ⟨a1, a2⟩ := hmem t ht
      have := hm _ a1
      rwa [a2] at this
    rwa [e1] at this
  · refine mul_le_mul_of_nonneg_left ?_ hN
    have := cdf_sub_le hr (Real.neg_one_le_cos θ') hc (Real.cos_le_one θ) (M := M) fun t ht => by
      obtain ⟨a1, a2⟩ := hmem t ht
      have := hM _ a1
      rwa [a2] at this
    rwa [e1] at this

include hr in
/-- A polynomial that vanishes at the nodes vanishes at `cos θ` if the phase at `θ ∈ (0, π)` is an integer. -/
theorem eval_eq_zero_of_phs {closed : Bool} {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : IsNodes r closed n x)
    {u : ℝ[X]} (hu : ∀ i, u.eval (x i) = 0) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) {j : ℤ}
    (hj : phs r closed n θ = j) : u.eval (Real.cos θ) = 0 := by
  have hc : Real.cos θ ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [← image_cos_Ioo]
    exact ⟨θ, hθ, rfl⟩
  have hc' : Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨hc.1.le, hc.2.le⟩
  obtain ⟨h0, h1⟩ := cdf_mem hr hc
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have key : ∃ i : Fin n, level closed n i = cdf r (Real.cos θ) := by
    unfold phs at hj
    cases closed
    · simp only [levN, Bool.false_eq_true, ↓reduceIte] at hj
      have a1 : (0 : ℝ) < j + 1 / 2 := by nlinarith
      have a2 : (j : ℝ) + 1 / 2 < n := by nlinarith
      have b1 : 0 ≤ j := by
        by_contra h
        have : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
        linarith
      have b2 : j < n := by
        have : (j : ℝ) < (n : ℤ) := by push_cast; linarith
        exact_mod_cast this
      refine ⟨⟨n - 1 - j.toNat, by omega⟩, ?_⟩
      have b3 : ((n - 1 - j.toNat : ℕ) : ℝ) = n - 1 - j := by
        have : ((n - 1 - j.toNat : ℕ) : ℤ) = n - 1 - j := by omega
        exact_mod_cast this
      simp only [level, Bool.false_eq_true, ↓reduceIte, b3]
      rw [div_eq_iff (by linarith)]
      linarith
    · simp only [levN, ↓reduceIte] at hj
      have a0 : (0 : ℝ) < n - 1 := by linarith
      have a1 : (0 : ℝ) < j := by nlinarith
      have a2 : (j : ℝ) < n - 1 := by nlinarith
      have b1 : 0 < j := by exact_mod_cast a1
      have b2 : j < n - 1 := by
        have : (j : ℝ) < ((n - 1 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      refine ⟨⟨n - 1 - j.toNat, by omega⟩, ?_⟩
      have b3 : ((n - 1 - j.toNat : ℕ) : ℝ) = n - 1 - j := by
        have : ((n - 1 - j.toNat : ℕ) : ℤ) = n - 1 - j := by omega
        exact_mod_cast this
      simp only [level, ↓reduceIte, b3]
      rw [div_eq_iff (by linarith)]
      linarith
  obtain ⟨i, hi⟩ := key
  obtain ⟨h2, h3⟩ := isNodes_iff.1 hx i
  have : x i = Real.cos θ := hr.strictMonoOn_cdf.injOn h2 hc' (h3.trans hi)
  rw [← this]
  exact hu i

/-- The slope of the phase. -/
def phsSlope (r : ℝ → ℝ) (closed : Bool) (n : ℕ) (θ : ℝ) : ℝ := levN closed n * r (Real.cos θ) / Real.pi

include hr in
/-- The error of the linear phase. -/
theorem abs_phs_sub_le {closed : Bool} {n : ℕ} (hn : 1 ≤ n) {x t e : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ Real.pi)
    (h2 : 0 ≤ x + t) (h3 : x + t ≤ Real.pi) (he : 0 ≤ e)
    (h : ∀ s ∈ Set.uIcc x (x + t), |r (Real.cos s) - r (Real.cos x)| ≤ e) :
    |phs r closed n (x + t) - phs r closed n x - phsSlope r closed n x * t| ≤ n * (e * |t|) := by
  have hpi := Real.pi_gt_three
  have hN : levN closed n ≤ n := (levN_bounds closed n).2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : 0 ≤ levN closed n := by linarith [(levN_bounds closed n).1]
  have hfin : levN closed n * (e * (|t| / Real.pi)) ≤ n * (e * |t|) := by
    have : |t| / Real.pi ≤ |t| := div_le_self (abs_nonneg _) (by linarith)
    gcongr
  rcases le_total 0 t with ht | ht
  · rw [Set.uIcc_of_le (by linarith)] at h
    obtain ⟨a1, a2⟩ := phs_sub_bounds hr (closed := closed) hn (θ := x) (θ' := x + t)
      (m := r (Real.cos x) - e) (M := r (Real.cos x) + e) h0 (by linarith) h3
      (fun s hs => by linarith [(abs_le.1 (h s hs)).1]) (fun s hs => by linarith [(abs_le.1 (h s hs)).2])
    rw [add_sub_cancel_left] at a1 a2
    rw [abs_of_nonneg ht] at hfin ⊢
    have e1 : phsSlope r closed n x * t = levN closed n * (r (Real.cos x) * (t / Real.pi)) := by
      unfold phsSlope
      ring
    rw [e1, abs_le]
    constructor <;> nlinarith
  · rw [Set.uIcc_of_ge (by linarith)] at h
    obtain ⟨a1, a2⟩ := phs_sub_bounds hr (closed := closed) hn (θ := x + t) (θ' := x)
      (m := r (Real.cos x) - e) (M := r (Real.cos x) + e) h2 (by linarith) h1
      (fun s hs => by linarith [(abs_le.1 (h s hs)).1]) (fun s hs => by linarith [(abs_le.1 (h s hs)).2])
    rw [show x - (x + t) = -t by ring] at a1 a2
    rw [abs_of_nonpos ht] at hfin ⊢
    have e1 : phsSlope r closed n x * t = -(levN closed n * (r (Real.cos x) * (-t / Real.pi))) := by
      unfold phsSlope
      ring
    rw [e1, abs_le]
    constructor <;> nlinarith

/-- Hölder continuity in the angle, near a point of `(0, π)`. -/
theorem IsLocallyHolder.angle (hs : IsLocallyHolder r) {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioo 0 Real.pi) :
    ∃ L b ρ : ℝ, 0 ≤ L ∧ 0 < b ∧ b ≤ 1 ∧ 0 < ρ ∧ 0 < θ₀ - ρ ∧ θ₀ + ρ < Real.pi ∧
      ∀ s t, |s - θ₀| ≤ ρ → |t - θ₀| ≤ ρ → |r (Real.cos s) - r (Real.cos t)| ≤ L * |s - t| ^ b := by
  obtain ⟨h0, h1⟩ := hθ
  set ρ := min 1 (min θ₀ (Real.pi - θ₀)) / 2 with hρ
  have hρ0 : 0 < ρ := by
    have : 0 < min 1 (min θ₀ (Real.pi - θ₀)) := by
      rw [lt_min_iff, lt_min_iff]
      exact ⟨one_pos, h0, by linarith⟩
    linarith
  have a1 : ρ ≤ 1 / 2 := by linarith [min_le_left 1 (min θ₀ (Real.pi - θ₀))]
  have a2 : 2 * ρ ≤ θ₀ := by
    have := (min_le_right 1 (min θ₀ (Real.pi - θ₀))).trans (min_le_left _ _)
    linarith
  have a3 : 2 * ρ ≤ Real.pi - θ₀ := by
    have := (min_le_right 1 (min θ₀ (Real.pi - θ₀))).trans (min_le_right _ _)
    linarith
  have hcos : ∀ s, |s - θ₀| ≤ ρ → Real.cos s ∈ Set.Icc (Real.cos (θ₀ + ρ)) (Real.cos (θ₀ - ρ)) := fun s hs' => by
    have := abs_le.1 hs'
    exact ⟨Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith),
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)⟩
  have hm : ∀ θ ∈ Set.Ioo 0 Real.pi, Real.cos θ ∈ Set.Ioo (-1 : ℝ) 1 := fun θ hθ => by
    rw [← image_cos_Ioo]
    exact ⟨θ, hθ, rfl⟩
  have H := hs (Real.cos (θ₀ + ρ)) (Real.cos (θ₀ - ρ)) (hm _ ⟨by linarith, by linarith⟩).1
    (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith))
    (hm _ ⟨by linarith, by linarith⟩).2
  obtain ⟨C, b, hb, H⟩ := H
  refine ⟨|C|, min b 1, ρ, abs_nonneg _, lt_min hb one_pos, min_le_right _ _, hρ0, by linarith,
    by linarith, fun s t hs' ht' => ?_⟩
  refine (H _ (hcos s hs') _ (hcos t ht')).trans ?_
  have h2 : |Real.cos s - Real.cos t| ≤ |s - t| := Real.abs_cos_sub_cos_le s t
  have h3 : |s - t| ≤ 1 := by
    have := abs_sub_le s θ₀ t
    rw [abs_sub_comm θ₀ t] at this
    linarith
  calc C * |Real.cos s - Real.cos t| ^ b ≤ |C| * |s - t| ^ b := by
        refine mul_le_mul (le_abs_self C) (Real.rpow_le_rpow (abs_nonneg _) h2 hb.le) (by positivity)
          (abs_nonneg _)
    _ ≤ |C| * |s - t| ^ min b 1 := by
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rcases (abs_nonneg (s - t)).eq_or_lt with h | h
      · rw [← h, Real.zero_rpow hb.ne', Real.zero_rpow (lt_min hb one_pos).ne']
      · exact Real.rpow_le_rpow_of_exponent_ge h h3 (min_le_left _ _)

end

end ExponentialWindow
