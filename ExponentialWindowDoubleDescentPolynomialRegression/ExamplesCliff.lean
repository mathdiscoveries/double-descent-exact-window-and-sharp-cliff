/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Examples
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sequences near the cliff

Numbers `p_n` of coefficients with `p_n/n → π/2` for which `(π n/2 - p_n)/W_n` tends to any real
number, to `∞` or to `-∞`. They show that the hypotheses of the cliff theorems can be met.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory Filter Topology

theorem tendsto_equiScale : Tendsto equiScale atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => Real.log n ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact h1.atTop_mul_atTop₀ h2

theorem tendsto_equiScale_sq_div :
    Tendsto (fun n : ℕ => equiScale n ^ 2 / n) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Real.log x ^ (4 / 3 : ℝ) / x ^ (1 / 3 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (4 / 3 : ℝ) (by norm_num)).tendsto_div_nhds_zero
  refine (h.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  simp only [Function.comp_apply, equiScale]
  rw [mul_pow, ← Real.rpow_mul_natCast hn0.le, ← Real.rpow_mul_natCast hl, div_eq_div_iff
    (by positivity) hn0.ne', mul_comm ((n : ℝ) ^ _) (Real.log n ^ _), mul_assoc,
    ← Real.rpow_add hn0]
  norm_num

theorem tendsto_equiScale_div : Tendsto (fun n : ℕ => equiScale n / n) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tendsto_equiScale_sq_div
  · filter_upwards [tendsto_equiScale.eventually_ge_atTop 1] with n hn
    positivity
  · filter_upwards [tendsto_equiScale.eventually_ge_atTop 1] with n hn
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    nlinarith

/-- Rounding `π n/2 - s_n` down with `s_n = o(n)`. -/
theorem floor_facts {s : ℕ → ℝ} (hs : Tendsto (fun n : ℕ => s n / n) atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in atTop, n ≤ ⌊Real.pi / 2 * n - s n⌋₊) ∧
      (∀ᶠ n : ℕ in atTop, (⌊Real.pi / 2 * n - s n⌋₊ : ℝ) ≤ Real.pi / 2 * n - s n ∧
        Real.pi / 2 * n - s n < ⌊Real.pi / 2 * n - s n⌋₊ + 1) ∧
      Tendsto (fun n : ℕ => (⌊Real.pi / 2 * n - s n⌋₊ : ℝ) / n) atTop (𝓝 (Real.pi / 2)) := by
  have hpi := Real.pi_gt_three
  have h1 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ Real.pi / 2 * n - s n := by
    filter_upwards [hs.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
      eventually_gt_atTop 0] with n hn h0
    have h0' : (0 : ℝ) < n := by exact_mod_cast h0
    rw [div_lt_iff₀ h0'] at hn
    nlinarith
  have h2 : ∀ᶠ n : ℕ in atTop, (⌊Real.pi / 2 * n - s n⌋₊ : ℝ) ≤ Real.pi / 2 * n - s n ∧
      Real.pi / 2 * n - s n < ⌊Real.pi / 2 * n - s n⌋₊ + 1 := by
    filter_upwards [h1] with n hn
    exact ⟨Nat.floor_le ((Nat.cast_nonneg n).trans hn), Nat.lt_floor_add_one _⟩
  refine ⟨h1.mono fun n hn => Nat.le_floor hn, h2, ?_⟩
  have h3 : Tendsto (fun n : ℕ => Real.pi / 2 - s n / n) atTop (𝓝 (Real.pi / 2)) := by
    simpa using tendsto_const_nhds.sub hs
  have h4 : Tendsto (fun n : ℕ => Real.pi / 2 - s n / n - 1 / n) atTop (𝓝 (Real.pi / 2)) := by
    simpa using h3.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h4 h3 ?_ ?_
  · filter_upwards [h2, eventually_gt_atTop 0] with n hn h0
    have h0' : (0 : ℝ) < n := by exact_mod_cast h0
    rw [le_div_iff₀ h0', sub_mul, sub_mul, div_mul_cancel₀ _ h0'.ne', div_mul_cancel₀ _ h0'.ne']
    linarith [hn.2]
  · filter_upwards [h2, eventually_gt_atTop 0] with n hn h0
    have h0' : (0 : ℝ) < n := by exact_mod_cast h0
    rw [div_le_iff₀ h0', sub_mul, div_mul_cancel₀ _ h0'.ne']
    exact hn.1

/-- The part of `π n/2 - p_n` that comes from rounding is negligible on the scale `W_n`. -/
theorem floor_div_scale {s : ℕ → ℝ} (hs : Tendsto (fun n : ℕ => s n / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (Real.pi / 2 * n - (⌊Real.pi / 2 * n - s n⌋₊ : ℝ)) / equiScale n -
      s n / equiScale n) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tendsto_equiScale.inv_tendsto_atTop
  · filter_upwards [(floor_facts hs).2.1, tendsto_equiScale.eventually_gt_atTop 0] with n hn h0
    rw [← sub_div]
    exact div_nonneg (by linarith [hn.1]) h0.le
  · filter_upwards [(floor_facts hs).2.1, tendsto_equiScale.eventually_gt_atTop 0] with n hn h0
    rw [← sub_div, Pi.inv_apply, div_le_iff₀ h0, inv_mul_cancel₀ h0.ne']
    linarith [hn.2]

theorem tendsto_mul_equiScale_div (C : ℝ) :
    Tendsto (fun n : ℕ => C * equiScale n / n) atTop (𝓝 0) := by
  simpa [mul_div_assoc] using tendsto_equiScale_div.const_mul C

/-- Every real `C` is the limit of `(π n/2 - p_n)/W_n` for `p_n = ⌊π n/2 - C W_n⌋`. -/
theorem exists_cliff_real (C : ℝ) : ∃ p : ℕ → ℕ,
    (∀ᶠ n in atTop, n ≤ p n ∧ (p n : ℝ) ≤ Real.pi / 2 * n - C * equiScale n) ∧
      Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 (Real.pi / 2)) ∧
      Tendsto (fun n : ℕ => (Real.pi / 2 * n - p n) / equiScale n) atTop (𝓝 C) := by
  have hs := tendsto_mul_equiScale_div C
  refine ⟨fun n => ⌊Real.pi / 2 * n - C * equiScale n⌋₊, ?_, (floor_facts hs).2.2, ?_⟩
  · filter_upwards [(floor_facts hs).1, (floor_facts hs).2.1] with n h1 h2 using ⟨h1, h2.1⟩
  · have h1 : Tendsto (fun n : ℕ => C * equiScale n / equiScale n) atTop (𝓝 C) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_equiScale.eventually_gt_atTop 0] with n h0
      rw [mul_div_cancel_right₀ _ h0.ne']
    simpa using (floor_div_scale hs).add h1

theorem exists_cliff_atTop : ∃ p : ℕ → ℕ, (∀ᶠ n in atTop, n ≤ p n) ∧
    Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 (Real.pi / 2)) ∧
      Tendsto (fun n : ℕ => (Real.pi / 2 * n - p n) / equiScale n) atTop atTop := by
  have hs := tendsto_equiScale_sq_div
  refine ⟨fun n => ⌊Real.pi / 2 * n - equiScale n ^ 2⌋₊, (floor_facts hs).1, (floor_facts hs).2.2, ?_⟩
  have h1 : Tendsto (fun n : ℕ => equiScale n ^ 2 / equiScale n) atTop atTop := by
    refine tendsto_equiScale.congr' ?_
    filter_upwards [tendsto_equiScale.eventually_gt_atTop 0] with n h0
    rw [sq, mul_div_cancel_right₀ _ h0.ne']
  simpa using (floor_div_scale hs).add_atTop h1

theorem exists_cliff_atBot : ∃ p : ℕ → ℕ, (∀ᶠ n in atTop, n ≤ p n) ∧
    Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 (Real.pi / 2)) ∧
      Tendsto (fun n : ℕ => (Real.pi / 2 * n - p n) / equiScale n) atTop atBot := by
  have hs : Tendsto (fun n : ℕ => -equiScale n ^ 2 / n) atTop (𝓝 0) := by
    simpa [neg_div] using tendsto_equiScale_sq_div.neg
  refine ⟨fun n => ⌊Real.pi / 2 * n - -equiScale n ^ 2⌋₊, (floor_facts hs).1, (floor_facts hs).2.2,
    ?_⟩
  have h1 : Tendsto (fun n : ℕ => -equiScale n ^ 2 / equiScale n) atTop atBot := by
    refine (tendsto_neg_atTop_atBot.comp tendsto_equiScale).congr' ?_
    filter_upwards [tendsto_equiScale.eventually_gt_atTop 0] with n h0
    rw [Function.comp_apply, neg_div, sq, mul_div_cancel_right₀ _ h0.ne']
  simpa using (floor_div_scale hs).add_atBot h1

theorem cliffScale_two (n : ℕ) : cliffScale 2 n = equiScale n := by
  rw [cliffScale, equiScale]
  norm_num

theorem sinMoment_two : sinMoment 2 = 1 / 2 := by
  have h : ∀ s : ℝ, Real.sin s ^ (2 : ℝ) = Real.sin s ^ 2 := fun s => by
    exact_mod_cast Real.rpow_natCast (Real.sin s) 2
  simp only [sinMoment, h, integral_sin_sq_quarter]
  field_simp
  norm_num

/-- `(3/4)^{2/3} (π/8)^{1/3} = (9π/128)^{1/3}`. -/
theorem cliffConst_two : cliffConst 2 (Real.pi / 4) = equiConst := by
  rw [cliffConst, equiConst, sinMoment_two]
  have h1 : ((2 + 1) / (2 * 2) : ℝ) ^ (2 / (2 + 1) : ℝ) = (9 / 16 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [show (9 / 16 : ℝ) = (3 / 4) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h1, show (1 / (2 + 1) : ℝ) = 1 / 3 by norm_num, ← Real.mul_rpow (by norm_num) (by positivity)]
  congr 1
  ring

theorem equiConst_pow : equiConst ^ 3 = 9 * Real.pi / 128 := by
  rw [equiConst, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

end ExponentialWindow
