/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Extremal
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The modulus of continuity of a potential on the circle

For a bounded function `m` on the circle, `cpot 0 m` changes by at most `C (log n)/n` over a distance of
order `1/n`. The kernel is monotone on each half of the circle, so the integral of the absolute value of its
increment is a difference of integrals over short intervals.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-- The integral of the absolute value of an increment of the smoothed kernel. -/
theorem integral_abs_lk_shift_le {s : ℝ} (hs : 0 < s) {K : ℝ} (hK : ∀ t, |lk s t| ≤ K) {h : ℝ}
    (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ∫ t in (0 : ℝ)..2 * Real.pi, |lk s (t + h) - lk s t| ≤ 4 * h * K := by
  have hpi := Real.pi_gt_three
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hi : ∀ a b, IntervalIntegrable (lk s) volume a b := intervalIntegrable_lk s
  have hi' : ∀ a b, IntervalIntegrable (fun t => lk s (t + h)) volume a b := fun a b => by
    simpa using (hi (a + h) (b + h)).comp_add_right h
  have hper : Function.Periodic (fun t => |lk s (t + h) - lk s t|) (2 * Real.pi) := fun t => by
    simp only
    rw [lk_periodic s t, show t + 2 * Real.pi + h = t + h + 2 * Real.pi by ring, lk_periodic s (t + h)]
  have hmono : ∀ t t' : ℝ, Real.cos t' ≤ Real.cos t → lk s t ≤ lk s t' := fun t t' h2 => by
    rw [lk, lk]
    have h3 := kernel_pos hs.ne' t
    have := Real.log_le_log h3 (show 2 * Real.cosh s - 2 * Real.cos t ≤
      2 * Real.cosh s - 2 * Real.cos t' by linarith)
    linarith
  have hcos : ∀ t, Real.cos t - Real.cos (t + h) = 2 * Real.sin (t + h / 2) * Real.sin (h / 2) :=
    fun t => by
      rw [Real.cos_sub_cos, show (t + (t + h)) / 2 = t + h / 2 by ring,
        show (t - (t + h)) / 2 = -(h / 2) by ring, Real.sin_neg]
      ring
  have hsh : 0 ≤ Real.sin (h / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  -- short intervals
  have hshort : ∀ a, |∫ t in a..a + h, lk s t| ≤ h * K := fun a => by
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (f := lk s) (a := a) (b := a + h)
      (C := K) fun t _ => hK t
    rw [add_sub_cancel_left, abs_of_nonneg h0, Real.norm_eq_abs] at h2
    linarith
  -- integrals of increments
  have hinc : ∀ a b, ∫ t in a..b, (lk s (t + h) - lk s t) =
      (∫ t in b..b + h, lk s t) - ∫ t in a..a + h, lk s t := fun a b => by
    rw [intervalIntegral.integral_sub (hi' _ _) (hi _ _),
      intervalIntegral.integral_comp_add_right (lk s) h]
    have e1 := intervalIntegral.integral_add_adjacent_intervals (hi a (a + h)) (hi (a + h) (b + h))
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b (b + h))
    linarith
  have h2 := hper.intervalIntegral_add_eq 0 (-(h / 2))
  rw [zero_add] at h2
  rw [h2]
  have hai : ∀ a b, IntervalIntegrable (fun t => |lk s (t + h) - lk s t|) volume a b := fun a b =>
    ((hi' a b).sub (hi a b)).abs
  rw [← intervalIntegral.integral_add_adjacent_intervals (hai (-(h / 2)) (Real.pi - h / 2))
    (hai (Real.pi - h / 2) (-(h / 2) + 2 * Real.pi))]
  have h3 : ∫ t in (-(h / 2))..(Real.pi - h / 2), |lk s (t + h) - lk s t| ≤ 2 * h * K := by
    have h4 : ∫ t in (-(h / 2))..(Real.pi - h / 2), |lk s (t + h) - lk s t| =
        ∫ t in (-(h / 2))..(Real.pi - h / 2), (lk s (t + h) - lk s t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      refine abs_of_nonneg (sub_nonneg.2 (hmono _ _ ?_))
      have h5 : 0 ≤ Real.sin (t + h / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
      have := mul_nonneg h5 hsh
      linarith [hcos t]
    rw [h4, hinc]
    have h5 := abs_le.1 (hshort (Real.pi - h / 2))
    have h6 := abs_le.1 (hshort (-(h / 2)))
    linarith
  have h4 : ∫ t in (Real.pi - h / 2)..(-(h / 2) + 2 * Real.pi), |lk s (t + h) - lk s t| ≤
      2 * h * K := by
    have h4 : ∫ t in (Real.pi - h / 2)..(-(h / 2) + 2 * Real.pi), |lk s (t + h) - lk s t| =
        ∫ t in (Real.pi - h / 2)..(-(h / 2) + 2 * Real.pi), -(lk s (t + h) - lk s t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      refine abs_of_nonpos (sub_nonpos.2 (hmono _ _ ?_))
      have h5 : Real.sin (t + h / 2) ≤ 0 := by
        have h6 : 0 ≤ Real.sin (t + h / 2 - Real.pi) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
        rw [Real.sin_sub_pi] at h6
        linarith
      have := mul_nonneg (neg_nonneg.2 h5) hsh
      linarith [hcos t]
    rw [h4, intervalIntegral.integral_neg, hinc]
    have h5 := abs_le.1 (hshort (-(h / 2) + 2 * Real.pi))
    have h6 := abs_le.1 (hshort (Real.pi - h / 2))
    linarith
  linarith

theorem abs_cpot_shift_le {m : ℝ → ℝ} {B : ℝ} (hm : IsCirc m B) {s : ℝ} (hs : 0 < s) {K : ℝ}
    (hK : ∀ t, |lk s t| ≤ K) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (φ : ℝ) :
    |cpot s m (φ + h) - cpot s m φ| ≤ B * (h * K) := by
  have hpi := Real.pi_gt_three
  have hB := hm.bound_nonneg
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have e : ∀ ψ, IntervalIntegrable (fun θ => lk s (ψ - θ)) volume 0 (2 * Real.pi) := fun ψ => by
    simpa using (intervalIntegrable_lk s (ψ - 0) (ψ - 2 * Real.pi)).comp_sub_left ψ
  rw [cpot_eq hm, cpot_eq hm, ← cavg_sub (hm.mul_integrable (e _)) (hm.mul_integrable (e _))]
  have h2 : (fun θ => lk s (φ + h - θ) * m θ - lk s (φ - θ) * m θ) =
      fun θ => (lk s (φ + h - θ) - lk s (φ - θ)) * m θ := by
    ext θ
    ring
  rw [h2]
  refine (abs_cavg_mul_le hm ((e _).sub (e _))).trans (mul_le_mul_of_nonneg_left ?_ hB)
  have hper : Function.Periodic (fun t => |lk s (t + h) - lk s t|) (2 * Real.pi) := fun t => by
    simp only
    rw [lk_periodic s t, show t + 2 * Real.pi + h = t + h + 2 * Real.pi by ring, lk_periodic s (t + h)]
  have h3 : cavg (fun θ => |lk s (φ + h - θ) - lk s (φ - θ)|) =
      cavg fun t => |lk s (t + h) - lk s t| := by
    have h4 := cavg_shift hper φ
    have hper' : Function.Periodic (fun t => |lk s (φ + t + h) - lk s (φ + t)|) (2 * Real.pi) :=
      fun t => by
        have := hper (φ + t)
        simp only at this ⊢
        rw [← this, add_assoc φ t]
    have h5 := cavg_neg hper'
    rw [← h4, ← h5]
    congr 1
    ext θ
    congr 3
    ring
  rw [h3, cavg]
  have h4 := integral_abs_lk_shift_le hs hK h0 h1
  have h5 : (2 * Real.pi)⁻¹ * (4 * h * K) ≤ h * K := by
    have h6 : 0 ≤ h * K := by positivity
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith
  refine le_trans ?_ h5
  gcongr

/-- Over a distance at most `A/n` the potential changes by at most `C (log n)/n`. -/
theorem exists_log_modulus (B A : ℝ) (hA : 0 ≤ A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℝ → ℝ, IsCirc m B →
    ∀ n : ℕ, 2 ≤ n → A ≤ n → ∀ φ ψ : ℝ, |φ - ψ| ≤ A / n →
      n * |cpot 0 m φ - cpot 0 m ψ| ≤ C * Real.log n := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨|B| / Real.log 2 + |B| * A * (3 / Real.log 2 + 2), by positivity, ?_⟩
  intro m hm n hn hAn φ ψ h
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hln : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos hn2
  have hln0 : 0 < Real.log n := hl2.trans_le hln
  have hB := hm.bound_nonneg
  rw [abs_of_nonneg hB]
  wlog hle : ψ ≤ φ generalizing φ ψ
  · rw [abs_sub_comm]
    exact this ψ φ (by rwa [abs_sub_comm]) (le_of_not_ge hle)
  set s := 1 / (n : ℝ) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one hn0]
    linarith
  have hK : ∀ t, |lk s t| ≤ 3 + 2 * Real.log n := fun t => by
    refine (abs_lk_le hs0 t).trans ?_
    have h1 := cosh_sub_one_le hs0.le hs1
    have h2 := one_add_sq_half_le_cosh s
    have h3 : s ^ 2 ≤ 1 := pow_le_one₀ hs0.le hs1
    have h4 : 0 < s ^ 2 := by positivity
    have h5 : Real.log (2 * Real.cosh s + 2) ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by linarith)]
      have h6 : (6 : ℝ) ≤ Real.exp 2 := by
        have h7 := Real.exp_one_gt_d9
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      linarith
    have h6 : |Real.log (2 * Real.cosh s - 2)| ≤ 1 + 2 * Real.log n := by
      have h7 : Real.log (s ^ 2) = -(2 * Real.log n) := by
        rw [hs, Real.log_pow, Real.log_div one_ne_zero hn0.ne', Real.log_one]
        push_cast
        ring
      have h8 := Real.log_le_log h4 (show s ^ 2 ≤ 2 * Real.cosh s - 2 by linarith)
      have h9 : Real.log (2 * Real.cosh s - 2) ≤ Real.log 2 :=
        Real.log_le_log (by linarith) (by linarith)
      have h10 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      rw [h7] at h8
      exact abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  set d := φ - ψ with hd
  have hd0 : 0 ≤ d := sub_nonneg.2 hle
  rw [abs_of_nonneg hd0] at h
  have hd1 : d ≤ 1 := h.trans ((div_le_one hn0).2 hAn)
  have h1 := abs_cpot_shift_le hm hs0 hK hd0 hd1 ψ
  rw [show ψ + d = φ by rw [hd]; ring] at h1
  have h2 := abs_cpot_sub_le hm hs0.le φ
  have h3 := abs_cpot_sub_le hm hs0.le ψ
  have h4 : |cpot 0 m φ - cpot 0 m ψ| ≤ B * s + B * (d * (3 + 2 * Real.log n)) := by
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨b1, b2⟩ := abs_le.1 h2
    obtain ⟨c1, c2⟩ := abs_le.1 h3
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h5 : (n : ℝ) * s = 1 := by rw [hs]; field_simp
  have h6 : (n : ℝ) * d ≤ A := by rwa [le_div_iff₀ hn0, mul_comm] at h
  have h7 : 3 ≤ 3 / Real.log 2 * Real.log n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    linarith
  have h8 : B ≤ B / Real.log 2 * Real.log n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hln hB
  calc (n : ℝ) * |cpot 0 m φ - cpot 0 m ψ| ≤ n * (B * s + B * (d * (3 + 2 * Real.log n))) := by gcongr
    _ = B * (n * s) + B * ((n * d) * (3 + 2 * Real.log n)) := by ring
    _ ≤ B * 1 + B * (A * (3 + 2 * Real.log n)) := by
        rw [h5]
        gcongr
    _ ≤ B / Real.log 2 * Real.log n + B * (A * (3 / Real.log 2 * Real.log n + 2 * Real.log n)) := by
        rw [mul_one]
        gcongr
    _ = _ := by ring

end ExponentialWindow
