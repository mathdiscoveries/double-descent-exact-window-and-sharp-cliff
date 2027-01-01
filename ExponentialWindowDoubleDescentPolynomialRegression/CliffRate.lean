/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.UpperEnd
public import ExponentialWindowDoubleDescentPolynomialRegression.VarianceAbove

/-!
# The rate on the scale of the cliff

In the setting of `sharp_cliff` let `W_n = n^{1/(q+1)} (log n)^{q/(q+1)}` and `T_n = (γ₊ n - p_n)/W_n > 0`. For `p_n/n → γ₊` the expansion of the rate at
the upper end gives `n Λ(p_n/n)/log n = (1 + o(1)) (T_n/C_*)^{1+1/q}`. The second part says that the variance for `p ≥ n`
does not grow with `p`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

theorem cliffScale_pos (q : ℝ) {n : ℕ} (hn : 2 ≤ n) : 0 < cliffScale q n := by
  have h1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have h2 := Real.log_pos h1
  unfold cliffScale
  positivity

theorem cliffConst_pos {q κ : ℝ} (hq : 0 < q) (hκ : 0 < κ) : 0 < cliffConst q κ := by
  have := sinMoment_pos hq
  unfold cliffConst
  positivity

/-- The scale solves `n (W_n/n)^{1+1/q} = log n`. -/
theorem cliffScale_pow {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 2 ≤ n) : n * (cliffScale q n / n) ^ (1 + 1 / q) = Real.log n := by
  have h1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have h2 := Real.log_pos h1
  have h0 : (0 : ℝ) < n := by linarith
  have e : cliffScale q n / n = (n : ℝ) ^ (1 / (q + 1) - 1) * Real.log n ^ (q / (q + 1)) := by
    rw [cliffScale, Real.rpow_sub_one h0.ne']; ring
  rw [e, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h0.le, ← Real.rpow_mul h2.le,
    show (1 / (q + 1) - 1) * (1 + 1 / q) = -1 by field_simp; ring, show q / (q + 1) * (1 + 1 / q) = 1 by field_simp, Real.rpow_one,
    Real.rpow_neg_one]
  field_simp

/-- The constant of the cliff in the constant of the rate. -/
theorem cliffConst_pow {q κ : ℝ} (hq : 0 < q) (hκ : 0 < κ) {t : ℝ} (ht : 0 ≤ t) :
    2 * q / (q + 1) * (κ * sinMoment q) ^ (-(1 / q)) * t ^ (1 + 1 / q) = (t / cliffConst q κ) ^ (1 + 1 / q) := by
  have hm := sinMoment_pos hq
  have hC := cliffConst_pos hq hκ
  have e : cliffConst q κ ^ (1 + 1 / q) = (q + 1) / (2 * q) * (κ * sinMoment q) ^ (1 / q) := by
    rw [cliffConst, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      show q / (q + 1) * (1 + 1 / q) = 1 by field_simp, show 1 / (q + 1) * (1 + 1 / q) = 1 / q by field_simp, Real.rpow_one]
  rw [Real.div_rpow ht hC.le, e, Real.rpow_neg (by positivity)]
  field_simp

variable {r : ℝ → ℝ} {q κ : ℝ} (hr : IsDesign r) (hp : IsPeaked r) (hq : 0 < q) (hκ : 0 < κ) (hk : HasPowerPeak r q κ)
include hr hp hq hκ hk

/-- `n Λ(p_n/n)/log n = (1 + o(1)) (T_n/C_*)^{1+1/q}`. -/
theorem exists_rate_factor {p : ℕ → ℕ} (hpl : Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 (ratioMax r)))
    (hlt : ∀ᶠ n : ℕ in atTop, (p n : ℝ) < ratioMax r * n) : ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 1) ∧ ∀ᶠ n : ℕ in atTop,
      n * rate r ((p n : ℝ) / n) = c n * ((ratioMax r * n - p n) / cliffScale q n / cliffConst q κ) ^ (1 + 1 / q) * Real.log n := by
  have hm := sinMoment_pos hq
  have h1 : Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝[<] ratioMax r) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hpl, ?_⟩
    filter_upwards [hlt, eventually_ge_atTop 1] with n h h1
    have h0 : (0 : ℝ) < n := by exact_mod_cast h1
    rw [Set.mem_Iio, div_lt_iff₀ h0]; exact h
  refine ⟨_, (rate_at_upper_end r hr hp q κ hq hκ hk).comp h1, ?_⟩
  filter_upwards [hlt, eventually_ge_atTop 2] with n h hn
  have h0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hW := cliffScale_pos q hn
  have hd : 0 < ratioMax r - (p n : ℝ) / n := by rw [sub_pos, div_lt_iff₀ h0]; exact h
  have hs : 0 < (ratioMax r * n - p n) / cliffScale q n := div_pos (by linarith) hW
  have e : ratioMax r - (p n : ℝ) / n = (ratioMax r * n - p n) / cliffScale q n * (cliffScale q n / n) := by field_simp
  have hE : 0 < (ratioMax r - (p n : ℝ) / n) ^ (1 + 1 / q) := by positivity
  rw [← cliffConst_pow hq hκ hs.le, ← cliffScale_pow hq hn]
  simp only [Function.comp]
  have hK : 0 < 2 * q / (q + 1) * (κ * sinMoment q) ^ (-(1 / q)) := by positivity
  have e2 : 2 * q / (q + 1) * (κ * sinMoment q) ^ (-(1 / q)) * ((ratioMax r * n - p n) / cliffScale q n) ^ (1 + 1 / q) *
      (n * (cliffScale q n / n) ^ (1 + 1 / q)) = n * (2 * q / (q + 1) * (κ * sinMoment q) ^ (-(1 / q)) * (ratioMax r - (p n : ℝ) / n) ^ (1 + 1 / q)) := by
    rw [e, Real.mul_rpow hs.le (by positivity)]; ring
  rw [mul_assoc, e2]
  have hK2 := mul_pos hK hE
  generalize 2 * q / (q + 1) * (κ * sinMoment q) ^ (-(1 / q)) * (ratioMax r - (p n : ℝ) / n) ^ (1 + 1 / q) = Z at hK2 ⊢
  field_simp

/-- The rate on the scale of the cliff. -/
theorem tendsto_rate_log {p : ℕ → ℕ} (hpl : Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 (ratioMax r)))
    (hlt : ∀ᶠ n : ℕ in atTop, (p n : ℝ) < ratioMax r * n) {T : ℝ}
    (hT : Tendsto (fun n : ℕ => (ratioMax r * n - p n) / cliffScale q n) atTop (𝓝 T)) :
    Tendsto (fun n : ℕ => n * rate r ((p n : ℝ) / n) / Real.log n) atTop (𝓝 ((T / cliffConst q κ) ^ (1 + 1 / q))) := by
  obtain ⟨c, hc, h⟩ := exists_rate_factor hr hp hq hκ hk hpl hlt
  have h1 := hc.mul ((hT.div_const (cliffConst q κ)).rpow_const (p := 1 + 1 / q) (Or.inr (by positivity)))
  rw [one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [h, eventually_ge_atTop 2] with n h hn
  have h2 := Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)
  rw [h]; field_simp

/-- The rate beyond the scale of the cliff. -/
theorem tendsto_rate_log_atTop {p : ℕ → ℕ} (hpl : Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 (ratioMax r)))
    (hT : Tendsto (fun n : ℕ => (ratioMax r * n - p n) / cliffScale q n) atTop atTop) :
    Tendsto (fun n : ℕ => n * rate r ((p n : ℝ) / n) / Real.log n) atTop atTop := by
  have hlt : ∀ᶠ n : ℕ in atTop, (p n : ℝ) < ratioMax r * n := by
    filter_upwards [hT.eventually_gt_atTop 0, eventually_ge_atTop 2] with n h hn
    have := (div_pos_iff_of_pos_right (cliffScale_pos q hn)).1 h
    linarith
  obtain ⟨c, hc, h⟩ := exists_rate_factor hr hp hq hκ hk hpl hlt
  have h1 := hc.pos_mul_atTop one_pos ((tendsto_rpow_atTop (show 0 < 1 + 1 / q by positivity)).comp (hT.atTop_div_const (cliffConst_pos hq hκ)))
  refine h1.congr' ?_
  filter_upwards [h, eventually_ge_atTop 2] with n h hn
  have h2 := Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)
  rw [h, Function.comp]; field_simp

end

/-- The variance for `n ≤ p` does not grow with `p`. -/
theorem variance_le_of_le {w : ℝ → ℝ} (hw : IsWeight w) {φ : ℕ → ℝ[X]} (hφ : IsOrthonormal w φ) {n p P : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) (hnp : n ≤ p) (hpP : p ≤ P) : variance φ x P ≤ variance φ x p := by
  refine (variance_le_of_interp hw hφ hx (hnp.trans hpP) (fun i => fit φ x p (Pi.single i 1)) (fun i => ?_) fun i j => ?_).trans
    (variance_eq_sum hw hφ x p).symm.le
  · exact (degree_fit_lt hφ x p _).trans_le (by exact_mod_cast hpP)
  · rw [eval_fit hw hφ hx hnp, Pi.single_apply]

end ExponentialWindow
