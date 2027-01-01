/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.CentralMode
public import ExponentialWindowDoubleDescentPolynomialRegression.TraceSplit
public import ExponentialWindowDoubleDescentPolynomialRegression.VarianceLimits
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The variance is the bulk term plus the norms of the central interpolants

The written section 6.4 up to the choice of the interpolants, in the setting of `sharp_cliff`: for `p_n/n → γ₊`, `n ≤ p_n`,
`γ₊ n - p_n ≤ T₀ W_n`, fixed `ε > 0` and `0 < ζ < 1/(q+1)`, and large `n` the variance is at most `V₊ + ε` plus twice the sum
of the squared norms of the fits to the unit vectors of the nodes with `|x_i| < n^{-1/(q+1)+ζ}`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

/-- A power of the logarithm is smaller than a positive power. -/
theorem log_pow_le (a e : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, a * Real.log n ^ e ≤ c * (n : ℝ) ^ b := by
  have h1 := ((isLittleO_log_rpow_rpow_atTop e hb).const_mul_left a).comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h1.bound hc] with n hn
  have h2 : (0 : ℝ) ≤ (n : ℝ) ^ b := by positivity
  simp only [Function.comp, Real.norm_eq_abs, abs_of_nonneg h2] at hn
  exact (le_abs_self _).trans hn

/-- The number of the dyadic shells down to `t`. -/
theorem exists_shell_count {ε₁ t : ℝ} (hε₁ : 0 < ε₁) (h1 : ε₁ ≤ 1) (ht : 0 < t) (htε : t ≤ ε₁) :
    ∃ K : ℕ, ε₁ / 2 ^ K ≤ t ∧ t / 2 ≤ ε₁ / 2 ^ K ∧ (K : ℝ) ≤ Real.log (1 / t) / Real.log 2 + 1 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h0 : 0 ≤ Real.logb 2 (ε₁ / t) := Real.logb_nonneg (by norm_num) (by rwa [one_le_div ht])
  have h2 := Nat.le_ceil (Real.logb 2 (ε₁ / t))
  have h3 := Nat.ceil_lt_add_one h0
  set K := ⌈Real.logb 2 (ε₁ / t)⌉₊
  have h4 : ε₁ / t ≤ 2 ^ K := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast] at h2; exact h2
  have h5 : (2 : ℝ) ^ K ≤ 2 * (ε₁ / t) := by
    have : Real.logb 2 ((2 : ℝ) ^ K / 2) ≤ Real.logb 2 (ε₁ / t) := by
      rw [Real.logb_div (by positivity) (by norm_num), Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; linarith
    have := (Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).1 this
    linarith
  have hp : (0 : ℝ) < 2 ^ K := by positivity
  refine ⟨K, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ ht] at h4
    rw [div_le_iff₀ hp]; linarith
  · rw [le_div_iff₀ hp]
    calc t / 2 * 2 ^ K ≤ t / 2 * (2 * (ε₁ / t)) := by gcongr
      _ = ε₁ := by field_simp
  · refine h3.le.trans ?_
    rw [Real.logb]
    gcongr

variable {r : ℝ → ℝ} {q κ : ℝ} (hr : IsDesign r) (hp : IsPeaked r) (hq : 0 < q) (hκ : 0 < κ) (hk : HasPowerPeak r q κ)
  {closed : Bool} {x : ∀ n : ℕ, Fin n → ℝ} (hx : ∀ n, 2 ≤ n → IsNodes r closed n (x n))
  {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) {φ : ℕ → ℝ[X]} (hφ : IsOrthonormal (jacobi α β) φ)
  {p : ℕ → ℕ} (hpl : Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 (r 0))) (hnp : ∀ᶠ n in atTop, n ≤ p n)
  {T₀ : ℝ} (hT : ∀ᶠ n : ℕ in atTop, r 0 * n - p n ≤ T₀ * cliffScale q n)

include hr hp hq hκ hk hx hα hβ hφ hpl hnp hT

theorem central_mode_eventually {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1 / (q + 1)) : ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ᶠ n : ℕ in atTop, ∀ c : Fin n → ℝ,
    qf φ (x n) (p n) c ≤ c₃ * n * ∑ i, c i ^ 2 →
      ∑ i, c i ^ 2 ≤ 2 * ∑ i ∈ Finset.univ.filter (fun i => |x n i| < (n : ℝ) ^ (-(1 / (q + 1)) + ζ)), c i ^ 2 := by
  obtain ⟨c'', hc'', ε₁, hε₁, hε4, B, hB, θ, hθ, c₃, hc₃, n₀, h⟩ := exists_central_mode hr hp hq hκ hk hα hβ (r 0 + 1)
  refine ⟨c₃, hc₃, ?_⟩
  have hq1 : 0 < q + 1 := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / (q + 1)) + ζ)) atTop (𝓝 0) := by
    have h1 : -(1 / (q + 1)) + ζ = -(1 / (q + 1) - ζ) := by ring
    rw [h1]
    exact (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have e1 := log_pow_le (B / Real.log 2) 1 (b := ζ * (q + 1)) (c := (1 / 2) ^ (q + 1) / 2) (by positivity) (by positivity)
  have e2 := log_pow_le (2 * B) 0 (b := ζ * (q + 1)) (c := (1 / 2) ^ (q + 1) / 2) (by positivity) (by positivity)
  have e3 := log_pow_le T₀ (q / (q + 1)) (b := ζ * q) (c := c'' * (1 / 2) ^ q) (by positivity) (by positivity)
  filter_upwards [e1, e2, e3, ht0.eventually_le_const hε₁, hpl.eventually_le_const (show r 0 < r 0 + 1 by linarith),
    hpl.eventually_const_le (show r 0 - θ < r 0 by linarith), hnp, hT, eventually_ge_atTop n₀, eventually_ge_atTop 2]
    with n b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 c hc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  set t : ℝ := (n : ℝ) ^ (-(1 / (q + 1)) + ζ) with ht
  have ht0 : 0 < t := by positivity
  obtain ⟨K, k1, k2, k3⟩ := exists_shell_count hε₁ (by linarith) ht0 b4
  have hu0 : 0 < ε₁ / 2 ^ K := by positivity
  rw [div_le_iff₀ hn0] at b5
  rw [le_div_iff₀ hn0] at b6
  have hlog : Real.log (1 / t) ≤ Real.log n := by
    rw [ht, Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_rpow hn0]
    have h1 : 1 / (q + 1) ≤ 1 := by rw [div_le_one hq1]; linarith
    have h2 := Real.log_nonneg hn1
    nlinarith
  have hp1 : n * t ^ (q + 1) = (n : ℝ) ^ (ζ * (q + 1)) := by
    rw [ht, ← Real.rpow_mul hn0.le]
    nth_rewrite 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn0]
    congr 1; field_simp; ring
  have hp2 : n * t ^ q = (n : ℝ) ^ (1 / (q + 1)) * (n : ℝ) ^ (ζ * q) := by
    rw [ht, ← Real.rpow_mul hn0.le]
    nth_rewrite 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
    congr 1; field_simp; ring
  have hhalf : ∀ e : ℝ, 0 < e → n * t ^ e * (1 / 2) ^ e ≤ n * (ε₁ / 2 ^ K) ^ e := fun e he => by
    rw [mul_assoc, ← Real.mul_rpow ht0.le (by norm_num)]
    have := Real.rpow_le_rpow (by positivity) (show t * (1 / 2) ≤ ε₁ / 2 ^ K by linarith) he.le
    gcongr
  have key := h φ hφ closed n b9 b10 (x n) (hx n b10) K ?_ (p n) b7 b5 b6 ?_ c hc
  · refine key.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.trans_le k1⟩)
      fun _ _ _ => sq_nonneg _
  · refine le_trans ?_ (hhalf (q + 1) hq1)
    rw [hp1]
    rw [Real.rpow_one] at b1
    rw [Real.rpow_zero, mul_one] at b2
    have : B * (K + 1) ≤ B / Real.log 2 * Real.log n + 2 * B := by
      calc B * (K + 1) ≤ B * (Real.log n / Real.log 2 + 1 + 1) := by
            gcongr
            exact k3.trans (by gcongr)
        _ = _ := by ring
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (hhalf q hq) hc''.le
    rw [hp2] at h1
    have h2 : T₀ * cliffScale q n ≤ c'' * ((n : ℝ) ^ (1 / (q + 1)) * (n : ℝ) ^ (ζ * q) * (1 / 2) ^ q) := by
      rw [cliffScale]
      calc _ = (n : ℝ) ^ (1 / (q + 1)) * (T₀ * Real.log n ^ (q / (q + 1))) := by ring
        _ ≤ (n : ℝ) ^ (1 / (q + 1)) * (c'' * (1 / 2) ^ q * (n : ℝ) ^ (ζ * q)) := by gcongr
        _ = _ := by ring
    linarith

theorem variance_split {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1 / (q + 1)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    variance φ (x n) (p n) ≤ varLimit r (jacobi α β) (ratioMax r) + ε +
      2 * ∑ i ∈ Finset.univ.filter (fun i => |x n i| < (n : ℝ) ^ (-(1 / (q + 1)) + ζ)), normSq (jacobi α β) (fit φ (x n) (p n) (Pi.single i 1)) := by
  obtain ⟨c₃, hc₃, h1⟩ := central_mode_eventually hr hp hq hκ hk hx hα hβ hφ hpl hnp hT hζ hζ1
  have hw := isWeight_jacobi hα hβ
  choose l V hV using fun n => exists_spectral φ (x n) (p n)
  have hinj : ∀ n, 2 ≤ n → Function.Injective (x n) := fun n hn => ((nodes_spec r hr closed n hn).2 _ (hx n hn)).injective
  have hpos : ∀ n k, 0 ≤ l n k := fun n k => by rw [← ((hV n).qf_col k).1]; exact qf_nonneg _ _ _ _
  have h2 := form_le_limit hr hx hα hβ hφ (γ := ratioMax r) le_rfl (by rw [hp.ratioMax_eq hr]; exact hpl) hnp
    (R := fun n y => ∑ k ∈ Finset.univ.filter (fun k => c₃ * n < l n k), (∑ j, V n j k * y j) ^ 2 / l n k) (C := 1 / c₃) (by positivity)
    (fun n y => Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hpos n k)) (fun n y y' t ht => ?_) ?_ ?_ hε
  · filter_upwards [h1, h2, hnp, eventually_ge_atTop 2] with n a1 a2 a3 a4
    exact ((hV n).variance_le hw hφ (hinj n a4) a3 _ a1).trans (add_le_add_left a2 _)
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (hpos n k)
    have h3 : ∑ j, V n j k * (y - y') j = ∑ j, V n j k * y j - ∑ j, V n j k * y' j := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by rw [Pi.sub_apply]; ring
    rw [h3]
    set a := ∑ j, V n j k * y j
    set b := ∑ j, V n j k * y' j
    have h4 : (1 + t) * a ^ 2 + (1 + 1 / t) * b ^ 2 - (a - b) ^ 2 = (t * a + b) ^ 2 / t := by field_simp; ring
    have h5 : 0 ≤ (t * a + b) ^ 2 / t := by positivity
    linarith
  · filter_upwards [hnp, eventually_ge_atTop 2] with n a3 a4 y
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact ((hV n).large_le hw hφ (hinj n a4) a3 (by positivity) y).1
  · filter_upwards [hnp, eventually_ge_atTop 2] with n a3 a4 y
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    refine ((hV n).large_le hw hφ (hinj n a4) a3 (by positivity) y).2.trans (le_of_eq ?_)
    rw [div_div]

end

end ExponentialWindow
