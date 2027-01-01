/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.CentralFinal
public import ExponentialWindowDoubleDescentPolynomialRegression.CliffRate
public import ExponentialWindowDoubleDescentPolynomialRegression.NodeSum

/-!
# The upper bound for the variance near the upper end

The written section 6.4, in the setting of `sharp_cliff`, for `p_n/n → γ₊`, `n ≤ p_n`, `0 < γ₊ n - p_n ≤ T₀ W_n`, fixed `ε > 0` and
`ζ > 0` with `4ζ ≤ 1/(q+1)` and `1/(q+1) + ζ < 1`, and large `n`: the number of the nodes with `|x_i| < n^{-1/(q+1)+ζ}` is at
most `C n^{1-1/(q+1)+ζ}`, and with the norms of the central interpolants the variance is at most
`V₊ + ε + C n^{(16q+35)ζ} (n^{-1/(q+1)} + n^{-1} e^{nΛ(p_n/n)})`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

/-- The number of the nodes in `(-t, t)`. -/
theorem exists_node_count {r : ℝ → ℝ} (hr : IsDesign r) : ∃ M : ℝ, 0 < M ∧ ∀ (closed : Bool) (n : ℕ), 2 ≤ n → ∀ x : Fin n → ℝ, IsNodes r closed n x →
    ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ((Finset.univ.filter fun i => |x i| < t).card : ℝ) ≤ M * (n * t) + 4 := by
  obtain ⟨m₀, M₀, H⟩ := exists_centerBounds hr
  obtain ⟨δ, H⟩ := H 1 one_pos
  have hM := H.one_le
  refine ⟨2 * M₀, by linarith, fun closed n hn x hx t ht ht1 => ?_⟩
  have h1 := (hx.disc hr hn).interval (fun i _ => (hx i).1) (hr.intervalIntegrable (by norm_num) (by norm_num)) (show -t < t by linarith)
  have e : (Finset.univ.filter fun i => |x i| < t) = Finset.univ.filter fun i => x i ∈ Set.Ioo (-t) t := by
    ext i; simp [abs_lt]
  have e2 : Set.Ioo (-1 : ℝ) 1 ∩ Set.Ioo (-t) t = Set.Ioo (-t) t := Set.inter_eq_right.2 fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have h2 := (H.cdf_bounds hr (a := -t) (b := t) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)).2
  rw [hr.cdf_sub ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo] at h2
  rw [e2] at h1
  have h3 := (abs_le.1 h1).2
  have h4 : (n : ℝ) * ∫ y in Set.Ioo (-t) t, rho r y ≤ n * (M₀ * (t - -t)) := by gcongr
  rw [e]
  linarith

variable {r : ℝ → ℝ} {q κ : ℝ} (hr : IsDesign r) (hp : IsPeaked r) (hq : 0 < q) (hκ : 0 < κ) (hk : HasPowerPeak r q κ)
  {closed : Bool} {x : ∀ n : ℕ, Fin n → ℝ} (hx : ∀ n, 2 ≤ n → IsNodes r closed n (x n))
  {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) {φ : ℕ → ℝ[X]} (hφ : IsOrthonormal (jacobi α β) φ)
  {p : ℕ → ℕ} (hpl : Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 (r 0))) (hlt : ∀ᶠ n : ℕ in atTop, (p n : ℝ) < r 0 * n)
  {T₀ : ℝ} (hT : ∀ᶠ n : ℕ in atTop, r 0 * n - p n ≤ T₀ * cliffScale q n) (hnp : ∀ᶠ n : ℕ in atTop, n ≤ p n)

include hr hp hq hκ hk hx hα hβ hφ hpl hlt hT hnp

/-- The upper bound (6.15) of the written proof, with small powers of `n`: the limit value plus the
contribution of the nodes near `0`. -/
theorem exists_variance_central {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : 4 * ζ ≤ 1 / (q + 1)) (hζ2 : 1 / (q + 1) + ζ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, variance φ (x n) (p n) ≤ varLimit r (jacobi α β) (ratioMax r) + ε +
      C * (n : ℝ) ^ ((16 * q + 35) * ζ) * ((n : ℝ) ^ (-(1 / (q + 1))) + (n : ℝ) ^ (-1 : ℝ) * Real.exp (n * rate r ((p n : ℝ) / n))) := by
  obtain ⟨M, hM, hcount⟩ := exists_node_count hr
  obtain ⟨C, hC, H⟩ := exists_central_norm hr hp hq hκ hk hx hα hβ hφ hpl hlt hT hζ hζ1 hζ2
  have he0 : 0 < 1 / (q + 1) := by positivity
  refine ⟨2 * (M + 4) * C, by positivity, ?_⟩
  filter_upwards [H, variance_split hr hp hq hκ hk hx hα hβ hφ hpl hnp hT hζ (by linarith) hε, eventually_ge_atTop 2,
    eventually_neg_pow_le (show 0 < 1 / (q + 1) - ζ by linarith) (show (0 : ℝ) < 1 / 2 by norm_num)] with n h1 h2 hn h3
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  refine h2.trans (add_le_add le_rfl ?_)
  rw [show -(1 / (q + 1) - ζ) = -(1 / (q + 1)) + ζ by ring] at h3
  have h4 := hcount closed n hn (x n) (hx n hn) _ (Real.rpow_pos_of_pos hn0 _) h3
  set A := (n : ℝ) ^ ((16 * q + 34) * ζ) with hA
  set g := Real.exp (n * rate r ((p n : ℝ) / n)) with hg
  have e1 : (n : ℝ) * (n : ℝ) ^ (-(1 / (q + 1)) + ζ) = (n : ℝ) ^ (1 - 1 / (q + 1) + ζ) := by
    nth_rewrite 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn0]; congr 1; ring
  have h5 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - 1 / (q + 1) + ζ) := Real.one_le_rpow hn1 (by linarith)
  have hB : 0 ≤ C * A * ((n : ℝ) ^ (-1 : ℝ) + (n : ℝ) ^ (-2 + 1 / (q + 1)) * g) := by positivity
  have h6 := Finset.sum_le_card_nsmul (Finset.univ.filter (fun i => |x n i| < (n : ℝ) ^ (-(1 / (q + 1)) + ζ)))
    (fun i => normSq (jacobi α β) (fit φ (x n) (p n) (Pi.single i 1))) _ fun i hi => h1 i (Finset.mem_filter.1 hi).2
  rw [nsmul_eq_mul] at h6
  have h7 : ((Finset.univ.filter (fun i => |x n i| < (n : ℝ) ^ (-(1 / (q + 1)) + ζ))).card : ℝ) ≤ (M + 4) * (n : ℝ) ^ (1 - 1 / (q + 1) + ζ) := by
    rw [e1] at h4; linarith
  have e2 : (n : ℝ) ^ ((16 * q + 35) * ζ) = A * (n : ℝ) ^ ζ := by rw [hA, ← Real.rpow_add hn0]; congr 1; ring
  have e3 : (n : ℝ) ^ (1 - 1 / (q + 1) + ζ) * (n : ℝ) ^ (-1 : ℝ) = (n : ℝ) ^ ζ * (n : ℝ) ^ (-(1 / (q + 1))) := by
    rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]; congr 1; ring
  have e4 : (n : ℝ) ^ (1 - 1 / (q + 1) + ζ) * (n : ℝ) ^ (-2 + 1 / (q + 1)) = (n : ℝ) ^ ζ * (n : ℝ) ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]; congr 1; ring
  calc _ ≤ 2 * ((M + 4) * (n : ℝ) ^ (1 - 1 / (q + 1) + ζ) * (C * A * ((n : ℝ) ^ (-1 : ℝ) + (n : ℝ) ^ (-2 + 1 / (q + 1)) * g))) := by
        refine mul_le_mul_of_nonneg_left (h6.trans (mul_le_mul_of_nonneg_right h7 hB)) (by norm_num)
    _ = 2 * (M + 4) * C * A * ((n : ℝ) ^ (1 - 1 / (q + 1) + ζ) * (n : ℝ) ^ (-1 : ℝ) + (n : ℝ) ^ (1 - 1 / (q + 1) + ζ) * (n : ℝ) ^ (-2 + 1 / (q + 1)) * g) := by ring
    _ = _ := by rw [e3, e4, e2]; ring

end

end ExponentialWindow
