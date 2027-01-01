/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.LowerNode
public import ExponentialWindowDoubleDescentPolynomialRegression.CliffUpper

/-!
# The lower bound for the variance near the upper end

Proposition 9 (iii) of the written proof, up to `n^{o(1)}`, in the setting of `sharp_cliff`: for `p_n/n → γ₊`, `n ≤ p_n` and
`W_n/T₀ ≤ γ₊ n - p_n ≤ T₀ W_n` the variance is for large `n` at least `c n^{-1-Zζ} e^{nΛ(p_n/n)}` for every small `ζ > 0`,
with `Z = 38q + 69`. The nodes with `|x_i| < n^{-1/(q+1)-6ζ}` are summed. This file has the number of these nodes and the
powers of `n`; the theorem is `exists_variance_lower` in `LowerSeq.lean`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

theorem exists_node_count_lower {r : ℝ → ℝ} (hr : IsDesign r) : ∃ M : ℝ, 0 < M ∧ ∀ (closed : Bool) (n : ℕ), 2 ≤ n → ∀ x : Fin n → ℝ, IsNodes r closed n x →
    ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → M * (n * t) - 4 ≤ ((Finset.univ.filter fun i => |x i| < t).card : ℝ) := by
  obtain ⟨m₀, M₀, H⟩ := exists_centerBounds hr
  obtain ⟨δ, H⟩ := H 1 one_pos
  have hM := H.pos
  refine ⟨2 * m₀, by linarith, fun closed n hn x hx t ht ht1 => ?_⟩
  have h1 := (hx.disc hr hn).interval (fun i _ => (hx i).1) hr.intervalIntegrable_rho (show -t < t by linarith)
  have e : (Finset.univ.filter fun i => |x i| < t) = Finset.univ.filter fun i => x i ∈ Set.Ioo (-t) t := by
    ext i; simp [abs_lt]
  have e2 : Set.Ioo (-1 : ℝ) 1 ∩ Set.Ioo (-t) t = Set.Ioo (-t) t := Set.inter_eq_right.2 fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have h2 := (H.cdf_bounds hr (a := -t) (b := t) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)).1
  rw [hr.cdf_sub ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo] at h2
  rw [e2] at h1
  have h3 := (abs_le.1 h1).1
  have h4 : (n : ℝ) * (m₀ * (t - -t)) ≤ (n : ℝ) * ∫ y in Set.Ioo (-t) t, rho r y := by gcongr
  rw [e]
  linarith

/-- The powers of `n` in the bound for one node. -/
theorem lower_arith {q ζ N W C₂ C₅ R v X g mT : ℝ} {K : ℕ} (hq : 0 < q) (hζ : 0 < ζ) (hN : 1 ≤ N) (hW : 0 < W) (hR : 0 < R) (hv : 0 < v) (hX : 0 ≤ X) (hK : C₅ + 1 ≤ 2 * K * ζ)
    (hmT : N ^ ζ ≤ mT)
    (h : v ≤ Real.exp (-(g / 2)) * √X * (3 * N ^ (-(1 / (q + 1)) + 2 * ζ) / N ^ (-(1 / (q + 1)) - (2 * q + 1) * ζ) * (√(2 / (N ^ (-(1 / (q + 1)) - (2 * q + 1) * ζ) * W)) *
      (2 * N ^ (-(1 / (q + 1)) + 2 * ζ) * N) * Real.exp (2 * ζ * Real.log N + C₂ + 8 * Real.log (3 * N ^ (-(1 / (q + 1)) + 2 * ζ) / N ^ (-(1 / (q + 1)) - (2 * q + 1) * ζ)))) +
        R * N * (Real.exp (C₅ * Real.log N + 2) * (16 / mT ^ 2) ^ K))) :
    (v / (6 * √(2 / W) * Real.exp (C₂ + 8 * Real.log 3) + R * (Real.exp 2 * 16 ^ K))) ^ 2 * (N ^ (-2 + 1 / (q + 1) - (38 * q + 63) * ζ) * Real.exp g) ≤ X := by
  have hN0 : 0 < N := by linarith
  have he : 0 < 1 / (q + 1) := by positivity
  have he1 : 1 / (q + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hlog : ∀ a : ℝ, Real.exp (a * Real.log N) = N ^ a := fun a => by rw [Real.rpow_def_of_pos hN0, mul_comm]
  obtain ⟨-, -, -, -, f5, -⟩ := scale_facts (ζ := ζ) hq hN0
  set s := 1 - 1 / (q + 1) / 2 + (19 * q + 63 / 2) * ζ with hs
  set A := 6 * √(2 / W) * Real.exp (C₂ + 8 * Real.log 3) with hA
  set B := R * (Real.exp 2 * 16 ^ K) with hB
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  have b1 : 3 * N ^ (-(1 / (q + 1)) + 2 * ζ) / N ^ (-(1 / (q + 1)) - (2 * q + 1) * ζ) * (√(2 / (N ^ (-(1 / (q + 1)) - (2 * q + 1) * ζ) * W)) *
      (2 * N ^ (-(1 / (q + 1)) + 2 * ζ) * N) * Real.exp (2 * ζ * Real.log N + C₂ + 8 * Real.log (3 * N ^ (-(1 / (q + 1)) + 2 * ζ) / N ^ (-(1 / (q + 1)) - (2 * q + 1) * ζ)))) = A * N ^ s := by
    have g1 : √(2 / (N ^ (-(1 / (q + 1)) - (2 * q + 1) * ζ) * W)) = √(2 / W) * N ^ ((1 / (q + 1) + (2 * q + 1) * ζ) / 2) := by
      rw [show 2 / (N ^ (-(1 / (q + 1)) - (2 * q + 1) * ζ) * W) = 2 / W * N ^ (1 / (q + 1) + (2 * q + 1) * ζ) by
        rw [show -(1 / (q + 1)) - (2 * q + 1) * ζ = -(1 / (q + 1) + (2 * q + 1) * ζ) by ring, Real.rpow_neg hN0.le]; field_simp,
        Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (N ^ _), ← Real.rpow_mul hN0.le]
      congr 2; ring
    have g2 : Real.exp (2 * ζ * Real.log N + C₂ + 8 * Real.log (3 * N ^ ((2 * q + 3) * ζ))) = Real.exp (C₂ + 8 * Real.log 3) * N ^ (2 * ζ + 8 * ((2 * q + 3) * ζ)) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hN0, ← hlog, ← Real.exp_add]; congr 1; ring
    have g3 : N ^ s = N ^ ((2 * q + 3) * ζ) * N ^ ((1 / (q + 1) + (2 * q + 1) * ζ) / 2) * N ^ (-(1 / (q + 1)) + 2 * ζ) * N * N ^ (2 * ζ + 8 * ((2 * q + 3) * ζ)) := by
      nth_rewrite 5 [← Real.rpow_one N]
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; rw [hs]; ring
    rw [mul_div_assoc, f5, g1, g2, g3, hA]; ring
  have b2 : R * N * (Real.exp (C₅ * Real.log N + 2) * (16 / mT ^ 2) ^ K) ≤ B * N ^ s := by
    have g1 : (16 / mT ^ 2) ^ K ≤ 16 ^ K * N ^ (-(2 * K * ζ)) := by
      have : (16 / mT ^ 2) ^ K ≤ (16 / (N ^ ζ) ^ 2) ^ K := by gcongr
      refine this.trans (le_of_eq ?_)
      rw [div_pow, div_eq_mul_inv, Real.rpow_neg hN0.le, ← pow_mul, ← Real.rpow_natCast (N ^ ζ), ← Real.rpow_mul hN0.le]; congr 3; push_cast; ring
    have g2 : N * N ^ C₅ * N ^ (-(2 * K * ζ)) ≤ N ^ s := by
      nth_rewrite 1 [← Real.rpow_one N]
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      refine Real.rpow_le_rpow_of_exponent_le hN ?_
      have : 0 ≤ (19 * q + 63 / 2) * ζ := by positivity
      rw [hs]; linarith
    rw [Real.exp_add, hlog]
    calc _ ≤ R * N * (N ^ C₅ * Real.exp 2 * (16 ^ K * N ^ (-(2 * K * ζ)))) := by gcongr
      _ = B * (N * N ^ C₅ * N ^ (-(2 * K * ζ))) := by rw [hB]; ring
      _ ≤ _ := by gcongr
  rw [b1] at h
  have h1 : v ≤ Real.exp (-(g / 2)) * √X * ((A + B) * N ^ s) := h.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have h2 : v / (A + B) * (N ^ (-s) * Real.exp (g / 2)) ≤ √X := by
    have hNs : 0 < N ^ s := by positivity
    rw [Real.rpow_neg hN0.le]
    calc v / (A + B) * ((N ^ s)⁻¹ * Real.exp (g / 2)) ≤ Real.exp (-(g / 2)) * √X * ((A + B) * N ^ s) / (A + B) * ((N ^ s)⁻¹ * Real.exp (g / 2)) := by gcongr
      _ = √X * (Real.exp (-(g / 2)) * Real.exp (g / 2)) := by field_simp
      _ = √X := by rw [← Real.exp_add]; simp
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  rw [Real.sq_sqrt hX] at h3
  refine le_trans (le_of_eq ?_) h3
  rw [mul_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (N ^ (-s)), ← Real.rpow_mul hN0.le, ← Real.exp_nat_mul]
  congr 2
  · congr 1; rw [hs]; push_cast; ring
  · congr 1; push_cast; ring

end

end ExponentialWindow
