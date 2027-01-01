/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.SharpCliff
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import ExponentialWindowDoubleDescentPolynomialRegression.RateCases

/-!
# The cliff for equispaced nodes

The constants for `r(x) = (π/2) √(1-x²)`: here `q = 2`, `κ = π/4` and `m_2 = 1/2`, so `C_* = (9π/128)^{1/3}`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

theorem sinMoment_equi : sinMoment 2 = 1 / 2 := by
  have h : ∫ s in (0 : ℝ)..(Real.pi / 2), Real.sin s ^ (2 : ℝ) = Real.pi / 4 := by
    simp only [Real.rpow_two]
    rw [integral_sin_sq]
    simp
    ring
  rw [sinMoment, h]
  have := Real.pi_pos
  field_simp
  norm_num

theorem cliffScale_equi (n : ℕ) : cliffScale 2 n = equiScale n := by
  rw [cliffScale, equiScale]; norm_num

theorem cliffConst_equi : cliffConst 2 (Real.pi / 4) = equiConst := by
  have hpi := Real.pi_pos
  rw [cliffConst, equiConst, sinMoment_equi, show ((2 : ℝ) / (2 + 1)) = 2 * (1 / 3) by norm_num, show (1 : ℝ) / (2 + 1) = 1 / 3 by norm_num,
    Real.rpow_mul (by norm_num), ← Real.mul_rpow (by positivity) (by positivity), Real.rpow_two]
  congr 1; ring

theorem equiConst_bounds : 0.6044 < equiConst ∧ equiConst < 0.6045 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have e : ∀ c : ℝ, 0 ≤ c → (c ^ 3) ^ (1 / 3 : ℝ) = c := fun c hc => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc]; norm_num
  constructor
  · rw [← e 0.6044 (by norm_num), equiConst]
    exact Real.rpow_lt_rpow (by norm_num) (by norm_num at h1 ⊢; linarith) (by norm_num)
  · rw [← e 0.6045 (by norm_num), equiConst]
    exact Real.rpow_lt_rpow (by positivity) (by norm_num at h2 ⊢; linarith) (by norm_num)

/-- A positive exponent makes the variance large. -/
theorem tendsto_atTop_of_exponent {V : ℕ → ℝ} {L : ℝ} (hL : 0 < L) (hV : ∀ᶠ n : ℕ in atTop, 0 ≤ V n)
    (h : Tendsto (fun n : ℕ => Real.log (V n) / Real.log n) atTop (𝓝 L)) : Tendsto V atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ (h.pos_mul_atTop hL h1)
  filter_upwards [hV, eventually_ge_atTop 2] with n h2 hn
  have h3 := Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)
  rw [div_mul_cancel₀ _ h3.ne']
  exact Real.log_le_self h2

theorem one_lt_pi_div_two : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]

/-- **Part (6b) for equispaced nodes.** For `r(x) = (π/2) √(1-x²)` the hypotheses of `sharp_cliff`
hold with `q = 2` and `κ = π/4`, so `W_n = n^{1/3} (log n)^{2/3}` and `C_* = (9π/128)^{1/3}`, which
lies between `0.6044` and `0.6045`. Let `φ` be orthonormal for a Jacobi weight `w` with exponents at
least `-1/2`, let `C` be real and `p_n = ⌊π n/2 - C W_n⌋`. If `C < C_*`, then `V(n, p_n) → V₊`. If
`C > C_*`, then `V(n, p_n) → ∞`. If `C ≥ C_*`, then
`(log V(n, p_n))/log n → (C/C_*)^{3/2} - 1`. -/
theorem equispaced_cliff :
    HasPowerPeak equiRatio 2 (Real.pi / 4) ∧ (∀ n : ℕ, cliffScale 2 n = equiScale n) ∧
      cliffConst 2 (Real.pi / 4) = equiConst ∧ 0.6044 < equiConst ∧ equiConst < 0.6045 ∧
      ∀ α β : ℝ, -1 / 2 ≤ α → -1 / 2 ≤ β → ∀ φ : ℕ → ℝ[X], IsOrthonormal (jacobi α β) φ →
        varLimit equiRatio (jacobi α β) (Real.pi / 2) < 1 ∧
        ∀ C : ℝ,
          (C < equiConst →
            Tendsto (fun n : ℕ =>
                variance φ (equispaced n) ⌊Real.pi / 2 * n - C * equiScale n⌋₊) atTop
              (𝓝 (varLimit equiRatio (jacobi α β) (Real.pi / 2)))) ∧
          (equiConst < C →
            Tendsto (fun n : ℕ =>
                variance φ (equispaced n) ⌊Real.pi / 2 * n - C * equiScale n⌋₊) atTop atTop) ∧
          (equiConst ≤ C →
            Tendsto (fun n : ℕ =>
                Real.log (variance φ (equispaced n) ⌊Real.pi / 2 * n - C * equiScale n⌋₊) /
                  Real.log n) atTop
              (𝓝 ((C / equiConst) ^ (3 / 2 : ℝ) - 1))) := by
  obtain ⟨hd, hp, -, hx, -, hmax, -, -, -⟩ := equispaced_rate
  have hk : HasPowerPeak equiRatio 2 (Real.pi / 4) := hasPowerPeak_equiRatio
  refine ⟨hk, cliffScale_equi, cliffConst_equi, equiConst_bounds.1, equiConst_bounds.2, fun α β hα hβ φ hφ => ?_⟩
  have hpi := Real.pi_pos
  obtain ⟨h1, h2⟩ := sharp_cliff equiRatio hd hp 2 (Real.pi / 4) two_pos (by positivity) hk α β hα hβ φ hφ true equispaced hx
  rw [hmax] at h1 h2
  refine ⟨h1, fun C => ?_⟩
  obtain ⟨f1, f2, f3⟩ := cliff_floor_facts (q := 2) two_pos one_lt_pi_div_two C
  simp only [cliffScale_equi] at f1 f2 f3 h2
  obtain ⟨a1, a2⟩ := (h2 _ f1 f2).1 C f3
  rw [cliffConst_equi] at a1 a2
  have e : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  rw [e] at a2
  have hC : 0 < equiConst := by linarith [equiConst_bounds.1]
  refine ⟨a1, fun h => ?_, a2⟩
  exact tendsto_atTop_of_exponent (sub_pos.2 (Real.one_lt_rpow ((one_lt_div hC).2 h) (by norm_num))) (Eventually.of_forall fun n => variance_nonneg _ _ _) (a2 h.le)

end ExponentialWindow
