/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.NodePhase
public import ExponentialWindowDoubleDescentPolynomialRegression.LocalInterval
public import ExponentialWindowDoubleDescentPolynomialRegression.LocalGrowth
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Null polynomials against waves: the limit

Let `r` be locally Hölder continuous and `γ ≥ 1`, and let `u` be a polynomial of degree less than `p`, `n ≤ p ≤ γ n`,
that vanishes at the nodes, with norm at most `1`.
Near almost every angle `θ₀` the integrals of `u(cos θ) sin^{2k} θ` against a sum of consecutive waves
`e^{2π i (ξ + j) s_n(θ)}`, `0 ≤ j < J₀`, tend to `0` if `ξ - 1 ≤ -H` and `H ≤ ξ + J₀`, where `h_γ < 2 ρ H` at `θ₀`. This is (5.5)
of the written proof, tested on intervals; the theorem is `exists_null_orth` in `NullOrthLimit.lean`. The factor `sin^{2k} θ`
controls the weight near the ends.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

/-- The polynomial `u (1 - X²)^k`. -/
def reg (k : ℕ) (u : ℝ[X]) : ℝ[X] := u * (1 - X ^ 2) ^ k

theorem trv_reg (k : ℕ) (u : ℝ[X]) (θ : ℝ) : trv (reg k u) θ = trv u θ * Real.sin θ ^ (2 * k) := by
  have : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
    have := Real.sin_sq_add_cos_sq θ
    linarith
  simp [trv, reg, this, pow_mul]

theorem degree_reg_lt {k p : ℕ} {u : ℝ[X]} (hu : u.degree < p) : (reg k u).degree < (p + 2 * k : ℕ) := by
  rcases eq_or_ne u 0 with h | h
  · subst h
    rw [reg, zero_mul, degree_zero]
    exact WithBot.bot_lt_coe _
  · have h1 : ((1 - X ^ 2 : ℝ[X]) ^ k).natDegree ≤ 2 * k := by
      refine natDegree_pow_le.trans ?_
      have : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree
      nlinarith
    have h2 : u.natDegree < p := (natDegree_lt_iff_degree_lt h).2 hu
    refine lt_of_le_of_lt degree_le_natDegree ?_
    have h3 : (reg k u).natDegree ≤ u.natDegree + 2 * k := natDegree_mul_le.trans (by gcongr)
    exact_mod_cast (by omega : (reg k u).natDegree < p + 2 * k)

/-- The factor `(1 - x²)^k` makes the norm for a Jacobi weight control the norm for the arcsine weight. -/
theorem exists_reg {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) : ∃ (k : ℕ) (c : ℝ), 0 < c ∧
    ∀ u : ℝ[X], ∫ θ in (0 : ℝ)..Real.pi, trv (reg k u) θ ^ 2 ≤ c * normSq (jacobi α β) u := by
  obtain ⟨c, hc, H⟩ := jacobi_ge hα hβ
  set s := max 0 (max α β) with hs
  have hs0 : 0 ≤ s := le_max_left _ _
  obtain ⟨k, hk⟩ := exists_nat_ge (s + 1)
  refine ⟨k, 1 / c, by positivity, fun u => ?_⟩
  rw [integral_trv_sq, normSq, normSq, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have i1 : ∀ (w : ℝ → ℝ), IsWeight w → ∀ q : ℝ[X], ∀ a : ℝ,
      IntegrableOn (fun x => a * (q.eval x ^ 2 * w x)) (Set.Ioo (-1 : ℝ) 1) := fun w hw q a => by
    have h := intervalIntegrable_eval_mul hw (q ^ 2)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at h
    simp only [eval_pow] at h
    exact h.const_mul a
  refine setIntegral_mono_on (i1 _ isWeight_arcsine _ _) (i1 _ (isWeight_jacobi hα hβ) _ _)
    measurableSet_Ioo fun x hx => ?_
  have hy0 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hy1 : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
  set y := 1 - x ^ 2 with hy
  have h1 := H x hx
  rw [← hy] at h1
  have h2 : (y ^ k) ^ 2 / √y ≤ y ^ s := by
    rw [Real.sqrt_eq_rpow, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_sub hy0]
    refine Real.rpow_le_rpow_of_exponent_ge hy0 hy1 ?_
    push_cast
    linarith
  have e : Real.pi * ((reg k u).eval x ^ 2 * arcsine x) = u.eval x ^ 2 * ((y ^ k) ^ 2 / √y) := by
    have hpi := Real.pi_pos
    have : 0 < √y := Real.sqrt_pos.2 hy0
    simp only [reg, arcsine, eval_mul, eval_pow, eval_sub, eval_one, eval_X, ← hy]
    field_simp
  rw [e, one_div, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← div_eq_inv_mul, le_div_iff₀ hc]
  calc _ ≤ y ^ s * c := mul_le_mul_of_nonneg_right h2 hc.le
    _ ≤ _ := by rw [mul_comm]; exact h1

/-- The powers of `n` in the choice of the window. -/
theorem scales {b L : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (b / 8)) atTop atTop ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ (b / 8) * ((n : ℝ) ^ (b / 8) / n)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ (b / 8) *
      (n * (L * ((n : ℝ) ^ (b / 8) * ((n : ℝ) ^ (b / 8) / n)) ^ b *
        ((n : ℝ) ^ (b / 8) * ((n : ℝ) ^ (b / 8) / n))))) atTop (𝓝 0) := by
  have hW : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ (b / 8) * ((n : ℝ) ^ (b / 8) / n) = (n : ℝ) ^ (-(1 - b / 4)) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [mul_div_assoc', ← Real.rpow_add hn0]
    nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_sub hn0]
    congr 1
    ring
  refine ⟨(tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop, ?_, ?_⟩
  · refine ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - b / 4)).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hW n hn, Function.comp]
  · have h1 : 0 < b - b / 8 * (3 + 2 * b) := by nlinarith
    have h2 := ((tendsto_rpow_neg_atTop h1).comp tendsto_natCast_atTop_atTop).const_mul L
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hW n hn, Function.comp, ← Real.rpow_mul hn0.le]
    have e : (n : ℝ) ^ (b / 8) * (n * (L * (n : ℝ) ^ (-(1 - b / 4) * b) * (n : ℝ) ^ (-(1 - b / 4)))) =
        L * ((n : ℝ) ^ (b / 8) * (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 - b / 4) * b) * (n : ℝ) ^ (-(1 - b / 4))) := by
      rw [Real.rpow_one]
      ring
    rw [e, ← Real.rpow_add hn0, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
    congr 2
    ring

/-- A power of `n` times `exp(-δ n^e)`. -/
theorem tendsto_pow_mul_exp {e δ : ℝ} (he : 0 < e) (hδ : 0 < δ) (a K : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ e * (K * Real.exp (a * Real.log n) * Real.exp (1 - δ * (n : ℝ) ^ e)))
      atTop (𝓝 0) := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((a + e) / e) δ hδ).comp
    ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop)).const_mul (K * Real.exp 1)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp]
  rw [← Real.rpow_mul hn0.le, mul_div_cancel₀ _ he.ne', Real.rpow_add hn0, sub_eq_add_neg, Real.exp_add,
    Real.rpow_def_of_pos hn0 a, mul_comm (Real.log n) a, neg_mul]
  ring

end

end ExponentialWindow
