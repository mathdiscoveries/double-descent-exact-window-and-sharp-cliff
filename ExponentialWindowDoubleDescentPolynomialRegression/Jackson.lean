/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.ChebKernel
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Approximation of Lipschitz functions of the angle

The theorem of Jackson in the form used in section 5.4 of the written proof: a function of the angle
with the Lipschitz constant `K` on `[0, π]` is approximated by a polynomial in `cos θ` of degree less
than `2m` up to `C K/m`. The proof uses the square of the kernel `(sin(mu/2)/sin(u/2))²`, which is
a polynomial in `cos u`. The same polynomial serves as a cut-off in section 6.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

theorem exists_fejer (m : ℕ) : ∃ Q : ℝ[X], (1 - X) * Q = 1 - Polynomial.Chebyshev.T ℝ m := by
  have h : (X - Polynomial.C 1) ∣ Polynomial.Chebyshev.T ℝ m - 1 := by
    rw [dvd_iff_isRoot]
    simp
  obtain ⟨Q, hQ⟩ := h
  refine ⟨Q, ?_⟩
  rw [Polynomial.C_1] at hQ
  linear_combination hQ

/-- The polynomial `(1 - T_m)/(1 - X)`, whose value at `cos u` is `(sin(mu/2)/sin(u/2))²`. -/
def fejP (m : ℕ) : ℝ[X] := Classical.choose (exists_fejer m)

theorem fejP_spec (m : ℕ) : (1 - X) * fejP m = 1 - Polynomial.Chebyshev.T ℝ m :=
  Classical.choose_spec (exists_fejer m)

theorem fejP_eval (m : ℕ) (u : ℝ) : (1 - Real.cos u) * (fejP m).eval (Real.cos u) = 1 - Real.cos (m * u) := by
  have h := congrArg (Polynomial.eval (Real.cos u)) (fejP_spec m)
  simpa [Polynomial.Chebyshev.T_real_cos] using h

theorem natDegree_fejP (m : ℕ) (hm : 1 ≤ m) : (fejP m).natDegree + 1 ≤ m := by
  by_cases h0 : fejP m = 0
  · rw [h0]; simpa using hm
  have h1 : (1 - X : ℝ[X]).natDegree = 1 := by
    rw [← natDegree_neg, neg_sub, ← Polynomial.C_1, natDegree_X_sub_C]
  have h2 : (1 - X : ℝ[X]) ≠ 0 := fun h => by rw [h] at h1; simp at h1
  have h3 := congrArg natDegree (fejP_spec m)
  rw [natDegree_mul h2 h0, h1] at h3
  have h4 : (1 - Polynomial.Chebyshev.T ℝ m : ℝ[X]).natDegree ≤ m := by
    refine (natDegree_sub_le _ _).trans ?_
    rw [natDegree_one]
    have := Polynomial.Chebyshev.natDegree_T ℝ (m : ℤ)
    rw [this]
    simp
  lia

theorem one_sub_cos_eq (u : ℝ) : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
  have h := Real.cos_two_mul (u / 2)
  have h2 := Real.sin_sq_add_cos_sq (u / 2)
  rw [show 2 * (u / 2) = u by ring] at h
  linarith

theorem fejP_eval' (m : ℕ) (u : ℝ) : Real.sin (u / 2) ^ 2 * (fejP m).eval (Real.cos u) = Real.sin (m * u / 2) ^ 2 := by
  have h := fejP_eval m u
  rw [one_sub_cos_eq, one_sub_cos_eq] at h
  linarith

theorem abs_sin_nat_mul_le' (m : ℕ) (x : ℝ) : |Real.sin (m * x)| ≤ m * |Real.sin x| := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [add_mul, one_mul, Real.sin_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [Real.abs_cos_le_one x, Real.abs_cos_le_one (m * x), abs_nonneg (Real.sin (m * x)),
      abs_nonneg (Real.sin x)]

theorem fejP_nonneg (m : ℕ) {u : ℝ} (hu : Real.sin (u / 2) ≠ 0) : 0 ≤ (fejP m).eval (Real.cos u) := by
  have h := fejP_eval' m u
  have h1 : 0 < Real.sin (u / 2) ^ 2 := by positivity
  by_contra h2
  push Not at h2
  nlinarith [sq_nonneg (Real.sin (m * u / 2))]

theorem fejP_le_sq (m : ℕ) {u : ℝ} (hu : Real.sin (u / 2) ≠ 0) : (fejP m).eval (Real.cos u) ≤ (m : ℝ) ^ 2 := by
  have h := fejP_eval' m u
  have h1 : 0 < Real.sin (u / 2) ^ 2 := by positivity
  have h2 := abs_sin_nat_mul_le' m (u / 2)
  have h3 : Real.sin (m * u / 2) ^ 2 ≤ (m : ℝ) ^ 2 * Real.sin (u / 2) ^ 2 := by
    rw [show (m : ℝ) * u / 2 = m * (u / 2) by ring, ← sq_abs, ← sq_abs (Real.sin (u / 2)), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [← h, mul_comm] at h3
  exact le_of_mul_le_mul_right h3 h1

theorem fejP_le_div (m : ℕ) {u : ℝ} (hu : Real.sin (u / 2) ≠ 0) :
    (fejP m).eval (Real.cos u) ≤ 1 / Real.sin (u / 2) ^ 2 := by
  have h := fejP_eval' m u
  have h1 : 0 < Real.sin (u / 2) ^ 2 := by positivity
  rw [le_div_iff₀ h1, mul_comm, h]
  exact Real.sin_sq_le_one _

theorem fejP_ge (m : ℕ) (hm : 1 ≤ m) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ Real.pi / m) :
    (2 * m / Real.pi) ^ 2 ≤ (fejP m).eval (Real.cos u) := by
  have hpi := Real.pi_pos
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hu1 : m * u ≤ Real.pi := by rwa [le_div_iff₀ (by linarith), mul_comm] at hu
  have hu2 : u ≤ Real.pi := by nlinarith
  have h := fejP_eval' m u
  have hs : 0 < Real.sin (u / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1 : Real.sin (u / 2) ≤ u / 2 := Real.sin_le (by linarith)
  have h2 : 2 / Real.pi * (m * u / 2) ≤ Real.sin (m * u / 2) :=
    Real.mul_le_sin (by positivity) (by linarith)
  have h3 : (2 / Real.pi * (m * u / 2)) ^ 2 ≤ Real.sin (m * u / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  rw [← h] at h3
  have h4 : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := pow_le_pow_left₀ hs.le h1 2
  have h5 : 0 ≤ (fejP m).eval (Real.cos u) := fejP_nonneg m hs.ne'
  have h6 : (2 / Real.pi * (m * u / 2)) ^ 2 ≤ (u / 2) ^ 2 * (fejP m).eval (Real.cos u) :=
    h3.trans (mul_le_mul_of_nonneg_right h4 h5)
  have h7 : (2 / Real.pi * (m * u / 2)) ^ 2 = (u / 2) ^ 2 * (2 * m / Real.pi) ^ 2 := by ring
  rw [h7] at h6
  exact le_of_mul_le_mul_left h6 (by positivity)

/-- The sum of the values of a polynomial at `cos(θ - t)` and `cos(θ + t)`. -/
theorem comb_cheb_sum {p : ℕ} (c : Fin p → ℝ) (θ t : ℝ) :
    (comb chebOrth p c).eval (Real.cos (θ - t)) + (comb chebOrth p c).eval (Real.cos (θ + t)) =
      ∑ k, 2 * c k * (chebOrth k).eval (Real.cos θ) * Real.cos (k * t) := by
  have h : ∀ k : ℕ, (chebOrth k).eval (Real.cos (θ - t)) + (chebOrth k).eval (Real.cos (θ + t)) =
      2 * (chebOrth k).eval (Real.cos θ) * Real.cos (k * t) := fun k => by
    rw [eval_chebOrth_cos, eval_chebOrth_cos, eval_chebOrth_cos]
    split_ifs with hk
    · simp [hk]; norm_num
    · rw [mul_sub, mul_add, Real.cos_sub, Real.cos_add]
      ring
  simp only [comb_apply, eval_finsetSum, eval_mul, eval_C]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_add, h]
  ring

theorem sin_half_facts {θ t : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) (ht : t ∈ Set.Icc 0 Real.pi) (hne : t ≠ θ) :
    0 < |t - θ| ∧ (|t - θ| / Real.pi) ^ 2 ≤ Real.sin ((θ - t) / 2) ^ 2 ∧
      (|t - θ| / Real.pi) ^ 2 ≤ Real.sin ((θ + t) / 2) ^ 2 := by
  have hpi := Real.pi_pos
  have h0 : 0 < |t - θ| := abs_pos.2 (sub_ne_zero.2 hne)
  have h1 : |t - θ| ≤ Real.pi := abs_le.2 ⟨by linarith [hθ.2, ht.1], by linarith [hθ.1, ht.2]⟩
  have h2 : 2 / Real.pi * (|t - θ| / 2) ≤ Real.sin (|t - θ| / 2) := Real.mul_le_sin (by positivity) (by linarith)
  have h3 : Real.sin (|t - θ| / 2) ^ 2 = Real.sin ((θ - t) / 2) ^ 2 := by
    rcases abs_cases (t - θ) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · rw [show (θ - t) / 2 = -((t - θ) / 2) by ring, Real.sin_neg, neg_sq]
    · rw [neg_sub]
  have h4 : (|t - θ| / Real.pi) ^ 2 ≤ Real.sin ((θ - t) / 2) ^ 2 := by
    rw [← h3]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    calc |t - θ| / Real.pi = 2 / Real.pi * (|t - θ| / 2) := by ring
      _ ≤ _ := h2
  refine ⟨h0, h4, h4.trans ?_⟩
  have h5 : 0 ≤ Real.sin θ * Real.sin t :=
    mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
  have h6 := one_sub_cos_eq (θ - t)
  have h7 := one_sub_cos_eq (θ + t)
  rw [Real.cos_sub] at h6
  rw [Real.cos_add] at h7
  linarith

theorem jackson_kernel_le {y v : ℝ} (hy : 0 ≤ y) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hv : v * y ^ 4 ≤ Real.pi ^ 4) :
    y * v ≤ 2 * Real.pi ^ 4 / (1 + y ^ 2) := by
  have hpi := Real.pi_gt_three
  have hpi4 : 1 ≤ Real.pi ^ 4 := one_le_pow₀ (by linarith)
  rw [le_div_iff₀ (by positivity)]
  rcases le_total y 1 with h | h
  · have h1 : y * v ≤ 1 := mul_le_one₀ h hv0 hv1
    have h2 : y ^ 2 ≤ 1 := pow_le_one₀ hy h
    nlinarith [mul_nonneg hy hv0]
  · have h1 : y ≤ y ^ 4 := by
      calc y = y ^ 1 := (pow_one y).symm
        _ ≤ y ^ 4 := pow_le_pow_right₀ h (by norm_num)
    have h2 : y ^ 3 ≤ y ^ 4 := pow_le_pow_right₀ h (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h1 hv0
    have h4 := mul_le_mul_of_nonneg_left h2 hv0
    nlinarith

/-- The bound for the kernel of the proof. -/
theorem fejP_sq_le (m : ℕ) (hm : 1 ≤ m) {u δ : ℝ} (hδ : 0 < δ) (h : (δ / Real.pi) ^ 2 ≤ Real.sin (u / 2) ^ 2) :
    0 ≤ (fejP m).eval (Real.cos u) ^ 2 ∧
      δ * (fejP m).eval (Real.cos u) ^ 2 ≤ (m : ℝ) ^ 3 * (2 * Real.pi ^ 4 / (1 + (m * δ) ^ 2)) := by
  have hpi := Real.pi_pos
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hs2 : 0 < Real.sin (u / 2) ^ 2 := lt_of_lt_of_le (by positivity) h
  have hs : Real.sin (u / 2) ≠ 0 := fun h0 => by rw [h0] at hs2; simp at hs2
  set J := (fejP m).eval (Real.cos u) with hJ
  have h0 : 0 ≤ J := fejP_nonneg m hs
  have h1 : J ≤ (m : ℝ) ^ 2 := fejP_le_sq m hs
  have h2 : J * δ ^ 2 ≤ Real.pi ^ 2 := by
    have h3 := fejP_le_div m hs
    rw [← hJ, le_div_iff₀ hs2] at h3
    have h4 := (mul_le_mul_of_nonneg_left h h0).trans h3
    rw [div_pow, mul_div_assoc', div_le_one (by positivity)] at h4
    exact h4
  refine ⟨sq_nonneg _, ?_⟩
  have h5 := jackson_kernel_le (y := m * δ) (v := J ^ 2 / (m : ℝ) ^ 4) (by positivity) (by positivity) ?_ ?_
  · calc δ * J ^ 2 = (m : ℝ) ^ 3 * (m * δ * (J ^ 2 / (m : ℝ) ^ 4)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
  · rw [div_le_one (by positivity)]
    calc J ^ 2 ≤ ((m : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = (m : ℝ) ^ 4 := by ring
  · calc J ^ 2 / (m : ℝ) ^ 4 * (m * δ) ^ 4 = (J * δ ^ 2) ^ 2 := by field_simp
      _ ≤ (Real.pi ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = Real.pi ^ 4 := by ring

theorem integral_cos_nat (k : ℕ) : ∫ t in (0 : ℝ)..Real.pi, Real.cos (k * t) = if k = 0 then Real.pi else 0 := by
  split_ifs with hk
  · simp [hk]
  · have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hk0, integral_cos]
    simp [Real.sin_nat_mul_pi]

/-- Jackson's theorem for a function of the angle on `[0, π]`. -/
theorem jackson {F : ℝ → ℝ} (hF : Continuous F) {K : ℝ} (hK : 0 ≤ K)
    (hL : ∀ s ∈ Set.Icc 0 Real.pi, ∀ t ∈ Set.Icc 0 Real.pi, |F s - F t| ≤ K * |s - t|) {m : ℕ} (hm : 1 ≤ m) :
    ∃ E : ℝ[X], E.degree < ((2 * m : ℕ) : WithBot ℕ) ∧
      ∀ θ ∈ Set.Icc 0 Real.pi, |E.eval (Real.cos θ) - F θ| ≤ 4 * Real.pi ^ 5 * K / m := by
  have hpi := Real.pi_pos
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hdeg : (fejP m ^ 2).degree < ((2 * m : ℕ) : WithBot ℕ) := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    have h1 := natDegree_fejP m hm
    have h2 := natDegree_pow_le (p := fejP m) (n := 2)
    exact_mod_cast (by lia : (fejP m ^ 2).natDegree < 2 * m)
  obtain ⟨c, hc⟩ := exists_comb isWeight_arcsine isOrthonormal_chebOrth hdeg
  set S : ℝ → ℝ → ℝ := fun θ t => (fejP m).eval (Real.cos (θ - t)) ^ 2 + (fejP m).eval (Real.cos (θ + t)) ^ 2
    with hS
  have hS1 : ∀ θ t, S θ t = ∑ k : Fin (2 * m), 2 * c k * (chebOrth k).eval (Real.cos θ) * Real.cos (k * t) :=
    fun θ t => by
      rw [← comb_cheb_sum, hc]
      simp only [hS, eval_pow]
  have hScont : ∀ θ, Continuous (S θ) := fun θ => by
    simp only [hS]
    fun_prop
  set Z := 2 * c ⟨0, by lia⟩ * Real.pi with hZ
  have hSint : ∀ θ, ∫ t in (0 : ℝ)..Real.pi, S θ t = Z := fun θ => by
    simp only [hS1]
    rw [intervalIntegral.integral_finsetSum fun k _ =>
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [intervalIntegral.integral_const_mul, integral_cos_nat]
    rw [Finset.sum_eq_single ⟨0, by lia⟩]
    · simp [chebOrth_zero, hZ]
    · intro k _ hk
      rw [ite_eq_right, mul_zero]
      intro h
      exact hk (Fin.ext h)
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hZ3 : (m : ℝ) ^ 3 ≤ Z := by
    have hle : Real.pi / m ≤ Real.pi := div_le_self hpi.le (by exact_mod_cast hm)
    have h1 : ∫ t in (0 : ℝ)..(Real.pi / m), 2 * ((2 * m / Real.pi) ^ 2) ^ 2 ≤ ∫ t in (0 : ℝ)..(Real.pi / m), S 0 t := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo (by positivity) (by simp)
        ((hScont 0).intervalIntegrable _ _) fun t ht => ?_
      have h2 := pow_le_pow_left₀ (by positivity) (fejP_ge m hm ht.1 ht.2.le) 2
      simp only [hS]
      rw [zero_sub, Real.cos_neg, zero_add]
      linarith
    have h2 : ∫ t in (0 : ℝ)..(Real.pi / m), S 0 t ≤ ∫ t in (0 : ℝ)..Real.pi, S 0 t := by
      refine intervalIntegral.integral_mono_interval le_rfl (by positivity) hle
        (Eventually.of_forall fun t => ?_) ((hScont 0).intervalIntegrable _ _)
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [hSint, ] at h2
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    have h3 : Real.pi / m * (2 * ((2 * m / Real.pi) ^ 2) ^ 2) = 32 / Real.pi ^ 3 * (m : ℝ) ^ 3 := by
      field_simp
      ring
    have h4 : 1 ≤ 32 / Real.pi ^ 3 := by
      rw [one_le_div (by positivity)]
      calc Real.pi ^ 3 ≤ 3.15 ^ 3 := pow_le_pow_left₀ hpi.le Real.pi_lt_d2.le 3
        _ ≤ 32 := by norm_num
    have h5 : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
    rw [h3] at h1
    nlinarith
  have hZ0 : 0 < Z := lt_of_lt_of_le (by positivity) hZ3
  refine ⟨comb chebOrth (2 * m) fun k => Z⁻¹ * (2 * c k * ∫ t in (0 : ℝ)..Real.pi, F t * Real.cos (k * t)),
    degree_comb_lt isOrthonormal_chebOrth _, fun θ hθ => ?_⟩
  have hE : (comb chebOrth (2 * m) fun k => Z⁻¹ * (2 * c k * ∫ t in (0 : ℝ)..Real.pi, F t * Real.cos (k * t))).eval
      (Real.cos θ) = Z⁻¹ * ∫ t in (0 : ℝ)..Real.pi, F t * S θ t := by
    have h1 : ∀ t, F t * S θ t = ∑ k : Fin (2 * m), 2 * c k * (chebOrth k).eval (Real.cos θ) *
        (F t * Real.cos (k * t)) := fun t => by
      rw [hS1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [h1]
    rw [intervalIntegral.integral_finsetSum fun k _ =>
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [intervalIntegral.integral_const_mul, comb_apply, eval_finsetSum, eval_mul, eval_C]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hdiff : (comb chebOrth (2 * m) fun k => Z⁻¹ * (2 * c k * ∫ t in (0 : ℝ)..Real.pi, F t * Real.cos (k * t))).eval
      (Real.cos θ) - F θ = Z⁻¹ * ∫ t in (0 : ℝ)..Real.pi, (F t - F θ) * S θ t := by
    have s1 : IntervalIntegrable (fun t => F t * S θ t) volume 0 Real.pi := (hF.mul (hScont θ)).intervalIntegrable _ _
    have s2 : IntervalIntegrable (fun t => F θ * S θ t) volume 0 Real.pi :=
      (continuous_const.mul (hScont θ)).intervalIntegrable _ _
    simp only [sub_mul]
    rw [hE, intervalIntegral.integral_sub s1 s2, intervalIntegral.integral_const_mul, hSint]
    field_simp
  have hbound : |∫ t in (0 : ℝ)..Real.pi, (F t - F θ) * S θ t| ≤
      ∫ t in (0 : ℝ)..Real.pi, K * (2 * ((m : ℝ) ^ 3 * (2 * Real.pi ^ 4))) * (1 + (m * t - m * θ) ^ 2)⁻¹ := by
    have hc2 : Continuous fun t : ℝ => K * (2 * ((m : ℝ) ^ 3 * (2 * Real.pi ^ 4))) * (1 + (m * t - m * θ) ^ 2)⁻¹ := by
      refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun t => by positivity)
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hpi.le ?_ (hc2.intervalIntegrable _ _)
    have h1 : ∀ᵐ t : ℝ, t ≠ θ := by simp [ae_iff, measure_singleton]
    filter_upwards [h1] with t ht ht'
    have ht'' : t ∈ Set.Icc 0 Real.pi := ⟨ht'.1.le, ht'.2⟩
    obtain ⟨h2, h3, h4⟩ := sin_half_facts hθ ht'' ht
    obtain ⟨a1, a2⟩ := fejP_sq_le m hm h2 h3
    obtain ⟨b1, b2⟩ := fejP_sq_le m hm h2 h4
    have h5 := hL t ht'' θ hθ
    have h6 : (m * |t - θ|) ^ 2 = (m * t - m * θ) ^ 2 := by
      rw [mul_pow, sq_abs]
      ring
    rw [h6, div_eq_mul_inv] at a2 b2
    have h7 : 0 ≤ S θ t := add_nonneg a1 b1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h7]
    calc |F t - F θ| * S θ t ≤ K * |t - θ| * S θ t := mul_le_mul_of_nonneg_right h5 h7
      _ = K * (|t - θ| * (fejP m).eval (Real.cos (θ - t)) ^ 2 + |t - θ| * (fejP m).eval (Real.cos (θ + t)) ^ 2) := by
        simp only [hS]
        ring
      _ ≤ K * ((m : ℝ) ^ 3 * (2 * Real.pi ^ 4 * (1 + (m * t - m * θ) ^ 2)⁻¹) +
            (m : ℝ) ^ 3 * (2 * Real.pi ^ 4 * (1 + (m * t - m * θ) ^ 2)⁻¹)) :=
        mul_le_mul_of_nonneg_left (add_le_add a2 b2) hK
      _ = _ := by ring
  have hatan : ∫ t in (0 : ℝ)..Real.pi, (1 + (m * t - m * θ) ^ 2)⁻¹ ≤ Real.pi / m := by
    rw [intervalIntegral.integral_comp_mul_sub (fun x : ℝ => (1 + x ^ 2)⁻¹) hm0.ne', integral_inv_one_add_sq,
      smul_eq_mul, ← div_eq_inv_mul]
    refine div_le_div_of_nonneg_right ?_ hm0.le
    linarith [Real.arctan_lt_pi_div_two (m * Real.pi - m * θ), Real.neg_pi_div_two_lt_arctan (m * 0 - m * θ)]
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.2 hZ0)]
  rw [intervalIntegral.integral_const_mul] at hbound
  have h8 : |∫ t in (0 : ℝ)..Real.pi, (F t - F θ) * S θ t| ≤
      K * (2 * ((m : ℝ) ^ 3 * (2 * Real.pi ^ 4))) * (Real.pi / m) :=
    hbound.trans (mul_le_mul_of_nonneg_left hatan (by positivity))
  rw [← div_eq_inv_mul, div_le_iff₀ hZ0]
  refine h8.trans ?_
  calc K * (2 * ((m : ℝ) ^ 3 * (2 * Real.pi ^ 4))) * (Real.pi / m) = 4 * Real.pi ^ 5 * K / m * (m : ℝ) ^ 3 := by
        field_simp
        ring
    _ ≤ 4 * Real.pi ^ 5 * K / m * Z := mul_le_mul_of_nonneg_left hZ3 (by positivity)

end

end ExponentialWindow
