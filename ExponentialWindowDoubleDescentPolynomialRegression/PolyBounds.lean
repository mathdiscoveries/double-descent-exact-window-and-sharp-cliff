/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Fit
public import ExponentialWindowDoubleDescentPolynomialRegression.JacobiSpec
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Bounds for polynomials: Markov's inequality and the norms of (3.1)

Markov's inequality on an interval comes from the extremal property of the Chebyshev polynomials in
Mathlib. With it the maximum of a polynomial over `[-1, 1]` is at most a power of the degree times its
norm in `L²(w)`. This is (3.1) of the written proof, without the bounds for Jacobi polynomials quoted
there. The bounds before (3.1) are adapted from the Lean package of our earlier result on equispaced
nodes.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-! ## Markov's inequality -/

theorem abs_deriv_one_le {q : ℝ[X]} {d : ℕ} (hd : q.natDegree ≤ d) {B : ℝ}
    (hB : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |q.eval x| ≤ B) : |q.derivative.eval 1| ≤ d ^ 2 * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨by norm_num, zero_le_one⟩)
  have key : ∀ q : ℝ[X], q.natDegree ≤ d → ∀ B' : ℝ, 0 < B' →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |q.eval x| ≤ B') → q.derivative.eval 1 ≤ d ^ 2 * B' := by
    intro q hd B' hB' h
    have h1 := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (n := d)
      (P := C B'⁻¹ * q) (k := 1) le_rfl ((degree_le_iff_coeff_zero _ _).2 fun m hm => by
        rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by exact_mod_cast hm)),
          mul_zero]) fun x hx => by
        rw [eval_mul, eval_C, abs_mul, abs_of_pos (inv_pos.2 hB'), inv_mul_le_iff₀ hB', mul_one]
        exact h x hx
    rw [Function.iterate_one, derivative_C_mul, eval_mul, eval_C, Chebyshev.derivative_T_eval_one,
      inv_mul_le_iff₀ hB'] at h1
    push_cast at h1
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hpos : 0 < B + ε / (d ^ 2 + 1) := by positivity
  have hle : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |q.eval x| ≤ B + ε / (d ^ 2 + 1) := fun x hx =>
    (hB x hx).trans (by linarith [show 0 < ε / ((d : ℝ) ^ 2 + 1) by positivity])
  have h1 := key q hd _ hpos hle
  have h2 := key (-q) (by rwa [natDegree_neg]) _ hpos fun x hx => by
    rw [eval_neg, abs_neg]
    exact hle x hx
  rw [derivative_neg, eval_neg] at h2
  have h3 : (d : ℝ) ^ 2 * (B + ε / (d ^ 2 + 1)) ≤ d ^ 2 * B + ε := by
    have h4 : (d : ℝ) ^ 2 * (ε / (d ^ 2 + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Markov's inequality on an interval, with the factor `4` in place of `2`. -/
theorem abs_deriv_le {q : ℝ[X]} {d : ℕ} (hd : q.natDegree ≤ d) {a b B : ℝ} (hab : a < b)
    (hB : ∀ x ∈ Set.Icc a b, |q.eval x| ≤ B) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |q.derivative.eval x| ≤ 4 * d ^ 2 * B / (b - a) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x hx)
  obtain ⟨e, he, hl⟩ : ∃ e ∈ Set.Icc a b, (b - a) / 2 ≤ |x - e| := by
    rcases le_total ((a + b) / 2) x with h | h
    · exact ⟨a, ⟨le_rfl, hab.le⟩, by rw [abs_of_nonneg (by linarith)]; linarith⟩
    · exact ⟨b, ⟨hab.le, le_rfl⟩, by rw [abs_of_nonpos (by linarith)]; linarith⟩
  set P : ℝ[X] := q.comp (C ((x + e) / 2) + C ((x - e) / 2) * X) with hP
  have hdeg : P.natDegree ≤ d := by
    refine natDegree_comp_le.trans ?_
    have h1 : (C ((x + e) / 2) + C ((x - e) / 2) * X : ℝ[X]).natDegree ≤ 1 := by
      rw [add_comm]
      exact natDegree_linear_le
    calc _ ≤ q.natDegree * 1 := Nat.mul_le_mul_left _ h1
      _ ≤ d := by rwa [mul_one]
  have h1 := abs_deriv_one_le hdeg (B := B) fun y hy => by
    rw [hP, eval_comp]
    refine hB _ ?_
    simp only [eval_add, eval_mul, eval_C, eval_X]
    have h2 : (x + e) / 2 + (x - e) / 2 * y = (1 + y) / 2 * x + (1 - y) / 2 * e := by ring
    rw [h2]
    have h3 := hy.1
    have h4 := hy.2
    exact ⟨by nlinarith [hx.1, he.1], by nlinarith [hx.2, he.2]⟩
  have h2 : P.derivative.eval 1 = (x - e) / 2 * q.derivative.eval x := by
    rw [hP, derivative_comp]
    simp only [eval_mul, eval_comp, eval_add, eval_C, eval_X, derivative_add, derivative_C,
      derivative_mul, derivative_X, zero_mul, zero_add, mul_one]
    congr 2
    ring
  rw [h2, abs_mul, abs_div, abs_two] at h1
  rw [le_div_iff₀ (by linarith)]
  have h3 := abs_nonneg (q.derivative.eval x)
  nlinarith

/-- If `u = (X - a) v`, then `|v|` is at most the maximum of `|u'|`. -/
theorem abs_div_le {u v : ℝ[X]} {a K : ℝ} (h : u = (X - C a) * v) {s : Set ℝ} (hs : Convex ℝ s)
    (ha : a ∈ s) (hK : ∀ x ∈ s, |u.derivative.eval x| ≤ K) {x : ℝ} (hx : x ∈ s) :
    |v.eval x| ≤ K := by
  rcases eq_or_ne x a with rfl | hne
  · have h1 := hK x hx
    rwa [h, derivative_mul, eval_add, eval_mul, eval_mul, eval_sub, eval_X, eval_C, sub_self,
      zero_mul, add_zero, derivative_sub, derivative_X, derivative_C, sub_zero, eval_one,
      one_mul] at h1
  · have h1 := hs.norm_image_sub_le_of_norm_deriv_le (f := fun y => u.eval y) (C := K)
      (fun y _ => u.differentiableAt) (fun y hy => by
        rw [Polynomial.deriv, Real.norm_eq_abs]
        exact hK y hy) ha hx
    have h2 : ∀ y, u.eval y = (y - a) * v.eval y := fun y => by
      rw [h, eval_mul, eval_sub, eval_X, eval_C]
    rw [h2, h2, sub_self, zero_mul, sub_zero, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_comm] at h1
    exact le_of_mul_le_mul_right h1 (abs_pos.2 (sub_ne_zero.2 hne))

/-! ## The norm of `L²(w)` and the maximum -/

theorem jacobi_ge {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) : ∃ c : ℝ, 0 < c ∧
    ∀ x ∈ Set.Ioo (-1 : ℝ) 1, c * (1 - x ^ 2) ^ (max 0 (max α β)) ≤ jacobi α β x := by
  set s := max 0 (max α β) with hs
  have hI := integral_jac_pos hα hβ
  refine ⟨2 ^ (α - s) * 2 ^ (β - s) / ∫ t in (-1 : ℝ)..1, jac α β t, by positivity,
    fun x hx => ?_⟩
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have h2 : 0 < 1 + x := by linarith [hx.1]
  have hα' : α - s ≤ 0 := sub_nonpos.2 ((le_max_left _ _).trans (le_max_right _ _))
  have hβ' : β - s ≤ 0 := sub_nonpos.2 ((le_max_right _ _).trans (le_max_right _ _))
  have h3 := Real.rpow_le_rpow_of_nonpos h1 (show 1 - x ≤ 2 by linarith [hx.1]) hα'
  have h4 := Real.rpow_le_rpow_of_nonpos h2 (show 1 + x ≤ 2 by linarith [hx.2]) hβ'
  rw [jacobi_eq, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hI.le
  have h5 : (1 - x ^ 2) ^ s = (1 - x) ^ s * (1 + x) ^ s := by
    rw [← Real.mul_rpow h1.le h2.le]
    congr 1
    ring
  have h6 : jac α β x = ((1 - x) ^ (α - s) * (1 + x) ^ (β - s)) * ((1 - x) ^ s * (1 + x) ^ s) := by
    rw [jac, Real.rpow_sub h1, Real.rpow_sub h2]
    field_simp
  rw [h5, h6]
  gcongr

/-- The square of the maximum is at most a power of the degree times the squared norm. -/
theorem sq_sup_le {w : ℝ → ℝ} (hw : IsWeight w) {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    (h1 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, c * (1 - x ^ 2) ^ s ≤ w x) {q : ℝ[X]} {d : ℕ} (hd0 : 1 ≤ d)
    (hd : q.natDegree ≤ d) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    q.eval x ^ 2 * (c * (1 / (16 * (d : ℝ) ^ 2)) ^ (s + 1)) ≤ 4 * normSq w q := by
  have hp0 : (0 : ℝ) < d := by exact_mod_cast hd0
  have hp1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, by norm_num⟩ (q.continuous.abs.continuousOn)
  set B := |q.eval x₀| with hB
  have hBle : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |q.eval y| ≤ B := fun y hy => hmax hy
  have hB0 : 0 ≤ B := abs_nonneg _
  set ℓ := 1 / (4 * (d : ℝ) ^ 2) with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  have hℓ1 : ℓ ≤ 1 / 4 := by
    rw [hℓ, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- near the maximum the polynomial is at least half of it
  have hnear : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |y - x₀| ≤ ℓ → B / 2 ≤ |q.eval y| := fun y hy hd' => by
    have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le (f := fun y => q.eval y)
      (C := 2 * d ^ 2 * B) (fun y _ => q.differentiableAt) (fun y hy => by
        rw [Polynomial.deriv, Real.norm_eq_abs]
        refine (abs_deriv_le hd (by norm_num) hBle hy).trans (le_of_eq ?_)
        ring) hy hx₀
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm x₀ y] at h
    have h2 : 2 * (d : ℝ) ^ 2 * B * |y - x₀| ≤ B / 2 := by
      calc _ ≤ 2 * (d : ℝ) ^ 2 * B * ℓ := by gcongr
        _ = B / 2 := by rw [hℓ]; field_simp; ring
    have h3 := abs_sub_abs_le_abs_sub (q.eval x₀) (q.eval y)
    linarith
  -- an interval of length `ℓ / 2` near `x₀` where `1 - y²` is not small
  obtain ⟨u, hu1, hu2, hu3⟩ : ∃ u : ℝ, -1 + ℓ / 2 ≤ u ∧ u + ℓ / 2 ≤ 1 - ℓ / 2 ∧
      ∀ y ∈ Set.Ioo u (u + ℓ / 2), |y - x₀| ≤ ℓ := by
    rcases le_total x₀ 0 with h | h
    · refine ⟨x₀ + ℓ / 2, by linarith [hx₀.1], by linarith, fun y hy => ?_⟩
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    · refine ⟨x₀ - ℓ, by linarith, by linarith [hx₀.2], fun y hy => ?_⟩
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
  have hsub : Set.Ioo u (u + ℓ / 2) ⊆ Set.Ioo (-1 : ℝ) 1 := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hint : IntegrableOn (fun x => q.eval x ^ 2 * w x) (Set.Ioo (-1 : ℝ) 1) := by
    have h := intervalIntegrable_eval_mul hw (q ^ 2)
    simp only [eval_pow] at h
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).1 h
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] fun x => q.eval x ^ 2 * w x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hm
    have : 0 ≤ (1 - y ^ 2) ^ s := Real.rpow_nonneg (by nlinarith [hm.1, hm.2]) _
    exact mul_nonneg (sq_nonneg _) (le_trans (by positivity) (h1 y hm))
  have hlow : (B / 2) ^ 2 * (c * (ℓ / 4) ^ s) * (ℓ / 2) ≤ normSq w q := by
    rw [normSq, intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
    refine le_trans ?_ (setIntegral_mono_set hint hnn (Eventually.of_forall hsub))
    have hv : (volume : Measure ℝ).real (Set.Ioo u (u + ℓ / 2)) = ℓ / 2 := by
      rw [Real.volume_real_Ioo_of_le (by linarith)]; ring
    calc _ = ∫ _ in Set.Ioo u (u + ℓ / 2), (B / 2) ^ 2 * (c * (ℓ / 4) ^ s) := by
          rw [setIntegral_const, hv, smul_eq_mul]; ring
      _ ≤ _ := by
          refine setIntegral_mono_on (continuous_const.integrableOn_Icc.mono_set
            Set.Ioo_subset_Icc_self) (hint.mono_set hsub) measurableSet_Ioo fun y hm => ?_
          have hy2 := hsub hm
          have h3 := hnear y ⟨hy2.1.le, hy2.2.le⟩ (hu3 y hm)
          have h4 : (B / 2) ^ 2 ≤ q.eval y ^ 2 := by
            rw [← sq_abs (q.eval y)]; gcongr
          have h5 : ℓ / 4 ≤ 1 - y ^ 2 := by nlinarith [hm.1, hm.2]
          have h6 : c * (ℓ / 4) ^ s ≤ w y := le_trans (by gcongr) (h1 y hy2)
          exact mul_le_mul h4 h6 (by positivity) (sq_nonneg _)
  have hqx : q.eval x ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs (q.eval x)]
    have := hBle x hx
    gcongr
  have h40 : 1 / (16 * (d : ℝ) ^ 2) = ℓ / 4 := by rw [hℓ]; field_simp; norm_num
  rw [h40, Real.rpow_add_one (by positivity)]
  calc q.eval x ^ 2 * (c * ((ℓ / 4) ^ s * (ℓ / 4))) ≤ B ^ 2 * (c * ((ℓ / 4) ^ s * (ℓ / 4))) := by
        gcongr
    _ = 2 * ((B / 2) ^ 2 * (c * (ℓ / 4) ^ s) * (ℓ / 2)) := by ring
    _ ≤ 4 * normSq w q := by
        have : 0 ≤ (B / 2) ^ 2 * (c * (ℓ / 4) ^ s) * (ℓ / 2) := by positivity
        linarith

theorem normSq_le_of_abs_le {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) {q : ℝ[X]} {B : ℝ}
    (hB : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |q.eval x| ≤ B) : normSq (jacobi α β) q ≤ B ^ 2 := by
  have hw := isWeight_jacobi hα hβ
  have hint := intervalIntegrable_eval_mul hw (q ^ 2)
  simp only [eval_pow] at hint
  calc normSq (jacobi α β) q ≤ ∫ x in (-1 : ℝ)..1, B ^ 2 * jacobi α β x := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hint
          (hw.integrable.const_mul _) fun x hx => ?_
        refine mul_le_mul_of_nonneg_right ?_ (jacobi_pos hα hβ hx).le
        rw [← sq_abs (q.eval x)]
        have := hB x ⟨hx.1.le, hx.2.le⟩
        gcongr
    _ = B ^ 2 := by rw [intervalIntegral.integral_const_mul, hw.integral_eq_one, mul_one]

/-! ## Powers of `n` -/

theorem log_two_le {n : ℕ} (hn : 2 ≤ n) : Real.log 2 ≤ Real.log n :=
  Real.log_le_log two_pos (by exact_mod_cast hn)

/-- For `n ≥ 2` a constant is at most `C log n`. -/
theorem le_mul_log {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 2 ≤ n) :
    c ≤ c / Real.log 2 * Real.log n := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_mul_eq_mul_div, le_div_iff₀ h2]
  exact mul_le_mul_of_nonneg_left (log_two_le hn) hc

/-- `c n^k ≤ e^{C log n}` for `n ≥ 2`. -/
theorem mul_rpow_le {c : ℝ} (hc : 0 < c) (k : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    c * (n : ℝ) ^ k ≤ Real.exp ((|Real.log c| / Real.log 2 + k) * Real.log n) := by
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have h1 : c ≤ Real.exp (|Real.log c| / Real.log 2 * Real.log n) := by
    conv_lhs => rw [← Real.exp_log hc]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (le_mul_log (abs_nonneg _) hn))
  rw [add_mul, Real.exp_add, Real.rpow_def_of_pos hn0, mul_comm (Real.log (n : ℝ)) k]
  gcongr

/-- (3.1): for polynomials of degree at most `Γ n` the squared maximum is at most a power of `n` times
the squared norm. -/
theorem exists_sq_sup_le {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) (Γ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ q : ℝ[X], (q.natDegree : ℝ) ≤ Γ * n →
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, q.eval x ^ 2 ≤ Real.exp (C * Real.log n) * normSq (jacobi α β) q := by
  obtain ⟨c, hc, h⟩ := jacobi_ge hα hβ
  set s := max 0 (max α β) with hs
  have hs0 : 0 ≤ s := le_max_left _ _
  set G := max Γ 1 with hG
  have hG1 : 1 ≤ G := le_max_right _ _
  set A := 4 / c * (16 * (2 * G) ^ 2) ^ (s + 1) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨|Real.log A| / Real.log 2 + 2 * (s + 1), ?_, fun n hn q hq x hx => ?_⟩
  · have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hw := isWeight_jacobi hα hβ
  set d := ⌊G * n⌋₊ + 1 with hd
  have hqd : q.natDegree ≤ d := by
    refine (Nat.le_floor (hq.trans ?_)).trans (Nat.le_succ _)
    gcongr
    exact le_max_left _ _
  have hdle : (d : ℝ) ≤ 2 * G * n := by
    rw [hd]
    push_cast
    have := Nat.floor_le (show 0 ≤ G * n by positivity)
    nlinarith
  have hd0 : (0 : ℝ) < d := by rw [hd]; positivity
  have h1 := sq_sup_le hw hc hs0 h (by omega) hqd hx
  have hN : 0 ≤ normSq (jacobi α β) q := by
    have : 0 ≤ q.eval x ^ 2 * (c * (1 / (16 * (d : ℝ) ^ 2)) ^ (s + 1)) := by positivity
    linarith
  have h2 : q.eval x ^ 2 ≤ 4 * (16 * (d : ℝ) ^ 2) ^ (s + 1) / c * normSq (jacobi α β) q := by
    rw [one_div, Real.inv_rpow (by positivity)] at h1
    have hpos : 0 < (16 * (d : ℝ) ^ 2) ^ (s + 1) := by positivity
    calc q.eval x ^ 2 = q.eval x ^ 2 * (c * ((16 * (d : ℝ) ^ 2) ^ (s + 1))⁻¹) *
          ((16 * (d : ℝ) ^ 2) ^ (s + 1) / c) := by field_simp
      _ ≤ 4 * normSq (jacobi α β) q * ((16 * (d : ℝ) ^ 2) ^ (s + 1) / c) := by gcongr
      _ = _ := by ring
  refine h2.trans (mul_le_mul_of_nonneg_right (le_trans ?_ (mul_rpow_le hA0 _ hn)) hN)
  have h3 : (16 * (d : ℝ) ^ 2) ^ (s + 1) ≤ (16 * (2 * G) ^ 2) ^ (s + 1) *
      (n : ℝ) ^ (2 * (s + 1)) := by
    rw [Real.rpow_mul hn0.le, Real.rpow_two, ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    nlinarith [mul_self_le_mul_self hd0.le hdle]
  calc 4 * (16 * (d : ℝ) ^ 2) ^ (s + 1) / c ≤ 4 * ((16 * (2 * G) ^ 2) ^ (s + 1) *
        (n : ℝ) ^ (2 * (s + 1))) / c := by gcongr
    _ = _ := by rw [hA]; ring

end ExponentialWindow
