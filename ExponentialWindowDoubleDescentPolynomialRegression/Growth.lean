/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.CircleCompare
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A maximum principle for polynomials with a weight

Let `m` be a bounded function on the circle with a positive mean value and `Q` a real polynomial whose degree is at most half the
mean value of `m`. A bound `|Q(cos φ)| ≤ A exp(V(φ))`, with the potential `V` of `m`, that holds where `m`
does not vanish near `φ` holds everywhere. This is the step from the support to `[-1, 1]` in the proof of
Lemma 3 of the written proof. The proof looks at a maximum point and moves it off the circle.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-- `w^D Q((w + 1/w)/2)` as a polynomial in `w`. -/
def lift (D : ℕ) (Q : ℝ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (D + 1), C ((Q.coeff k : ℝ) : ℂ) * (C (1 / 2) * (X ^ 2 + 1)) ^ k * X ^ (D - k)

theorem eval_lift {D : ℕ} {Q : ℝ[X]} (hQ : Q.natDegree ≤ D) {w : ℂ} (hw : w ≠ 0) :
    (lift D Q).eval w = w ^ D * (Q.map (algebraMap ℝ ℂ)).eval ((w + w⁻¹) / 2) := by
  rw [lift, eval_finsetSum, eval_eq_sum_range' (lt_of_le_of_lt (natDegree_map_le) (Nat.lt_succ_of_le hQ)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one, coeff_map,
    Complex.coe_algebraMap]
  have h1 : (1 / 2 * (w ^ 2 + 1)) = w * ((w + w⁻¹) / 2) := by field_simp
  rw [h1, mul_pow]
  have h2 : w ^ D = w ^ k * w ^ (D - k) := by rw [← pow_add, Nat.add_sub_cancel' hk']
  rw [h2]
  ring

/-- `cos(φ + i s)`. -/
def zpt (s φ : ℝ) : ℂ := Complex.cos (φ + s * Complex.I)

theorem dpt_ne_zero (s φ : ℝ) : dpt s φ ≠ 0 := Complex.exp_ne_zero _

theorem dpt_add_inv (s φ : ℝ) : (dpt s φ + (dpt s φ)⁻¹) / 2 = zpt s φ := by
  rw [dpt, ← Complex.exp_neg, zpt, Complex.cos]
  have h1 : (φ + s * Complex.I) * Complex.I = -s + φ * Complex.I := by
    linear_combination (s : ℂ) * Complex.I_mul_I
  have h2 : -(φ + s * Complex.I) * Complex.I = -(-s + φ * Complex.I) := by rw [neg_mul, h1]
  rw [h1, h2]

theorem zpt_zero (φ : ℝ) : zpt 0 φ = ((Real.cos φ : ℝ) : ℂ) := by simp [zpt]

/-- The value at the complex point, as a function of `s`. -/
def cval (Q : ℝ[X]) (φ s : ℝ) : ℂ := (Q.map (algebraMap ℝ ℂ)).eval (zpt s φ)

theorem cval_zero (Q : ℝ[X]) (φ : ℝ) : cval Q φ 0 = ((Q.eval (Real.cos φ) : ℝ) : ℂ) := by
  rw [cval, zpt_zero, eval_map, ← Complex.coe_algebraMap, eval₂_at_apply]

theorem norm_eval_lift {D : ℕ} {Q : ℝ[X]} (hQ : Q.natDegree ≤ D) (s φ : ℝ) :
    ‖(lift D Q).eval (dpt s φ)‖ = Real.exp (-(D * s)) * ‖cval Q φ s‖ := by
  rw [eval_lift hQ (dpt_ne_zero s φ), dpt_add_inv, norm_mul, norm_pow, norm_dpt, ← Real.exp_nat_mul,
    cval]
  congr 2
  ring

/-- The real part of `Q(cos(φ + i s))` has the derivative `0` at `s = 0`. -/
theorem hasDerivAt_re_cval (Q : ℝ[X]) (φ : ℝ) : HasDerivAt (fun s : ℝ => (cval Q φ s).re) 0 0 := by
  have h1 : HasDerivAt (fun s : ℝ => zpt s φ) (-((Real.sin φ : ℝ) : ℂ) * Complex.I) 0 := by
    have h2 : HasDerivAt (fun s : ℂ => Complex.cos (φ + s * Complex.I))
        (-Complex.sin (φ + (0 : ℝ) * Complex.I) * Complex.I) ((0 : ℝ) : ℂ) := by
      have h3 : HasDerivAt (fun s : ℂ => (φ : ℂ) + s * Complex.I) Complex.I ((0 : ℝ) : ℂ) := by
        simpa using ((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const Complex.I).const_add (φ : ℂ)
      exact (Complex.hasDerivAt_cos _).comp _ h3
    have h4 := h2.comp_ofReal
    simpa [zpt] using h4
  have h2 : HasDerivAt (fun s : ℝ => cval Q φ s) ((Q.map (algebraMap ℝ ℂ)).derivative.eval (zpt 0 φ) *
      (-((Real.sin φ : ℝ) : ℂ) * Complex.I)) 0 :=
    HasDerivAt.comp (h₂ := fun z : ℂ => (Q.map (algebraMap ℝ ℂ)).eval z) (h := fun s : ℝ => zpt s φ)
      (0 : ℝ) ((Q.map (algebraMap ℝ ℂ)).hasDerivAt (zpt 0 φ)) h1
  have h3 : ((Q.map (algebraMap ℝ ℂ)).derivative.eval (zpt 0 φ) *
      (-((Real.sin φ : ℝ) : ℂ) * Complex.I)).re = 0 := by
    have h4 : (Q.map (algebraMap ℝ ℂ)).derivative.eval (zpt 0 φ) =
        ((Q.derivative.eval (Real.cos φ) : ℝ) : ℂ) := by
      rw [derivative_map, zpt_zero, eval_map, ← Complex.coe_algebraMap, eval₂_at_apply]
    rw [h4]
    simp
  have h5 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2)
  simp only [Complex.reCLM_apply, h3] at h5
  exact h5

/-- `m` vanishes almost everywhere near `φ`. -/
def NearZero (m : ℝ → ℝ) (φ : ℝ) : Prop := ∃ δ > 0, ∀ᵐ t : ℝ, |t| < δ → m (φ + t) = 0

section

variable {m : ℝ → ℝ} {B : ℝ} (hm : IsCirc m B)

include hm in
/-- If `m` is zero almost everywhere near `φ`, the potential at `φ` with the height `s ∈ [0, 1]` exceeds the one with the
height `0` by at most `O(s²)`. -/
theorem cpot_sub_le_sq {φ : ℝ} (h : NearZero m φ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
    cpot s m φ - cpot 0 m φ ≤ K * s ^ 2 := by
  obtain ⟨δ, hδ, h⟩ := h
  have hB := hm.bound_nonneg
  refine ⟨3 / δ ^ 2 * B, by positivity, fun s h0 h1 => ?_⟩
  rw [cpot_sub_eq hm]
  have hper : Function.Periodic (fun t => dk s t * m (φ + t)) (2 * Real.pi) := fun t => by
    simp only
    rw [dk_periodic s, ← add_assoc, hm.periodic]
  rw [cavg_eq_symm hper]
  have hpi := Real.pi_pos
  have h2 : ‖∫ t in (-Real.pi)..Real.pi, dk s t * m (φ + t)‖ ≤
      3 / δ ^ 2 * B * s ^ 2 * |Real.pi - -Real.pi| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
    filter_upwards [h, ae_shift hm.bdd φ, ae_cos_ne_one] with t h3 h4 h5 ht
    rw [Set.uIoc_of_le (by linarith)] at ht
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (dk_nonneg h0 h5)]
    rcases lt_or_ge |t| δ with h6 | h6
    · rw [h3 h6, abs_zero, mul_zero]
      positivity
    · have ht0 : t ≠ 0 := fun h7 => by
        rw [h7, abs_zero] at h6
        linarith
      have h7 := dk_le h0 h1 ht0 (abs_le.2 ⟨ht.1.le, ht.2⟩)
      have h8 : δ ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t]
        gcongr
      have h9 : 3 * s ^ 2 / t ^ 2 ≤ 3 * s ^ 2 / δ ^ 2 := by gcongr
      calc dk s t * |m (φ + t)| ≤ 3 * s ^ 2 / δ ^ 2 * B :=
            mul_le_mul (h7.trans h9) h4 (abs_nonneg _) (by positivity)
        _ = _ := by ring
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    at h2
  calc (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, dk s t * m (φ + t) ≤
        (2 * Real.pi)⁻¹ * (3 / δ ^ 2 * B * s ^ 2 * (2 * Real.pi)) := by
        gcongr
        exact (le_abs_self _).trans h2
    _ = _ := by field_simp

include hm in
theorem bw_strict {Q : ℝ[X]} {D : ℕ} (hQ : Q.natDegree ≤ D) (hD : (D : ℝ) < cavg m / 2) {A : ℝ}
    (hA : 0 ≤ A) (h : ∀ φ, ¬NearZero m φ → |Q.eval (Real.cos φ)| ≤ A * Real.exp (cpot 0 m φ))
    (φ : ℝ) : |Q.eval (Real.cos φ)| ≤ A * Real.exp (cpot 0 m φ) := by
  by_contra hcon
  push Not at hcon
  set Φ : ℝ → ℝ := fun φ => |Q.eval (Real.cos φ)| * Real.exp (-cpot 0 m φ) with hΦ
  have hc : Continuous Φ := by
    have h1 := continuous_cpot_zero hm
    have h2 : Continuous fun φ => Q.eval (Real.cos φ) := Q.continuous.comp Real.continuous_cos
    exact h2.abs.mul h1.neg.rexp
  have hper : Function.Periodic Φ (2 * Real.pi) := fun φ => by
    simp only [hΦ, Real.cos_add_two_pi, cpot_periodic hm 0 φ]
  obtain ⟨φ₀, hmax⟩ := exists_max_periodic hc hper
  have hAM : A < Φ φ₀ := by
    refine lt_of_lt_of_le ?_ (hmax φ)
    rw [hΦ]
    simp only
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)]
    exact hcon
  have hM : 0 < Φ φ₀ := hA.trans_lt hAM
  have hle : ∀ φ, |Q.eval (Real.cos φ)| ≤ Φ φ₀ * Real.exp (cpot 0 m φ) := fun φ => by
    have h1 := hmax φ
    rw [← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
    exact h1
  have hnear : NearZero m φ₀ := by
    by_contra h1
    have h2 := h φ₀ h1
    have h3 : Φ φ₀ ≤ A := by
      rw [hΦ]
      simp only
      rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  obtain ⟨K, hK0, hK⟩ := cpot_sub_le_sq hm hnear
  set q := Q.eval (Real.cos φ₀) with hq
  have hMq : Φ φ₀ * Real.exp (cpot 0 m φ₀) = |q| := by
    rw [hΦ]
    simp only
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hq0 : 0 < |q| := by
    rw [← hMq]
    positivity
  set c := cavg m / 2 - D with hcdef
  have hc0 : 0 < c := sub_pos.2 hD
  -- the bound off the circle
  have h1 : ∀ s : ℝ, 0 < s → s ≤ 1 → ‖cval Q φ₀ s‖ ≤ |q| * Real.exp (K * s ^ 2 - c * s) := by
    intro s hs0 hs1
    have h2 := norm_eval_dpt_le hm (lift D Q) hM.le (fun φ => by
      rw [norm_eval_lift hQ, mul_zero, neg_zero, Real.exp_zero, one_mul, cval_zero,
        Complex.norm_real]
      exact hle φ) hs0.le φ₀
    rw [norm_eval_lift hQ] at h2
    have h3 := hK s hs0.le hs1
    have h4 : ‖cval Q φ₀ s‖ ≤ Real.exp (D * s) * (Φ φ₀ * Real.exp (cpot s m φ₀ - s / 2 * cavg m)) := by
      have h5 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (D * s)).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h5
    refine h4.trans ?_
    calc Real.exp (D * s) * (Φ φ₀ * Real.exp (cpot s m φ₀ - s / 2 * cavg m)) =
          Φ φ₀ * Real.exp (D * s + (cpot s m φ₀ - s / 2 * cavg m)) := by rw [Real.exp_add]; ring
      _ ≤ Φ φ₀ * Real.exp (cpot 0 m φ₀ + (K * s ^ 2 - c * s)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM.le
          rw [hcdef]
          linarith
      _ = |q| * Real.exp (K * s ^ 2 - c * s) := by rw [← hMq, Real.exp_add]; ring
  -- compare the derivatives at `0`
  obtain ⟨σ, hσ, hσq⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * q = |q| := by
    rcases le_total 0 q with h2 | h2
    · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg h2]⟩
    · exact ⟨-1, by rw [abs_neg, abs_one], by rw [abs_of_nonpos h2]; ring⟩
  have h2 : HasDerivAt (fun s : ℝ => |q| * Real.exp (K * s ^ 2 - c * s) - σ * (cval Q φ₀ s).re)
      (-(c * |q|)) 0 := by
    have h3 : HasDerivAt (fun s : ℝ => K * s ^ 2 - c * s) (-c) 0 := by
      have h4 := (((hasDerivAt_pow 2 (0 : ℝ)).const_mul K).fun_sub ((hasDerivAt_id (0 : ℝ)).const_mul c))
      refine h4.congr_deriv ?_
      simp
    have h4 := (h3.exp.const_mul |q|).sub ((hasDerivAt_re_cval Q φ₀).const_mul σ)
    refine h4.congr_deriv ?_
    simp
    ring
  have h3 := h2.tendsto_slope_zero_right
  have h4 : 0 ≤ -(c * |q|) := by
    refine ge_of_tendsto h3 ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
    have h5 := h1 s hs.1 hs.2
    have h6 : σ * (cval Q φ₀ s).re ≤ ‖cval Q φ₀ s‖ := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, hσ, one_mul]
      exact Complex.abs_re_le_norm _
    have h7 : σ * (cval Q φ₀ 0).re = |q| := by rw [cval_zero, Complex.ofReal_re, hσq]
    simp only [zero_add, h7, smul_eq_mul]
    have h8 : |q| * Real.exp (K * (0 : ℝ) ^ 2 - c * 0) = |q| := by simp
    rw [h8, sub_self, sub_zero]
    exact mul_nonneg (inv_pos.2 hs.1).le (by linarith)
  nlinarith

include hm in
/-- The maximum principle, with equality allowed in the condition on the degree. -/
theorem bw_bound {Q : ℝ[X]} {D : ℕ} (hQ : Q.natDegree ≤ D) (hD : (D : ℝ) ≤ cavg m / 2)
    (hpos : 0 < cavg m) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ φ, ¬NearZero m φ → |Q.eval (Real.cos φ)| ≤ A * Real.exp (cpot 0 m φ)) (φ : ℝ) :
    |Q.eval (Real.cos φ)| ≤ A * Real.exp (cpot 0 m φ) := by
  obtain ⟨K, hK⟩ : ∃ K, ∀ φ, |cpot 0 m φ| ≤ K := ⟨_, fun φ => abs_cpot_zero_le hm φ⟩
  have h1 : ∀ ε : ℝ, 0 < ε → |Q.eval (Real.cos φ)| ≤
      A * Real.exp (ε * K) * Real.exp ((1 + ε) * cpot 0 m φ) := fun ε hε => by
    have hm' := hm.const_mul (1 + ε)
    have h2 := bw_strict hm' hQ (by
      rw [cavg_const_mul]
      nlinarith) (A := A * Real.exp (ε * K)) (by positivity) (fun ψ hψ => ?_) φ
    · rwa [cpot_const_mul] at h2
    · have h3 := h ψ fun ⟨δ, hδ, h4⟩ => hψ ⟨δ, hδ, h4.mono fun t h5 h6 => by
        show (1 + ε) * m (ψ + t) = 0
        rw [h5 h6, mul_zero]⟩
      rw [cpot_const_mul, mul_assoc, ← Real.exp_add]
      refine h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA)
      have h5 := (abs_le.1 (hK ψ)).1
      nlinarith
  have h2 : Tendsto (fun ε : ℝ => A * Real.exp (ε * K) * Real.exp ((1 + ε) * cpot 0 m φ)) (𝓝[>] 0)
      (𝓝 (A * Real.exp (0 * K) * Real.exp ((1 + 0) * cpot 0 m φ))) := by
    have : Continuous fun ε : ℝ => A * Real.exp (ε * K) * Real.exp ((1 + ε) * cpot 0 m φ) := by
      fun_prop
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [zero_mul, Real.exp_zero, mul_one, add_zero, one_mul] at h2
  exact ge_of_tendsto h2 (eventually_mem_nhdsWithin.mono fun ε hε => h1 ε hε)

end

end ExponentialWindow
