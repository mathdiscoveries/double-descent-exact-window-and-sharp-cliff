/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.WaveMean
public import ExponentialWindowDoubleDescentPolynomialRegression.Fit

/-!
# The projection to the null polynomials at a fixed frequency

Lemma 7 of the written proof. For a finite orthonormal system of null polynomials `u_i`, the numbers
`c_i = ∫ û_i ψ e_ξ dθ` are the coefficients of the projection of `ψ e_ξ`. If `r` is locally Hölder
continuous, `n ≤ p ≤ γ n` and `ξ` is admissible at almost every point, the sum of their squares
is at most `∫ ψ² d_ξ + o(1)`, and the squared `L²` distance of the projection from `ψ v_ξ` is at most
`∫ ψ² d_ξ - ∑ |c_i|² + o(1)`. Here `v_ξ` is `vmul` of `Labels.lean` with `m = h_γ/ρ`: it is
`e_ξ - J_ξ^{-1} ∑_{k ∈ KK_ξ} e_{ξ+k}` where `|ξ| < m/2`, and `0` elsewhere. Real and imaginary parts are
kept apart, so that all polynomials are real.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

variable {r : ℝ → ℝ} {α β γ : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β)

/-- A polynomial of degree less than `p` that vanishes at the nodes `x`. -/
def IsNull {n : ℕ} (x : Fin n → ℝ) (p : ℕ) (u : ℝ[X]) : Prop := u.degree < p ∧ ∀ i, u.eval (x i) = 0

theorem IsNull.sum {n p k : ℕ} {x : Fin n → ℝ} {u : Fin k → ℝ[X]} (hu : ∀ i, IsNull x p (u i)) (c : Fin k → ℝ) :
    IsNull x p (∑ i, Polynomial.C (c i) * u i) := by
  constructor
  · rw [← mem_degreeLT]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (mem_degreeLT.2 (hu i).1)
  · intro j
    rw [eval_finsetSum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [eval_mul, (hu i).2 j, mul_zero]

include hα hβ in
/-- `NullSmall` for null polynomials of any norm. -/
theorem NullSmall.scaled {a : Bool → ℕ → ℝ → ℂ} {ψ : ℝ → ℝ} (h : NullSmall r α β γ a ψ) {M : ℝ} (hM : 0 < M)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ (closed : Bool) (x : Fin n → ℝ) (p : ℕ) (u : ℝ[X]),
      IsNodes r closed n x → n ≤ p → (p : ℝ) ≤ γ * n → IsNull x p u → normSq (jacobi α β) u ≤ M ^ 2 →
        ‖∫ θ, ((hatf α β u θ * ψ θ : ℝ) : ℂ) * a closed n θ ∂angM‖ ≤ ε := by
  filter_upwards [h (ε / M) (by positivity)] with n hn closed x p u h1 h2 h3 h4 h5
  have h6 : normSq (jacobi α β) (Polynomial.C M⁻¹ * u) = M⁻¹ ^ 2 * normSq (jacobi α β) u := by
    simp only [normSq, eval_mul, eval_C, mul_pow, mul_assoc]
    rw [intervalIntegral.integral_const_mul]
  have h7 := hn closed x p (Polynomial.C M⁻¹ * u) ⟨h1, h2, h3, by
      rw [← mem_degreeLT, ← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (mem_degreeLT.2 h4.1), fun i => by rw [eval_mul, h4.2 i, mul_zero], by
      rw [h6, inv_pow, ← div_eq_inv_mul]
      exact (div_le_one (by positivity)).2 h5⟩
  have h8 : ∫ θ, ((hatf α β (Polynomial.C M⁻¹ * u) θ * ψ θ : ℝ) : ℂ) * a closed n θ ∂angM =
      (M⁻¹ : ℂ) * ∫ θ, ((hatf α β u θ * ψ θ : ℝ) : ℂ) * a closed n θ ∂angM := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only [hatf, trv, eval_mul, eval_C]
    push_cast
    ring
  rw [h8, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM, ← div_eq_inv_mul,
    div_le_div_iff_of_pos_right hM] at h7
  exact h7

include hα hβ

theorem hatf_sum {k : ℕ} (u : Fin k → ℝ[X]) (c : Fin k → ℝ) (θ : ℝ) :
    hatf α β (∑ i, Polynomial.C (c i) * u i) θ = ∑ i, c i * hatf α β (u i) θ := by
  simp only [hatf, trv, eval_finsetSum, eval_mul, eval_C, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- An orthonormal system of null polynomials. -/
def IsNullSys (α β : ℝ) {n : ℕ} (x : Fin n → ℝ) (p : ℕ) {k : ℕ} (u : Fin k → ℝ[X]) : Prop :=
  (∀ i, IsNull x p (u i)) ∧
    ∀ i j, ∫ θ, hatf α β (u i) θ * hatf α β (u j) θ ∂angM = if i = j then 1 else 0

theorem normSq_sum {n p k : ℕ} {x : Fin n → ℝ} {u : Fin k → ℝ[X]} (hu : IsNullSys α β x p u) (c : Fin k → ℝ) :
    normSq (jacobi α β) (∑ i, Polynomial.C (c i) * u i) = ∑ i, c i ^ 2 := by
  have hI : ∀ i j, Integrable (fun θ => c i * c j * (hatf α β (u i) θ * hatf α β (u j) θ)) angM := fun i j =>
    (memLp_mul_integrable (memLp_hatf hα hβ _) (memLp_hatf hα hβ _)).const_mul _
  rw [normSq_eq_integral hα hβ]
  have h1 : ∀ θ, hatf α β (∑ i, Polynomial.C (c i) * u i) θ ^ 2 =
      ∑ i, ∑ j, c i * c j * (hatf α β (u i) θ * hatf α β (u j) θ) := fun θ => by
    rw [hatf_sum hα hβ, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hI i j]
  simp only [integral_const_mul, hu.2]
  simp [sq]

/-- The coefficient of the projection of `ψ e_ξ`. -/
def pcoef (r : ℝ → ℝ) (α β : ℝ) (closed : Bool) (n : ℕ) (ψ : ℝ → ℝ) (ξ : ℝ) (u : ℝ[X]) : ℂ :=
  ∫ θ, ((hatf α β u θ * ψ θ : ℝ) : ℂ) * wave ξ (phs r closed n θ) ∂angM

variable (hr : IsDesign r)
include hr

theorem pcoef_integrable (closed : Bool) (n : ℕ) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 angM) (ξ : ℝ) (u : ℝ[X]) :
    Integrable (fun θ => ((hatf α β u θ * ψ θ : ℝ) : ℂ) * wave ξ (phs r closed n θ)) angM :=
  integrable_mul_bdd (memLp_hatf hα hβ u) hψ
    ((continuous_wave ξ).comp (continuous_phs hr closed n)).aestronglyMeasurable
    (Eventually.of_forall fun _ => (norm_wave _ _).le)

/-- The two real polynomials whose combination `a + i b` is the projection of `ψ e_ξ`. -/
theorem pcoef_sum {n p k : ℕ} {x : Fin n → ℝ} {u : Fin k → ℝ[X]} (hu : IsNullSys α β x p u) (closed : Bool)
    {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 angM) (ξ : ℝ) : ∃ a b : ℝ[X], IsNull x p a ∧ IsNull x p b ∧
      normSq (jacobi α β) a + normSq (jacobi α β) b = ∑ i, ‖pcoef r α β closed n ψ ξ (u i)‖ ^ 2 ∧
      pcoef r α β closed n ψ ξ a - Complex.I * pcoef r α β closed n ψ ξ b =
        ((∑ i, ‖pcoef r α β closed n ψ ξ (u i)‖ ^ 2 : ℝ) : ℂ) := by
  set c := fun i => pcoef r α β closed n ψ ξ (u i) with hc
  refine ⟨∑ i, Polynomial.C (c i).re * u i, ∑ i, Polynomial.C (c i).im * u i, IsNull.sum hu.1 _,
    IsNull.sum hu.1 _, ?_, ?_⟩
  · rw [normSq_sum hα hβ hu, normSq_sum hα hβ hu, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  · have h1 : ∀ d : Fin k → ℝ, pcoef r α β closed n ψ ξ (∑ i, Polynomial.C (d i) * u i) = ∑ i, (d i : ℂ) * c i :=
      fun d => by
        simp only [hc, pcoef]
        simp only [← integral_const_mul]
        rw [← integral_finsetSum _ fun i _ => (pcoef_integrable hα hβ hr closed n hψ ξ (u i)).const_mul _]
        refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
        beta_reduce
        rw [hatf_sum hα hβ]
        push_cast
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.conj_mul']
    conv_lhs => rw [show ∀ z w : ℂ, z * c i - Complex.I * (w * c i) = (z - Complex.I * w) * c i from
      fun z w => by ring]
    congr 1
    apply Complex.ext <;> simp [hc]

variable (hs : IsLocallyHolder r) (hγ : 1 ≤ γ)
include hs hγ

/-- Lemma 7 of the written proof, both parts in one inequality. -/
theorem projection_bound {ξ : ℝ} (hξ : ∀ᵐ θ ∂angM, AdmF ξ (mrat r γ θ)) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 angM)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ (closed : Bool) (x : Fin n → ℝ) (p k : ℕ)
      (u : Fin k → ℝ[X]), IsNodes r closed n x → n ≤ p → (p : ℝ) ≤ γ * n → IsNullSys α β x p u →
      ∃ a b : ℝ[X], IsNull x p a ∧ IsNull x p b ∧
        normSq (jacobi α β) a + normSq (jacobi α β) b = ∑ i, ‖pcoef r α β closed n ψ ξ (u i)‖ ^ 2 ∧
        ∫ θ, ((ψ θ * (vmul ξ (mrat r γ θ) (phs r closed n θ)).re - hatf α β a θ) ^ 2 +
          (ψ θ * (vmul ξ (mrat r γ θ) (phs r closed n θ)).im - hatf α β b θ) ^ 2) ∂angM ≤
          ∫ θ, ψ θ ^ 2 * dfac ξ (mrat r γ θ) ∂angM -
            ∑ i, ‖pcoef r α β closed n ψ ξ (u i)‖ ^ 2 + ε := by
  obtain ⟨hm, hm1⟩ := mrat_facts hr hγ
  have hψ2 : Integrable (fun θ => ψ θ ^ 2) angM := hψ.integrable_sq
  set N := ∫ θ, ψ θ ^ 2 ∂angM with hN
  have hN0 : 0 ≤ N := integral_nonneg fun θ => sq_nonneg _
  set M := 2 * √N + 1 with hM
  have hsN := Real.sqrt_nonneg N
  have hsN2 := Real.sq_sqrt hN0
  have hM0 : 0 < M := by positivity
  have e1 := (nullSmall_amul (α := α) (β := β) hα hβ hr hs hγ hξ hψ).scaled hα hβ hM0 (ε := ε / 8) (by positivity)
  have e2 : ∀ᶠ n : ℕ in atTop, ∀ closed : Bool, ∫ θ, ψ θ ^ 2 * ‖vmul ξ (mrat r γ θ) (phs r closed n θ)‖ ^ 2 ∂angM ≤
      ∫ θ, ψ θ ^ 2 * dfac ξ (mrat r γ θ) ∂angM + ε / 2 := by
    have h := fun closed => (tendsto_order.1 (tendsto_vmul_sq hr hγ hξ hψ2 closed)).2
      (∫ θ, ψ θ ^ 2 * dfac ξ (mrat r γ θ) ∂angM + ε / 2) (by linarith)
    filter_upwards [h true, h false] with n h1 h2 closed
    cases closed
    · exact h2.le
    · exact h1.le
  filter_upwards [e1, e2] with n e1 e2 closed x p k u hx hnp hpγ hu
  obtain ⟨a, b, ha, hb, h1, h2⟩ := pcoef_sum hα hβ hr hu closed hψ ξ
  refine ⟨a, b, ha, hb, h1, ?_⟩
  set Φ := ∑ i, ‖pcoef r α β closed n ψ ξ (u i)‖ ^ 2 with hΦ
  have hΦ0 : 0 ≤ Φ := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hna : 0 ≤ normSq (jacobi α β) a := by
    rw [normSq_eq_integral hα hβ]; exact integral_nonneg fun θ => sq_nonneg _
  have hnb : 0 ≤ normSq (jacobi α β) b := by
    rw [normSq_eq_integral hα hβ]; exact integral_nonneg fun θ => sq_nonneg _
  -- a first bound for `Φ`
  have hcb : ∀ q : ℝ[X], ‖pcoef r α β closed n ψ ξ q‖ ≤ √(normSq (jacobi α β) q) * √N := fun q => by
    have h3 := norm_integral_mul_le (memLp_hatf hα hβ q) hψ (a := fun θ => wave ξ (phs r closed n θ)) (C := 1)
      (Eventually.of_forall fun θ => (norm_wave _ _).le) zero_le_one
    rwa [one_mul, ← normSq_eq_integral hα hβ] at h3
  have hΦ1 : Φ ≤ 2 * √Φ * √N := by
    have h3 : ‖((Φ : ℝ) : ℂ)‖ ≤ √Φ * √N + √Φ * √N := by
      rw [← h2]
      refine (norm_sub_le _ _).trans (add_le_add ((hcb a).trans ?_) ?_)
      · exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hsN
      · rw [norm_mul, Complex.norm_I, one_mul]
        exact (hcb b).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hsN)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΦ0] at h3
    linarith
  have hΦ2 : Φ ≤ M ^ 2 := by
    have h3 := Real.sqrt_nonneg Φ
    have h4 := Real.sq_sqrt hΦ0
    have h5 : √Φ ≤ 2 * √N := by
      by_contra h6
      push Not at h6
      nlinarith
    calc Φ = √Φ ^ 2 := h4.symm
      _ ≤ M ^ 2 := pow_le_pow_left₀ h3 (by linarith) 2
  have ea := e1 closed x p a hx hnp hpγ ha (by linarith)
  have eb := e1 closed x p b hx hnp hpγ hb (by linarith)
  set V := fun θ => vmul ξ (mrat r γ θ) (phs r closed n θ) with hV
  have hVm : AEStronglyMeasurable V angM := aesm_vmul ξ hm (continuous_phs hr closed n)
  have hVb : ∀ᵐ θ ∂angM, ‖V θ‖ ≤ 2 := Eventually.of_forall fun θ => norm_vmul_le _ _ _
  have hAm := aesm_amul ξ hm (continuous_phs hr closed n)
  -- the integrals against `V`
  have hq : ∀ q : ℝ[X], ∫ θ, ((hatf α β q θ * ψ θ : ℝ) : ℂ) * V θ ∂angM = pcoef r α β closed n ψ ξ q -
      ∫ θ, ((hatf α β q θ * ψ θ : ℝ) : ℂ) * amul ξ (mrat r γ θ) (phs r closed n θ) ∂angM := fun q => by
    rw [pcoef, ← integral_sub (pcoef_integrable hα hβ hr closed n hψ ξ q)
      (integrable_mul_bdd (memLp_hatf hα hβ q) hψ hAm (Eventually.of_forall fun θ => norm_amul_le _ _ _))]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only [hV, vmul]
    ring
  have hqi : ∀ q : ℝ[X], Integrable (fun θ => ((hatf α β q θ * ψ θ : ℝ) : ℂ) * V θ) angM := fun q =>
    integrable_mul_bdd (memLp_hatf hα hβ q) hψ hVm hVb
  have hre : ∀ q : ℝ[X], ∫ θ, hatf α β q θ * ψ θ * (V θ).re ∂angM =
      (∫ θ, ((hatf α β q θ * ψ θ : ℝ) : ℂ) * V θ ∂angM).re := fun q => by
    rw [← RCLike.re_eq_complex_re, ← integral_re (hqi q)]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only [RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
  have him : ∀ q : ℝ[X], ∫ θ, hatf α β q θ * ψ θ * (V θ).im ∂angM =
      (∫ θ, ((hatf α β q θ * ψ θ : ℝ) : ℂ) * V θ ∂angM).im := fun q => by
    rw [← RCLike.im_eq_complex_im, ← integral_im (hqi q)]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only [RCLike.im_eq_complex_im, Complex.im_ofReal_mul]
  have hrei : ∀ q : ℝ[X], Integrable (fun θ => hatf α β q θ * ψ θ * (V θ).re) angM := fun q =>
    (hqi q).re.congr (Eventually.of_forall fun θ => by
      simp only [RCLike.re_eq_complex_re, Complex.re_ofReal_mul])
  have himi : ∀ q : ℝ[X], Integrable (fun θ => hatf α β q θ * ψ θ * (V θ).im) angM := fun q =>
    (hqi q).im.congr (Eventually.of_forall fun θ => by
      simp only [RCLike.im_eq_complex_im, Complex.im_ofReal_mul])
  have hV2 : Integrable (fun θ => ψ θ ^ 2 * ‖V θ‖ ^ 2) angM :=
    hψ2.mul_bdd (c := 4) (hVm.norm.pow 2) (Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [norm_vmul_le ξ (mrat r γ θ) (phs r closed n θ), norm_nonneg (V θ)])
  have hsa : Integrable (fun θ => hatf α β a θ ^ 2) angM := (memLp_hatf hα hβ a).integrable_sq
  have hsb : Integrable (fun θ => hatf α β b θ ^ 2) angM := (memLp_hatf hα hβ b).integrable_sq
  have h3 : ∫ θ, ((ψ θ * (V θ).re - hatf α β a θ) ^ 2 + (ψ θ * (V θ).im - hatf α β b θ) ^ 2) ∂angM =
      ∫ θ, ψ θ ^ 2 * ‖V θ‖ ^ 2 ∂angM + (normSq (jacobi α β) a + normSq (jacobi α β) b) -
        2 * (∫ θ, hatf α β a θ * ψ θ * (V θ).re ∂angM + ∫ θ, hatf α β b θ * ψ θ * (V θ).im ∂angM) := by
    have i1 : Integrable (fun θ => hatf α β a θ ^ 2 + hatf α β b θ ^ 2) angM := hsa.add hsb
    have i2 : Integrable (fun θ => ψ θ ^ 2 * ‖V θ‖ ^ 2 + (hatf α β a θ ^ 2 + hatf α β b θ ^ 2)) angM :=
      hV2.add i1
    have i3 : Integrable (fun θ => 2 * (hatf α β a θ * ψ θ * (V θ).re + hatf α β b θ * ψ θ * (V θ).im)) angM :=
      ((hrei a).add (himi b)).const_mul 2
    rw [normSq_eq_integral hα hβ, normSq_eq_integral hα hβ, ← integral_add hsa hsb,
      ← integral_add (hrei a) (himi b), ← integral_const_mul, ← integral_add hV2 i1,
      ← integral_sub i2 i3]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    beta_reduce
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h4 : ∫ θ, hatf α β a θ * ψ θ * (V θ).re ∂angM + ∫ θ, hatf α β b θ * ψ θ * (V θ).im ∂angM ≥ Φ - ε / 4 := by
    rw [hre, him, hq, hq, Complex.sub_re, Complex.sub_im]
    have h5 := congrArg Complex.re h2
    rw [Complex.sub_re, Complex.ofReal_re, Complex.I_mul_re] at h5
    have h6 := (Complex.abs_re_le_norm _).trans ea
    have h7 := (Complex.abs_im_le_norm _).trans eb
    have h8 := le_abs_self (∫ θ, ((hatf α β a θ * ψ θ : ℝ) : ℂ) * amul ξ (mrat r γ θ) (phs r closed n θ) ∂angM).re
    have h9 := le_abs_self (∫ θ, ((hatf α β b θ * ψ θ : ℝ) : ℂ) * amul ξ (mrat r γ θ) (phs r closed n θ) ∂angM).im
    linarith
  rw [h3, h1]
  linarith [e2 closed]

end

end ExponentialWindow
