/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.NullSystem
public import ExponentialWindowDoubleDescentPolynomialRegression.Converge

/-!
# The upper bound for the bias

The bias is the squared norm of the projection of `f` to the null polynomials (5.2). For locally
Hölder continuous `r` and `n ≤ p ≤ γ n`, Lemma 7(i) of the written proof at the frequency `0` bounds it
by `B_γ(f) + o(1)` for `γ ≥ 1` outside `𝓔`. The integral
`B_γ(f)` is written in the angle, where its factor is `d_0`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

variable {r : ℝ → ℝ} {α β γ : ℝ}

section
variable (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β)
include hα hβ

theorem integral_jacobi_eq (g : ℝ → ℝ) :
    ∫ x in (-1 : ℝ)..1, g x * jacobi α β x = ∫ θ, g (Real.cos θ) * omg α β θ ^ 2 ∂angM := by
  have h1 : ∫ x in (-1 : ℝ)..1, g x * jacobi α β x = ∫ x in (-1 : ℝ)..1, (g x * wq α β x) * arcsine x := by
    refine intervalIntegral.integral_congr_ae ?_
    have h2 : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [h2] with x hx hx'
    rw [Set.uIoc_of_le (by norm_num)] at hx'
    rw [← (exists_wq_bound hα hβ).2.2.1 x ⟨hx'.1, lt_of_le_of_ne hx'.2 hx⟩]
    ring
  rw [h1, integral_mul_arcsine, ← intervalIntegral.integral_const_mul, ← integral_angM]
  refine integral_congr_ae (ae_angM.2 (Eventually.of_forall fun θ hθ => ?_))
  beta_reduce
  rw [omg_sq hα hβ hθ]
  ring

end

theorem ratio_eq_mrat {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    density r γ (Real.cos θ) / (2 * rho r (Real.cos θ)) = mrat r γ θ / 2 := by
  have hs := Real.sin_pos_of_mem_Ioo hθ
  rw [mrat, dens, ang, rho, arcsine_cos, abs_of_pos hs]
  have hpi := Real.pi_pos
  by_cases hr : r (Real.cos θ) = 0
  · simp [hr]
  · field_simp

theorem biasLimit_eq (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) (f : ℝ[X]) :
    biasLimit r (jacobi α β) (density r γ) f =
      ∫ θ, hatf α β f θ ^ 2 * biasFactor (mrat r γ θ / 2) ∂angM := by
  have h := integral_jacobi_eq hα hβ fun x => f.eval x ^ 2 * biasFactor (density r γ x / (2 * rho r x))
  refine h.trans (integral_congr_ae (ae_angM.2 (Eventually.of_forall fun θ hθ => ?_)))
  beta_reduce
  rw [ratio_eq_mrat hθ, hatf, trv]
  ring

theorem AdmF.int_floor {m : ℝ} (h : AdmF 0 m) : labLo 0 m = -⌊m / 2⌋ ∧ labHi 0 m = ⌊m / 2⌋ + 1 := by
  have h1 : (⌊m / 2⌋ : ℝ) ≠ m / 2 := fun h2 => h.2 ⌊m / 2⌋ (by rw [sub_zero, h2])
  have h2 := Int.floor_le (m / 2)
  have h3 := Int.lt_floor_add_one (m / 2)
  have h4 := lt_of_le_of_ne h2 h1
  constructor
  · rw [labLo, sub_zero, Int.floor_neg, Int.ceil_eq_iff.2 (show ((⌊m / 2⌋ + 1 : ℤ) : ℝ) - 1 < m / 2 ∧
      m / 2 ≤ ((⌊m / 2⌋ + 1 : ℤ) : ℝ) by push_cast; constructor <;> linarith)]
    ring
  · rw [labHi, sub_zero, Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith

theorem dfac_zero {m : ℝ} (h : AdmF 0 m) (hm : 1 ≤ m) : dfac 0 m = biasFactor (m / 2) := by
  obtain ⟨h1, h2⟩ := h.int_floor
  have h3 := h.labN_eq hm
  rw [h1, h2] at h3
  have h4 : (labN 0 m : ℝ) = 1 + 2 * (⌊m / 2⌋ : ℝ) := by
    have h5 : ((labN 0 m : ℤ) : ℝ) = ((1 + 2 * ⌊m / 2⌋ : ℤ) : ℝ) := by
      congr 1
      lia
    push_cast at h5
    exact h5
  rw [dfac, abs_zero, ite_eq_left (by linarith), biasFactor, h4]

variable (hr : IsDesign r)
include hr

theorem adm_zero (hγ : 1 ≤ γ) (hE : γ ∉ exceptional r (density r)) : ∀ᵐ θ ∂angM, AdmF 0 (mrat r γ θ) := by
  rcases eq_or_lt_of_le hγ with h | h
  · rw [ae_angM]
    filter_upwards [dens_one hr] with θ h1 hθ
    have h2 : mrat r γ θ = 1 := by
      rw [mrat, ← h, h1, circRatio]
      exact div_self (hr.pos _ (cos_mem_Ioo hθ)).ne'
    have h3 : ∀ k : ℤ, (1 : ℝ) / 2 ≠ k := fun k h4 => by
      have h5 : (1 : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; linarith
      have h6 : (1 : ℤ) = 2 * k := by exact_mod_cast h5
      lia
    rw [h2]
    exact ⟨fun k => by rw [add_zero]; exact h3 k, fun k => by rw [sub_zero]; exact h3 k⟩
  · have h1 : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), ∀ k : ℤ, density r γ x / (2 * rho r x) ≠ k := by
      rw [exceptional_eq] at hE
      rw [ae_all_iff]
      intro k
      have h2 : ¬(0 < volume.restrict (Set.Ioo (-1 : ℝ) 1) (exceptionalSet r k γ)) := fun h3 => hE ⟨h, k, h3⟩
      rw [ae_iff]
      simpa [exceptionalSet] using h2
    rw [ae_cos_iff] at h1
    rw [ae_angM]
    filter_upwards [h1] with θ h2 hθ
    have h3 : ∀ k : ℤ, mrat r γ θ / 2 ≠ k := fun k => by
      rw [← ratio_eq_mrat hθ]
      exact h2 k
    exact ⟨fun k => by rw [add_zero]; exact h3 k, fun k => by rw [sub_zero]; exact h3 k⟩

/-- The residual `f - E f̂` is a null polynomial, and the bias is its squared norm and its product with
`f`, by (5.2) of the written proof. -/
theorem residual_props (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) {φ : ℕ → ℝ[X]} (hφ : IsOrthonormal (jacobi α β) φ)
    {closed : Bool} {n p : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : IsNodes r closed n x) (hnp : n ≤ p) {f : ℝ[X]}
    (hf : f.degree < p) : ∃ q : ℝ[X], IsNull x p q ∧ bias (jacobi α β) φ x p f = normSq (jacobi α β) q ∧
      ∀ v : ℝ[X], IsNull x p v → ∫ θ, hatf α β v θ * hatf α β f θ ∂angM = ∫ θ, hatf α β v θ * hatf α β q θ ∂angM := by
  have hw := isWeight_jacobi hα hβ
  have hinj := (hx.strictMono hr hn).injective
  refine ⟨f - fit φ x p (fun i => f.eval (x i)), ⟨?_, fun i => ?_⟩, bias_eq _ _ _ _ _, fun v hv => ?_⟩
  · exact (degree_sub_le _ _).trans_lt (max_lt hf (degree_fit_lt hφ _ _ _))
  · rw [eval_sub, eval_fit hw hφ hinj hnp, sub_self]
  · rw [← form_eq_integral hα hβ hw, ← form_eq_integral hα hβ hw, map_sub, form_comm hw v (fit _ _ _ _),
      form_fit_eq_zero hw hφ _ hinj hv.1 hv.2, sub_zero]

/-- The upper bound for the bias, by Lemma 7(i) of the written proof. -/
theorem bias_upper (hs : IsLocallyHolder r) (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) (hγ : 1 ≤ γ)
    (hE : γ ∉ exceptional r (density r)) {φ : ℕ → ℝ[X]} (hφ : IsOrthonormal (jacobi α β) φ) (f : ℝ[X]) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ (closed : Bool) (x : Fin n → ℝ) (p : ℕ), IsNodes r closed n x → n ≤ p →
      (p : ℝ) ≤ γ * n → f.degree < p →
        bias (jacobi α β) φ x p f ≤ biasLimit r (jacobi α β) (density r γ) f + ε := by
  have hadm := adm_zero hr hγ hE
  filter_upwards [projection_bound hα hβ hr hs hγ hadm (memLp_hatf hα hβ f) hε, eventually_ge_atTop 2]
    with n h1 hn closed x p hx hnp hpγ hf
  obtain ⟨q, hq, h2, h3⟩ := residual_props hr hα hβ hφ hn hx hnp hf
  have hB0 : 0 ≤ biasLimit r (jacobi α β) (density r γ) f := by
    rw [biasLimit_eq hα hβ]
    refine integral_nonneg_of_ae ?_
    filter_upwards [(mrat_facts hr hγ).2] with θ hθ
    exact mul_nonneg (sq_nonneg _) (biasFactor_mem (by linarith)).1
  have h20 : 0 ≤ normSq (jacobi α β) q := by
    rw [normSq_eq_integral hα hβ]; exact integral_nonneg fun θ => sq_nonneg _
  rw [h2]
  rcases eq_or_lt_of_le h20 with h0 | h0
  · rw [← h0]; linarith
  set N := normSq (jacobi α β) q with hN
  have hsN := Real.sqrt_pos.2 h0
  have hsN2 := Real.sq_sqrt h0.le
  have hu : ∀ θ, hatf α β (Polynomial.C (√N)⁻¹ * q) θ = (√N)⁻¹ * hatf α β q θ := fun θ => by
    simp only [hatf, trv, eval_mul, eval_C]
    ring
  have hN2 : ∫ θ, hatf α β q θ * hatf α β q θ ∂angM = N := by
    rw [hN, normSq_eq_integral hα hβ]
    exact integral_congr_ae (Eventually.of_forall fun θ => by ring)
  have hsys : IsNullSys α β x p (fun _ : Fin 1 => Polynomial.C (√N)⁻¹ * q) := by
    constructor
    · intro i
      constructor
      · rw [← mem_degreeLT, ← smul_eq_C_mul]
        exact Submodule.smul_mem _ _ (mem_degreeLT.2 hq.1)
      · intro j
        rw [eval_mul, hq.2 j, mul_zero]
    · intro i j
      rw [ite_eq_left (Subsingleton.elim i j)]
      simp only [hu]
      have e1 : ∀ θ, (√N)⁻¹ * hatf α β q θ * ((√N)⁻¹ * hatf α β q θ) = ((√N)⁻¹) ^ 2 * (hatf α β q θ * hatf α β q θ) :=
        fun θ => by ring
      simp only [e1]
      rw [integral_const_mul, hN2, inv_pow, hsN2, inv_mul_cancel₀ h0.ne']
  obtain ⟨a, b, -, -, -, h5⟩ := h1 closed x p 1 _ hx hnp hpγ hsys
  have h6 : pcoef r α β closed n (hatf α β f) 0 (Polynomial.C (√N)⁻¹ * q) = ((√N : ℝ) : ℂ) := by
    rw [pcoef]
    have e1 : ∀ θ, ((hatf α β (Polynomial.C (√N)⁻¹ * q) θ * hatf α β f θ : ℝ) : ℂ) * wave 0 (phs r closed n θ) =
        (((√N)⁻¹ * (hatf α β q θ * hatf α β f θ) : ℝ) : ℂ) := fun θ => by
      rw [wave_zero_left, mul_one, hu, mul_assoc]
    simp only [e1]
    rw [integral_complex_ofReal, integral_const_mul, h3 q hq, hN2]
    congr 1
    rw [inv_mul_eq_div, div_eq_iff hsN.ne', ← sq, hsN2]
  simp only [Finset.univ_unique, Finset.sum_singleton] at h5
  rw [h6, Complex.norm_real, Real.norm_eq_abs, sq_abs, hsN2] at h5
  have h7 : ∫ θ, hatf α β f θ ^ 2 * dfac 0 (mrat r γ θ) ∂angM = biasLimit r (jacobi α β) (density r γ) f := by
    rw [biasLimit_eq hα hβ]
    refine integral_congr_ae ?_
    filter_upwards [hadm, (mrat_facts hr hγ).2] with θ e1 e2
    rw [dfac_zero e1 e2]
  have h8 := (integral_nonneg fun θ => add_nonneg (sq_nonneg _) (sq_nonneg _)).trans h5
  rw [h7] at h8
  linarith

end

end ExponentialWindow
