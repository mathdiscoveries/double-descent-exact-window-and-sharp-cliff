/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.NullSystem
public import ExponentialWindowDoubleDescentPolynomialRegression.ChebKernel
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# An orthonormal system of null polynomials and the diagonal of the kernel

For `p ≥ n` there are `p - n` orthonormal null polynomials for `n` nodes. The sum of their squares at a point is at
most the diagonal `κ_p(x,x)` of the reproducing kernel. The integral of this diagonal is `p`, and
divided by `n` it is at least `γ/π - o(1)` at every angle in `(0, π)`, for `p_n/n → γ`. The written proof uses the upper bound
(J1) for the diagonal instead.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

variable {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) {φ : ℕ → ℝ[X]} (hφ : IsOrthonormal (jacobi α β) φ)

/-- The diagonal `∑_{k<p} φ_k(cos θ)² ω(θ)²` of the kernel in the angle. -/
def kap (α β : ℝ) (φ : ℕ → ℝ[X]) (p : ℕ) (θ : ℝ) : ℝ := ∑ k : Fin p, hatf α β (φ k) θ ^ 2

theorem hatf_comb (p : ℕ) (c : Fin p → ℝ) (θ : ℝ) : hatf α β (comb φ p c) θ = ∑ k, c k * hatf α β (φ k) θ := by
  simp only [hatf, trv, comb_apply, eval_finsetSum, eval_mul, eval_C, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem kap_nonneg (p : ℕ) (θ : ℝ) : 0 ≤ kap α β φ p θ := Finset.sum_nonneg fun _ _ => sq_nonneg _

include hα hβ

omit hα hβ in
/-- `n` linear conditions leave at least `p - n` orthonormal vectors. -/
theorem exists_kernel_vectors {n p : ℕ} (hnp : n ≤ p) (L : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] (Fin n → ℝ)) :
    ∃ v : Fin (p - n) → EuclideanSpace ℝ (Fin p), Orthonormal ℝ v ∧ ∀ i, L (v i) = 0 := by
  have h1 := L.finrank_range_add_finrank_ker
  have h2 : Module.finrank ℝ (LinearMap.range L) ≤ n := by
    refine (Submodule.finrank_le _).trans (le_of_eq ?_)
    simp
  rw [finrank_euclideanSpace, Fintype.card_fin] at h1
  have h3 : p - n ≤ Module.finrank ℝ (LinearMap.ker L) := by lia
  set b := stdOrthonormalBasis ℝ (LinearMap.ker L) with hb
  refine ⟨fun i => (b (Fin.castLE h3 i) : EuclideanSpace ℝ (Fin p)), ?_, fun i => ?_⟩
  · exact (b.orthonormal.comp_linearIsometry (LinearMap.ker L).subtypeₗᵢ).comp _ (Fin.castLE_injective h3)
  · exact (b (Fin.castLE h3 i)).2

include hφ

theorem exists_nullSys {n p : ℕ} (hnp : n ≤ p) (x : Fin n → ℝ) : ∃ u : Fin (p - n) → ℝ[X],
    IsNullSys α β x p u ∧ ∀ θ, ∑ i, hatf α β (u i) θ ^ 2 ≤ kap α β φ p θ := by
  have hw := isWeight_jacobi hα hβ
  set L : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi fun i => (Polynomial.leval (x i)) ∘ₗ (comb φ p) ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).toLinearMap
  obtain ⟨v, hv, h0⟩ := exists_kernel_vectors hnp L
  refine ⟨fun i => comb φ p (v i).ofLp, ⟨fun i => ⟨degree_comb_lt hφ _, fun j => ?_⟩, fun i j => ?_⟩, fun θ => ?_⟩
  · exact congrFun (h0 i) j
  · rw [← form_eq_integral hα hβ hw, form_comb hw hφ]
    have h1 := orthonormal_iff_ite.1 hv i j
    rw [← h1, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  · have h1 := hv.sum_inner_products_le (x := WithLp.toLp 2 fun k : Fin p => hatf α β (φ k) θ) (s := Finset.univ)
    rw [EuclideanSpace.norm_sq_eq] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    refine le_trans (le_of_eq ?_) h1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hatf_comb, PiLp.inner_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]

theorem integral_kap (p : ℕ) : Integrable (kap α β φ p) angM ∧ ∫ θ, kap α β φ p θ ∂angM = p := by
  have h1 : ∀ k : Fin p, Integrable (fun θ => hatf α β (φ k) θ ^ 2) angM := fun k =>
    (memLp_hatf hα hβ _).integrable_sq
  refine ⟨integrable_finsetSum _ fun k _ => h1 k, ?_⟩
  unfold kap
  rw [integral_finsetSum _ fun k _ => h1 k]
  have h2 : ∀ k : Fin p, ∫ θ, hatf α β (φ k) θ ^ 2 ∂angM = 1 := fun k => by
    rw [← normSq_eq_integral hα hβ, normSq_eq_form (isWeight_jacobi hα hβ), form_phi (isWeight_jacobi hα hβ) hφ,
      ite_eq_left rfl]
  simp [h2]

theorem sq_hatf_le {p : ℕ} {q : ℝ[X]} (hq : q.degree < p) (θ : ℝ) :
    hatf α β q θ ^ 2 ≤ normSq (jacobi α β) q * kap α β φ p θ := by
  have hw := isWeight_jacobi hα hβ
  obtain ⟨c, rfl⟩ := exists_comb hw hφ hq
  rw [hatf_comb, normSq_comb hw hφ, kap]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The lower bound for the diagonal of the kernel at a fixed angle. -/
theorem kap_lower {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioo 0 Real.pi) {γ : ℝ} (hγ : 0 < γ) {p : ℕ → ℕ}
    (hp : Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 γ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, γ / Real.pi - ε ≤ kap α β φ (p n) θ₀ / n := by
  have hpi := Real.pi_pos
  obtain ⟨hc, hpos, hmul, G, hG⟩ := exists_wq_bound hα hβ
  have hx₀ := cos_mem_Ioo hθ
  set W := wq α β (Real.cos θ₀) with hW
  have hW0 : 0 < W := hpos _ hx₀
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG _ hx₀)
  have hp1 : ∀ᶠ n in atTop, 1 ≤ p n := by
    filter_upwards [(tendsto_order.1 hp).1 0 hγ] with n hn
    by_contra h
    have : p n = 0 := by lia
    rw [this] at hn
    simp at hn
  have ha := tendsto_ck_diag (θ := fun _ => θ₀) hθ tendsto_const_nhds hp hp1
  -- the choice of the neighbourhood
  obtain ⟨e, he, he2⟩ : ∃ e > 0, γ / Real.pi - ε < W / Real.pi * γ ^ 2 / ((W + e) * γ) := by
    have h1 : Tendsto (fun e : ℝ => W / Real.pi * γ ^ 2 / ((W + e) * γ)) (𝓝[>] 0)
        (𝓝 (W / Real.pi * γ ^ 2 / ((W + 0) * γ))) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have : ContinuousAt (fun e : ℝ => W / Real.pi * γ ^ 2 / ((W + e) * γ)) 0 := by
        refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
        rw [add_zero]
        positivity
      exact this
    have h2 : W / Real.pi * γ ^ 2 / ((W + 0) * γ) = γ / Real.pi := by
      rw [add_zero]
      field_simp
    rw [h2] at h1
    obtain ⟨e, h3, h4⟩ := (((tendsto_order.1 h1).1 (γ / Real.pi - ε) (by linarith)).and self_mem_nhdsWithin).exists
    exact ⟨e, h4, h3⟩
  have hcθ : ContinuousAt (fun θ => wq α β (Real.cos θ)) θ₀ :=
    ContinuousAt.comp (f := Real.cos) (hc.continuousAt (Ioo_mem_nhds hx₀.1 hx₀.2)) Real.continuous_cos.continuousAt
  obtain ⟨ρ, hρ, hnear⟩ := Metric.continuousAt_iff.1 hcθ e he
  set B := G * (Real.pi / ρ) ^ 2 with hB
  -- the norm of the kernel in `L²(w)`
  have hnorm : ∀ n, 1 ≤ p n → normSq (jacobi α β) (ck (p n) θ₀) ≤
      (W + e) * (ck (p n) θ₀).eval (Real.cos θ₀) + B := fun n hn => by
    have h1 : normSq arcsine (ck (p n) θ₀) = (ck (p n) θ₀).eval (Real.cos θ₀) := by
      rw [normSq_eq_form isWeight_arcsine, form_ck (degree_ck_lt _ _)]
    have h2 := integral_trv_sq (ck (p n) θ₀)
    rw [h1, ← integral_angM] at h2
    have h3 : (W + e) * (ck (p n) θ₀).eval (Real.cos θ₀) + B =
        ∫ θ, ((W + e) / Real.pi * trv (ck (p n) θ₀) θ ^ 2 + B / Real.pi) ∂angM := by
      rw [integral_add _ (integrable_const _), integral_const_mul, h2, integral_const, smul_eq_mul]
      · have h4 : angM.real Set.univ = Real.pi := by
          rw [angM, measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le hpi.le, sub_zero]
        rw [h4]
        field_simp
      · refine Integrable.const_mul ?_ _
        have : ContinuousOn (fun θ => trv (ck (p n) θ₀) θ ^ 2) (Set.Icc 0 Real.pi) :=
          ((continuous_trv _).pow 2).continuousOn
        exact (this.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    rw [h3, normSq_eq_integral hα hβ]
    refine integral_mono_ae (memLp_hatf hα hβ _).integrable_sq ?_ (ae_angM.2 (Eventually.of_forall fun θ hθ' => ?_))
    · refine Integrable.add (Integrable.const_mul ?_ _) (integrable_const _)
      have : ContinuousOn (fun θ => trv (ck (p n) θ₀) θ ^ 2) (Set.Icc 0 Real.pi) :=
          ((continuous_trv _).pow 2).continuousOn
      exact (this.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    · beta_reduce
      rw [hatf, mul_pow, omg_sq hα hβ hθ']
      set t := trv (ck (p n) θ₀) θ with ht
      have hwθ := hpos _ (cos_mem_Ioo hθ')
      by_cases hd : dist θ θ₀ < ρ
      · have h5 := hnear hd
        rw [Real.dist_eq] at h5
        have h6 := (abs_lt.1 h5).2
        have h7 : 0 ≤ B / Real.pi := by positivity
        have h8 : wq α β (Real.cos θ) / Real.pi * t ^ 2 ≤ (W + e) / Real.pi * t ^ 2 := by
          refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hpi.le) (sq_nonneg _)
          linarith
        linarith
      · push Not at hd
        rw [Real.dist_eq, abs_sub_comm] at hd
        have hne : θ₀ ≠ θ := fun h => by rw [h, sub_self, abs_zero] at hd; linarith
        have h5 := abs_eval_ck_le hn ⟨hθ.1.le, hθ.2.le⟩ ⟨hθ'.1.le, hθ'.2.le⟩ hne
        have h6 : |t| ≤ Real.pi / ρ := h5.trans (div_le_div_of_nonneg_left hpi.le hρ hd)
        have h7 : t ^ 2 ≤ (Real.pi / ρ) ^ 2 := by
          rw [← sq_abs t]
          exact pow_le_pow_left₀ (abs_nonneg _) h6 2
        have h8 : wq α β (Real.cos θ) ≤ G := (le_abs_self _).trans (hG _ (cos_mem_Ioo hθ'))
        have h9 : wq α β (Real.cos θ) / Real.pi * t ^ 2 ≤ B / Real.pi := by
          rw [hB, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (mul_le_mul h8 h7 (sq_nonneg _) hG0) hpi.le
        have h10 : 0 ≤ (W + e) / Real.pi * t ^ 2 := by positivity
        linarith
  -- the limit
  have hlim : Tendsto (fun n : ℕ => W / Real.pi * ((ck (p n) θ₀).eval (Real.cos θ₀) / n) ^ 2 /
      ((W + e) * ((ck (p n) θ₀).eval (Real.cos θ₀) / n) + B / n)) atTop
      (𝓝 (W / Real.pi * γ ^ 2 / ((W + e) * γ + 0))) := by
    refine Tendsto.div ((ha.pow 2).const_mul _) ((ha.const_mul _).add (tendsto_const_div_atTop_nhds_zero_nat B)) ?_
    rw [add_zero]
    positivity
  rw [add_zero] at hlim
  filter_upwards [(tendsto_order.1 hlim).1 _ he2, hp1, eventually_ge_atTop 1, (tendsto_order.1 ha).1 0 hγ]
    with n h1 h2 h3 h4
  refine h1.le.trans ?_
  have hn : (0 : ℝ) < n := by exact_mod_cast h3
  set a := (ck (p n) θ₀).eval (Real.cos θ₀) with ha'
  have ha0 : 0 < a := by
    have := mul_pos h4 hn
    rwa [div_mul_cancel₀ _ hn.ne'] at this
  have h5 := sq_hatf_le hα hβ hφ (degree_ck_lt (p n) θ₀) θ₀
  rw [hatf, mul_pow, omg_sq hα hβ hθ, trv, ← ha'] at h5
  have hB0 : 0 ≤ B := by positivity
  have h6 := h5.trans (mul_le_mul_of_nonneg_right (hnorm n h2) (kap_nonneg _ _))
  rw [← ha', ← hW] at h6
  have h7 : 0 < (W + e) * a + B := by positivity
  have h8 : W / Real.pi * (a / n) ^ 2 / ((W + e) * (a / n) + B / n) = W / Real.pi * a ^ 2 / ((W + e) * a + B) / n := by
    field_simp
  rw [h8]
  refine div_le_div_of_nonneg_right ?_ hn.le
  rw [div_le_iff₀ h7]
  linarith

end

end ExponentialWindow
