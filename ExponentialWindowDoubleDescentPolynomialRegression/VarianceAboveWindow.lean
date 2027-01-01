/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.VarianceLimits
public import ExponentialWindowDoubleDescentPolynomialRegression.VarianceRate
public import ExponentialWindowDoubleDescentPolynomialRegression.InvInterpProps

/-!
# Part (4): the variance above the window

For `γ > γ₊` the whole variance is stable (Lemma 4), so the two bounds of Lemma 5 give the limit.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

variable {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) {φ : ℕ → ℝ[X]}
  (hφ : IsOrthonormal (jacobi α β) φ)

include hα hβ hφ

/-- The squared norm of a difference of interpolants. -/
theorem normSq_fit_sub_le {n p : ℕ} (x : Fin n → ℝ) (y y' : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    normSq (jacobi α β) (fit φ x p (y - y')) ≤
      (1 + t) * normSq (jacobi α β) (fit φ x p y) + (1 + 1 / t) * normSq (jacobi α β) (fit φ x p y') := by
  have hw := isWeight_jacobi hα hβ
  have h1 : fit φ x p (y - y') = fit φ x p y - fit φ x p y' := by
    rw [← fitLin_apply, map_sub, fitLin_apply, fitLin_apply]
  set P := fit φ x p y with hP
  set Q := fit φ x p y' with hQ
  have h2 : 0 ≤ normSq (jacobi α β) (Polynomial.C t * P + Q) := by
    refine normSq_nonneg_of_comb hw hφ (p := p) ?_
    refine (degree_add_le _ _).trans_lt (max_lt ?_ (degree_fit_lt hφ _ _ _))
    rw [degree_C_mul ht.ne']
    exact degree_fit_lt hφ _ _ _
  have h3 : normSq (jacobi α β) (Polynomial.C t * P + Q) = t ^ 2 * normSq (jacobi α β) P +
      2 * t * form (jacobi α β) hw P Q + normSq (jacobi α β) Q := by
    rw [normSq_eq_form hw, normSq_eq_form hw, normSq_eq_form hw, ← smul_eq_C_mul]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [form_comm hw Q P]
    ring
  rw [h1, normSq_sub hw]
  rw [h3] at h2
  have h4 : 0 ≤ t * normSq (jacobi α β) P + 2 * form (jacobi α β) hw P Q +
      1 / t * normSq (jacobi α β) Q := by
    have := div_nonneg h2 ht.le
    refine this.trans (le_of_eq ?_)
    field_simp
  linarith

end

section

variable {r : ℝ → ℝ} (hr : IsDesign r)

include hr

theorem exists_ratio_lt (h : ∃ t ∈ Set.Icc (-1 : ℝ) 1, r t ≠ 1) :
    ∃ t ∈ Set.Ioo (-1 : ℝ) 1, r t < ratioMax r := by
  have h1 := ((ratio_bounds r hr).2.2.2.2.2 h).2
  by_contra hcon
  push Not at hcon
  have h2 := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (-1 : ℝ) ≤ 1)
    (intervalIntegrable_arcsine.const_mul (ratioMax r)) hr.intervalIntegrable_rho fun t ht =>
      mul_le_mul_of_nonneg_right (hcon t ht) (arcsine_pos ht).le
  rw [intervalIntegral.integral_const_mul, integral_arcsine, hr.mass, mul_one] at h2
  linarith

theorem varLimit_lt_one {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) {γ : ℝ} (hγ : ratioMax r ≤ γ)
    (h : ∃ t ∈ Set.Ioo (-1 : ℝ) 1, r t < γ) : varLimit r (jacobi α β) γ < 1 := by
  have hw := isWeight_jacobi hα hβ
  have hi := (integrals_converge r hr α β hα hβ).1 γ hγ
  have h1 : 1 - varLimit r (jacobi α β) γ =
      ∫ t in Set.Ioo (-1 : ℝ) 1, (jacobi α β t - invInterp (γ / r t) * jacobi α β t) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_sub hw.integrable hi, hw.integral_eq_one, varLimit]
  have hii := (hw.integrable.sub hi)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at hii
  have hnn : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ jacobi α β t - invInterp (γ / r t) * jacobi α β t :=
    fun t ht => by
      have h2 := invInterp_le_one (one_le_div_ratio hr hγ ht)
      have h3 := jacobi_pos hα hβ ht
      nlinarith
  obtain ⟨t₀, ht₀, hlt⟩ := h
  have hopen : IsOpen (Set.Ioo (-1 : ℝ) 1 ∩ r ⁻¹' Set.Iio γ) :=
    (hr.continuousOn.mono Set.Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo isOpen_Iio
  have hpos : 0 < ∫ t in Set.Ioo (-1 : ℝ) 1, (jacobi α β t - invInterp (γ / r t) * jacobi α β t) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hii).2 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hnn t ht
    · refine (hopen.measure_pos volume ⟨t₀, ht₀, hlt⟩).trans_le (measure_mono fun t ht => ⟨?_, ht.1⟩)
      have h2 := invInterp_lt_one ((one_lt_div (hr.pos t ht.1)).2 ht.2)
      have h3 := jacobi_pos hα hβ ht.1
      refine ne_of_gt ?_
      nlinarith
  linarith

theorem tendsto_varLimit {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) :
    Tendsto (varLimit r (jacobi α β)) (𝓝[>] ratioMax r)
      (𝓝 (varLimit r (jacobi α β) (ratioMax r))) := by
  have hw := isWeight_jacobi hα hβ
  unfold varLimit
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (jacobi α β) ?_ ?_
    hw.integrable ?_
  · filter_upwards [self_mem_nhdsWithin] with γ hγ
    rw [Set.uIoc_of_le (by norm_num)]
    exact ((integrals_converge r hr α β hα hβ).1 γ (le_of_lt hγ)).1.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with γ hγ
    have h1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff]
    filter_upwards [h1] with t h1 ht
    rw [Set.uIoc_of_le (by norm_num)] at ht
    have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 h1⟩
    have h2 := one_le_div_ratio hr (le_of_lt hγ) ht'
    have h3 := jacobi_pos hα hβ ht'
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (invInterp_nonneg h2) h3.le)]
    exact mul_le_of_le_one_left h3.le (invInterp_le_one h2)
  · have h1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff]
    filter_upwards [h1] with t h1 ht
    rw [Set.uIoc_of_le (by norm_num)] at ht
    have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 h1⟩
    refine Tendsto.mul_const _ ?_
    have h2 : ContinuousWithinAt invInterp (Set.Ici 1) (ratioMax r / r t) :=
      invInterp_spec.1 _ (one_le_div_ratio hr le_rfl ht')
    refine h2.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((continuous_id.div_const (r t)).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with γ hγ using one_le_div_ratio hr (le_of_lt hγ) ht'

end

/-- **Part (4), the variance above the window.** Let `ρ = r η` be a design density with nodes `x`
under one of the two rules, and let `φ` be orthonormal for a Jacobi weight `w` with exponents at
least `-1/2`. For every fixed `γ > γ₊` the variance `V(n, ⌊γ n⌋)` tends to
`∫_{-1}^{1} v(γ/r(x)) w(x) dx`, which is less than `1`. As `γ` decreases to `γ₊`, this limit tends
to its value at `γ₊`, which is less than `1` if `r` is not `1` everywhere on `[-1, 1]`, and equal to
`1` if it is. -/
theorem variance_above_window (r : ℝ → ℝ) (hr : IsDesign r) (α β : ℝ) (hα : -1 / 2 ≤ α)
    (hβ : -1 / 2 ≤ β) (φ : ℕ → ℝ[X]) (hφ : IsOrthonormal (jacobi α β) φ) (closed : Bool)
    (x : ∀ n : ℕ, Fin n → ℝ) (hx : ∀ n, 2 ≤ n → IsNodes r closed n (x n)) :
    (∀ γ : ℝ, ratioMax r < γ →
        Tendsto (fun n : ℕ => variance φ (x n) ⌊γ * n⌋₊) atTop (𝓝 (varLimit r (jacobi α β) γ)) ∧
          varLimit r (jacobi α β) γ < 1) ∧
      Tendsto (varLimit r (jacobi α β)) (𝓝[>] ratioMax r)
        (𝓝 (varLimit r (jacobi α β) (ratioMax r))) ∧
      ((∃ t ∈ Set.Icc (-1 : ℝ) 1, r t ≠ 1) → varLimit r (jacobi α β) (ratioMax r) < 1) ∧
      ((∀ t ∈ Set.Icc (-1 : ℝ) 1, r t = 1) → varLimit r (jacobi α β) (ratioMax r) = 1) := by
  refine ⟨fun γ hγ => ⟨?_, ?_⟩, tendsto_varLimit hr hα hβ, fun h => ?_, fun h => ?_⟩
  · have hγ0 : 0 < γ := by linarith [hr.one_le_ratioMax]
    have hγ1 : 1 ≤ γ := by linarith [hr.one_le_ratioMax]
    have hp := tendsto_floor_div hγ0.le
    have hnp : ∀ᶠ n : ℕ in atTop, n ≤ ⌊γ * n⌋₊ := Eventually.of_forall fun n =>
      Nat.le_floor (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    -- stability for a slightly smaller ratio
    obtain ⟨C, n₀, hC, hfit⟩ := exists_fit_le hr hα hβ
      (show ratioMax r < (ratioMax r + γ) / 2 by linarith)
    have hstab : ∀ᶠ n : ℕ in atTop, ∀ y, normSq (jacobi α β) (fit φ (x n) ⌊γ * n⌋₊ y) ≤
        C / n * ∑ i, y i ^ 2 := by
      filter_upwards [hp.eventually_const_lt (show (ratioMax r + γ) / 2 < γ by linarith),
        eventually_ge_atTop n₀, eventually_ge_atTop 2] with n h1 h2 h3 y
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      rw [lt_div_iff₀ hn0] at h1
      exact hfit φ hφ closed n h2 h3 (x n) (hx n h3) _ h1.le y
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlo := variance_ge_limit hr hx hα hβ hφ hγ.le hp hnp (half_pos hε)
    have hup := form_le_limit (R := fun n y => normSq (jacobi α β) (fit φ (x n) ⌊γ * n⌋₊ y)) hr hx
      hα hβ hφ hγ.le hp hnp hC
      (fun n y => normSq_nonneg_of_comb (isWeight_jacobi hα hβ) hφ (degree_fit_lt hφ _ _ _))
      (fun n y y' t ht => normSq_fit_sub_le hα hβ hφ (x n) y y' ht)
      (Eventually.of_forall fun n y => le_rfl) hstab (half_pos hε)
    refine Filter.eventually_atTop.1 ?_
    filter_upwards [hlo, hup] with n h1 h2
    rw [← variance_eq_sum (isWeight_jacobi hα hβ) hφ] at h2
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · exact varLimit_lt_one hr hα hβ hγ.le ⟨0, by norm_num, (hr.le_ratioMax (by norm_num)).trans_lt hγ⟩
  · exact varLimit_lt_one hr hα hβ le_rfl (exists_ratio_lt hr h)
  · have h1 : ratioMax r = 1 := by
      obtain ⟨t, ht, h2⟩ := hr.isGreatest.1
      rw [← h2, h t ht]
    have hw := isWeight_jacobi hα hβ
    rw [h1, varLimit]
    refine Eq.trans ?_ hw.integral_eq_one
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have h3 : invInterp 1 = 1 := by
      have := (invInterp_spec.2 1 le_rfl).1
      simpa using this
    simp only [h t ht, div_one, h3, one_mul]

end ExponentialWindow
