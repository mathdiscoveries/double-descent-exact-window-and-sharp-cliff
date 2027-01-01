/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.FreqTail

/-!
# The trace identity

Lemma 8 of the written proof, for `γ ≥ 1`, `n ≤ p_n`, `p_n/n → γ` and a cut-off `ψ` that is close to the square root of the
density in the angle. The integral over all frequencies of `Φ_n(ξ) = ∑_j |∫ û_j ψ e_ξ|²` is for large `n` at
least `γ - 1` up to a small error, and the integral of the limit `Φ(ξ) = ∫ ψ² d_ξ` is at most `γ - 1`.
For locally Hölder continuous `r` and `γ > 1`, `exists_frequency` in `GoodFreq.lean` derives from this, from
`limsup Φ_n ≤ Φ` and from the small tails that in every interval about `0` there is a frequency at which
`Φ_n ≥ Φ - ε` for infinitely many of the given `n`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

variable {r : ℝ → ℝ} {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) (hr : IsDesign r)

/-- `Φ_n(ξ)`. -/
def phiN (r : ℝ → ℝ) (α β : ℝ) (closed : Bool) (n : ℕ) (ψ : ℝ → ℝ) {j : ℕ} (u : Fin j → ℝ[X]) (ξ : ℝ) : ℝ :=
  ∑ i, ‖pcoef r α β closed n ψ ξ (u i)‖ ^ 2

theorem phiN_nonneg (closed : Bool) (n : ℕ) (ψ : ℝ → ℝ) {j : ℕ} (u : Fin j → ℝ[X]) (ξ : ℝ) :
    0 ≤ phiN r α β closed n ψ u ξ := Finset.sum_nonneg fun _ _ => sq_nonneg _

include hα hβ hr

theorem phiN_le (closed : Bool) {n p j : ℕ} {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 angM) {x : Fin n → ℝ} {u : Fin j → ℝ[X]}
    (hu : IsNullSys α β x p u) (ξ : ℝ) : phiN r α β closed n ψ u ξ ≤ 4 * ∫ θ, ψ θ ^ 2 ∂angM := by
  obtain ⟨a, b, -, -, h1, h2⟩ := pcoef_sum hα hβ hr hu closed hψ ξ
  set Φ := phiN r α β closed n ψ u ξ with hΦ
  have hΦ0 : 0 ≤ Φ := phiN_nonneg _ _ _ _ _
  set N := ∫ θ, ψ θ ^ 2 ∂angM with hN
  have hN0 : 0 ≤ N := integral_nonneg fun θ => sq_nonneg _
  have hna : ∀ q : ℝ[X], 0 ≤ normSq (jacobi α β) q := fun q => by
    rw [normSq_eq_integral hα hβ]; exact integral_nonneg fun θ => sq_nonneg _
  have h1' : normSq (jacobi α β) a + normSq (jacobi α β) b = Φ := h1
  have hcb : ∀ q : ℝ[X], ‖pcoef r α β closed n ψ ξ q‖ ≤ √(normSq (jacobi α β) q) * √N := fun q => by
    have h3 := norm_integral_mul_le (memLp_hatf hα hβ q) hψ (a := fun θ => wave ξ (phs r closed n θ)) (C := 1)
      (Eventually.of_forall fun θ => (norm_wave _ _).le) zero_le_one
    rwa [one_mul, ← normSq_eq_integral hα hβ] at h3
  have h3 : ‖((Φ : ℝ) : ℂ)‖ ≤ √Φ * √N + √Φ * √N := by
    have h2' : pcoef r α β closed n ψ ξ a - Complex.I * pcoef r α β closed n ψ ξ b = ((Φ : ℝ) : ℂ) := h2
    rw [← h2']
    refine (norm_sub_le _ _).trans (add_le_add ((hcb a).trans ?_) ?_)
    · exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [hna b])) (Real.sqrt_nonneg _)
    · rw [norm_mul, Complex.norm_I, one_mul]
      exact (hcb b).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [hna a])) (Real.sqrt_nonneg _))
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΦ0] at h3
  have h4 := Real.sqrt_nonneg Φ
  have h5 := Real.sqrt_nonneg N
  have h6 := Real.sq_sqrt hΦ0
  have h7 := Real.sq_sqrt hN0
  have h8 : √Φ ≤ 2 * √N := by
    by_contra h9
    push Not at h9
    nlinarith
  calc Φ = √Φ ^ 2 := h6.symm
    _ ≤ (2 * √N) ^ 2 := pow_le_pow_left₀ h4 h8 2
    _ = 4 * N := by rw [mul_pow, h7]; norm_num

theorem measurable_phiN (closed : Bool) (n : ℕ) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 angM) {j : ℕ} (u : Fin j → ℝ[X]) :
    Measurable (phiN r α β closed n ψ u) := by
  unfold phiN
  refine (continuous_finsetSum _ fun i _ => ?_).measurable
  exact (continuous_integral_wave (μ := angM) (F := fun θ => ((hatf α β (u i) θ * ψ θ : ℝ) : ℂ))
      (memLp_mul_integrable (memLp_hatf hα hβ _) hψ).ofReal (continuous_phs hr closed n).measurable).norm.pow 2

/-- The lower bound for the mass of the kernel against `Θ = ψ²/A`. -/
theorem kap_mass {φ : ℕ → ℝ[X]} (hφ : IsOrthonormal (jacobi α β) φ) {γ : ℝ} (hγ : 0 < γ) {p : ℕ → ℕ}
    (hp : Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 γ)) {Θ : ℝ → ℝ} (hΘ : AEStronglyMeasurable Θ angM)
    (hΘ1 : ∀ᵐ θ ∂angM, 0 ≤ Θ θ ∧ Θ θ ≤ 1) {e : ℝ} (he : 0 < e) : ∀ᶠ n : ℕ in atTop,
      n * (γ / Real.pi * ∫ θ, Θ θ ∂angM - e) ≤ ∫ θ, kap α β φ (p n) θ * Θ θ ∂angM := by
  have hpi := Real.pi_pos
  have hkm : ∀ n, AEStronglyMeasurable (kap α β φ n) angM := fun n => (integral_kap hα hβ hφ n).1.1
  have h1 : Tendsto (fun n : ℕ => ∫ θ, min (kap α β φ (p n) θ / n) (γ / Real.pi) * Θ θ ∂angM) atTop
      (𝓝 (∫ θ, γ / Real.pi * Θ θ ∂angM)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => γ / Real.pi) (fun n => ?_) (integrable_const _)
      (fun n => ?_) ?_
    · exact ((((hkm (p n)).aemeasurable.div_const _).min aemeasurable_const).mul hΘ.aemeasurable).aestronglyMeasurable
    · filter_upwards [hΘ1] with θ h2
      have h3 : 0 ≤ min (kap α β φ (p n) θ / n) (γ / Real.pi) :=
        le_min (div_nonneg (kap_nonneg _ _) (Nat.cast_nonneg _)) (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h3 h2.1)]
      exact (mul_le_of_le_one_right h3 h2.2).trans (min_le_right _ _)
    · refine ae_angM.2 (Eventually.of_forall fun θ hθ => Tendsto.mul_const _ ?_)
      refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n => (min_le_right _ _).trans_lt ha⟩
      filter_upwards [kap_lower hα hβ hφ hθ hγ hp (ε := (γ / Real.pi - a) / 2) (by linarith)] with n hn
      exact lt_min (by linarith) ha
  rw [integral_const_mul] at h1
  filter_upwards [(tendsto_order.1 h1).1 (γ / Real.pi * ∫ θ, Θ θ ∂angM - e) (by linarith),
    eventually_ge_atTop 1] with n h2 h3
  have hn : (0 : ℝ) < n := by exact_mod_cast h3
  have hi : Integrable (fun θ => kap α β φ (p n) θ / n * Θ θ) angM :=
    ((integral_kap hα hβ hφ (p n)).1.div_const _).mul_bdd (c := 1) hΘ (by
      filter_upwards [hΘ1] with θ h4
      rw [Real.norm_eq_abs, abs_of_nonneg h4.1]
      exact h4.2)
  have h5 : ∫ θ, min (kap α β φ (p n) θ / n) (γ / Real.pi) * Θ θ ∂angM ≤ ∫ θ, kap α β φ (p n) θ / n * Θ θ ∂angM := by
    refine integral_mono_of_nonneg ?_ hi ?_
    · filter_upwards [hΘ1] with θ h2
      exact mul_nonneg (le_min (div_nonneg (kap_nonneg _ _) (Nat.cast_nonneg _)) (by positivity)) h2.1
    · filter_upwards [hΘ1] with θ h2
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) h2.1
  have h6 : ∫ θ, kap α β φ (p n) θ / n * Θ θ ∂angM = (∫ θ, kap α β φ (p n) θ * Θ θ ∂angM) / n := by
    rw [← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun θ => by ring)
  rw [h6] at h5
  have h7 := h2.le.trans h5
  rw [le_div_iff₀ hn] at h7
  linarith

/-- The total mass of `Φ_n` over all frequencies, (5.9) of the written proof with a small loss. -/
theorem total_mass {φ : ℕ → ℝ[X]} (hφ : IsOrthonormal (jacobi α β) φ) {γ : ℝ} (hγ : 1 ≤ γ) {p : ℕ → ℕ}
    (hp : Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 γ)) (hnp : ∀ n, n ≤ p n) {k : ℕ} {ψ χ χ' : ℝ → ℝ} {a b : ℝ}
    (h : IsCut r α β k ψ χ χ' a b) {η : ℝ} (hη : ∫ θ, (1 - ψ θ ^ 2 / adens r θ) ∂angM ≤ η) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ (closed : Bool) (x : Fin n → ℝ) (u : Fin (p n - n) → ℝ[X]), IsNullSys α β x (p n) u →
      (∀ θ, ∑ i, hatf α β (u i) θ ^ 2 ≤ kap α β φ (p n) θ) →
        ENNReal.ofReal (γ - 1 - γ * η - e) ≤ ∫⁻ ξ, ENNReal.ofReal (phiN r α β closed n ψ u ξ) := by
  have hpi := Real.pi_gt_three
  have hψ := h.memLp hα hβ hr
  set Θ := fun θ => ψ θ ^ 2 / adens r θ with hΘ
  have hΘm : AEStronglyMeasurable Θ angM :=
    (hψ.aestronglyMeasurable.pow 2).div₀ (continuous_adens hr).aestronglyMeasurable
  have hΘ1 : ∀ᵐ θ ∂angM, 0 ≤ Θ θ ∧ Θ θ ≤ 1 := ae_angM.2 (Eventually.of_forall fun θ hθ =>
    ⟨div_nonneg (sq_nonneg _) (adens_pos hr hθ).le, (div_le_one (adens_pos hr hθ)).2 (h.sq_le θ hθ)⟩)
  have hΘi : Integrable Θ angM := Integrable.of_bound hΘm 1 (hΘ1.mono fun θ h1 => by
    rw [Real.norm_eq_abs, abs_of_nonneg h1.1]; exact h1.2)
  have hvol : angM.real Set.univ = Real.pi := by
    rw [angM, measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le (by linarith), sub_zero]
  have hη' : Real.pi - η ≤ ∫ θ, Θ θ ∂angM := by
    have h1 : ∫ θ, (1 - ψ θ ^ 2 / adens r θ) ∂angM = Real.pi - ∫ θ, Θ θ ∂angM := by
      rw [integral_sub (integrable_const _) hΘi, integral_const, hvol, smul_eq_mul, mul_one]
    linarith
  filter_upwards [kap_mass hα hβ hr hφ (zero_lt_one.trans_le hγ) hp hΘm hΘ1 he, eventually_ge_atTop 2]
    with n h1 hn closed x u hu hku
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN := levN_bounds closed n
  have hN0 : 0 < levN closed n := by linarith [hN.1]
  -- Plancherel for one polynomial
  have hi : ∀ i, Integrable (fun θ => hatf α β (u i) θ ^ 2 * Θ θ) angM := fun i =>
    (memLp_hatf hα hβ _).integrable_sq.mul_bdd (c := 1) hΘm (hΘ1.mono fun θ h1 => by
      rw [Real.norm_eq_abs, abs_of_nonneg h1.1]; exact h1.2)
  have hsq : ∀ i θ, ‖((hatf α β (u i) θ * ψ θ : ℝ) : ℂ)‖ ^ 2 / adens r θ = hatf α β (u i) θ ^ 2 * Θ θ := fun i θ => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hΘ]
    ring
  have h2 : ∀ i, ∫⁻ ξ, ENNReal.ofReal (‖pcoef r α β closed n ψ ξ (u i)‖ ^ 2) =
      ENNReal.ofReal (1 / levN closed n * ∫ θ, hatf α β (u i) θ ^ 2 * Θ θ ∂angM) := fun i => by
    have h3 := lintegral_wave_sq hr (G := fun θ => ((hatf α β (u i) θ * ψ θ : ℝ) : ℂ))
      (memLp_mul_integrable (memLp_hatf hα hβ _) hψ).ofReal (by simp only [hsq]; exact hi i) closed hn
    simp only [hsq] at h3
    exact h3
  have hmeas : ∀ i, Measurable fun ξ => ENNReal.ofReal (‖pcoef r α β closed n ψ ξ (u i)‖ ^ 2) := fun i => by
    refine (((continuous_integral_wave (μ := angM) (F := fun θ => ((hatf α β (u i) θ * ψ θ : ℝ) : ℂ))
      (memLp_mul_integrable (memLp_hatf hα hβ _) hψ).ofReal
      (continuous_phs hr closed n).measurable).norm.pow 2)).measurable.ennreal_ofReal
  have h3 : ∫⁻ ξ, ENNReal.ofReal (phiN r α β closed n ψ u ξ) =
      ENNReal.ofReal (1 / levN closed n * ∑ i, ∫ θ, hatf α β (u i) θ ^ 2 * Θ θ ∂angM) := by
    have h4 : ∀ ξ, ENNReal.ofReal (phiN r α β closed n ψ u ξ) =
        ∑ i, ENNReal.ofReal (‖pcoef r α β closed n ψ ξ (u i)‖ ^ 2) := fun ξ =>
      ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _
    simp only [h4]
    rw [lintegral_finsetSum _ fun i _ => hmeas i, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
    · exact Finset.sum_congr rfl fun i _ => h2 i
    · intro i _
      refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
      filter_upwards [hΘ1] with θ h5
      exact mul_nonneg (sq_nonneg _) h5.1
  rw [h3]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the loss
  have hk := integral_kap hα hβ hφ (p n)
  have hki : Integrable (fun θ => kap α β φ (p n) θ * Θ θ) angM := hk.1.mul_bdd (c := 1) hΘm (hΘ1.mono fun θ h1 => by
      rw [Real.norm_eq_abs, abs_of_nonneg h1.1]; exact h1.2)
  have hsi : ∀ i, Integrable (fun θ => hatf α β (u i) θ ^ 2) angM := fun i => (memLp_hatf hα hβ _).integrable_sq
  have hone : ∀ i, ∫ θ, hatf α β (u i) θ ^ 2 ∂angM = 1 := fun i => by
    have h5 := hu.2 i i
    rw [ite_eq_left rfl] at h5
    rw [← h5]
    exact integral_congr_ae (Eventually.of_forall fun θ => by ring)
  have h6 : ((p n - n : ℕ) : ℝ) - ∑ i, ∫ θ, hatf α β (u i) θ ^ 2 * Θ θ ∂angM ≤
      p n - ∫ θ, kap α β φ (p n) θ * Θ θ ∂angM := by
    have e1 : ((p n - n : ℕ) : ℝ) = ∑ i, ∫ θ, hatf α β (u i) θ ^ 2 ∂angM := by simp [hone]
    have e2 : ((p n - n : ℕ) : ℝ) - ∑ i, ∫ θ, hatf α β (u i) θ ^ 2 * Θ θ ∂angM =
        ∫ θ, (∑ i, hatf α β (u i) θ ^ 2) * (1 - Θ θ) ∂angM := by
      rw [e1, ← Finset.sum_sub_distrib]
      have e3 : ∀ θ, (∑ i, hatf α β (u i) θ ^ 2) * (1 - Θ θ) =
          ∑ i, (hatf α β (u i) θ ^ 2 - hatf α β (u i) θ ^ 2 * Θ θ) := fun θ => by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp only [e3]
      have hd : ∀ i, Integrable (fun θ => hatf α β (u i) θ ^ 2 - hatf α β (u i) θ ^ 2 * Θ θ) angM :=
        fun i => (hsi i).sub (hi i)
      rw [integral_finsetSum _ fun i _ => hd i]
      exact Finset.sum_congr rfl fun i _ => (integral_sub (hsi i) (hi i)).symm
    have e4 : (p n : ℝ) - ∫ θ, kap α β φ (p n) θ * Θ θ ∂angM = ∫ θ, kap α β φ (p n) θ * (1 - Θ θ) ∂angM := by
      simp only [mul_sub, mul_one]
      rw [integral_sub hk.1 hki, hk.2]
    rw [e2, e4]
    refine integral_mono_of_nonneg ?_ ?_ ?_
    · filter_upwards [hΘ1] with θ h7
      exact mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith [h7.2])
    · simp only [mul_sub, mul_one]
      exact hk.1.sub hki
    · filter_upwards [hΘ1] with θ h7
      exact mul_le_mul_of_nonneg_right (hku θ) (by linarith [h7.2])
  rw [Nat.cast_sub (hnp n)] at h6
  have h8 : γ - γ * η ≤ γ / Real.pi * ∫ θ, Θ θ ∂angM := by
    have hη0 : 0 ≤ η := by
      refine le_trans (integral_nonneg_of_ae ?_) hη
      filter_upwards [hΘ1] with θ h7
      exact sub_nonneg.2 h7.2
    have h9 := mul_le_mul_of_nonneg_left hη' (show 0 ≤ γ / Real.pi by positivity)
    have h10 : γ / Real.pi * (Real.pi - η) = γ - γ * η / Real.pi := by field_simp
    have h11 : γ * η / Real.pi ≤ γ * η := div_le_self (by positivity) (by linarith)
    linarith
  set Sg := ∑ i, ∫ θ, hatf α β (u i) θ ^ 2 * Θ θ ∂angM with hSg
  have h12 : n * (γ - 1 - γ * η - e) ≤ Sg := by nlinarith
  have hSg0 : 0 ≤ Sg := Finset.sum_nonneg fun i _ => integral_nonneg_of_ae (by
      filter_upwards [hΘ1] with θ h5
      exact mul_nonneg (sq_nonneg _) h5.1)
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hN0]
  rcases le_total 0 (γ - 1 - γ * η - e) with h13 | h13
  · calc (γ - 1 - γ * η - e) * levN closed n ≤ (γ - 1 - γ * η - e) * n := mul_le_mul_of_nonneg_left hN.2 h13
      _ ≤ Sg := by linarith
  · exact (mul_nonpos_of_nonpos_of_nonneg h13 hN0.le).trans hSg0

end

end ExponentialWindow
