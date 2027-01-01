/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.VarianceBelow

/-!
# Part (1): the rate of the variance

For `γ ≥ 1` the uniform bounds for `n ≤ p ≤ Γ n` are used at `p/n → γ`. For `γ < 1` the bounds at slightly
smaller and larger ratios are used, together with the continuity of the rate.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

theorem tendsto_log_div : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
  have h := (Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ)))
  exact h.tendsto_div_nhds_zero

theorem tendsto_floor_div {γ : ℝ} (hγ : 0 ≤ γ) :
    Tendsto (fun n : ℕ => ((⌊γ * n⌋₊ : ℕ) : ℝ) / n) atTop (𝓝 γ) :=
  (tendsto_nat_floor_mul_div_atTop hγ).comp tendsto_natCast_atTop_atTop

section

variable {r : ℝ → ℝ} (hr : IsDesign r) {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) {φ : ℕ → ℝ[X]}
  (hφ : IsOrthonormal (jacobi α β) φ) {closed : Bool} {x : ∀ n : ℕ, Fin n → ℝ}
  (hx : ∀ n, 2 ≤ n → IsNodes r closed n (x n))

include hr hα hβ hφ hx in
theorem variance_rate_above {γ : ℝ} (hγ : 1 ≤ γ) :
    Tendsto (fun n : ℕ => Real.log (variance φ (x n) ⌊γ * n⌋₊) / n) atTop (𝓝 (rate r γ)) := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨C, hC, H⟩ := exists_variance_bounds hr hα hβ γ
  have hrc : Tendsto (fun n : ℕ => rate r (((⌊γ * n⌋₊ : ℕ) : ℝ) / n)) atTop (𝓝 (rate r γ)) :=
    (((rate_shape r hr).1 γ hγ0).continuousAt (Ioi_mem_nhds hγ0)).tendsto.comp
      (tendsto_floor_div hγ0.le)
  have hln := tendsto_log_div.const_mul C
  rw [mul_zero] at hln
  have hp : ∀ n : ℕ, n ≤ ⌊γ * n⌋₊ ∧ ((⌊γ * n⌋₊ : ℕ) : ℝ) ≤ γ * n := fun n => by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    exact ⟨Nat.le_floor (by nlinarith), Nat.floor_le (by positivity)⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- a node close to the point with the smallest potential
  set G := max (ratioMax r) γ with hG
  have hG1 : 1 ≤ G := hr.one_le_ratioMax.trans (le_max_left _ _)
  set δ := (ε / (128 * G)) ^ 4 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨n₀, hgap⟩ := exists_gap hr hδ0
  obtain ⟨n₁, h1⟩ := Metric.tendsto_atTop.1 hrc (ε / 4) (by positivity)
  obtain ⟨n₂, h2⟩ := Metric.tendsto_atTop.1 hln (ε / 4) (by positivity)
  refine ⟨max (max n₀ 2) (max n₁ n₂), fun n hn => ?_⟩
  have hn2' : 2 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2'
  have hn0 : (0 : ℝ) < n := by linarith
  have h1' := h1 n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have h2' := h2 n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  obtain ⟨hp1, hp2⟩ := hp n
  obtain ⟨b1, b2⟩ := H φ hφ closed n hn2' (x n) (hx n hn2') _ hp1 hp2
  set γ' := ((⌊γ * n⌋₊ : ℕ) : ℝ) / n with hγ'
  have hγ'1 : 1 ≤ γ' := (one_le_div hn0).2 (by exact_mod_cast hp1)
  have hγ'2 : γ' ≤ γ := (div_le_iff₀ hn0).2 hp2
  have hmc : IsCirc (dens r γ') G := (isCirc_dens hr (by linarith)).mono
    (max_le (le_max_left _ _) (hγ'2.trans (le_max_right _ _)))
  obtain ⟨ψ, hψ⟩ := (isLeast_pmin hmc).1
  obtain ⟨i, hi⟩ := (hgap closed n ((le_max_left _ _).trans ((le_max_left _ _).trans hn)) hn2' _
    (hx n hn2')).1 _ (cos_mem_Icc ψ)
  have hi2 := b2 i
  have hmin : cpot 0 (dens r γ') (Real.arccos (Real.cos ψ)) = pmin (dens r γ') := by
    have h3 := potential_cos hmc ψ
    have h4 := potential_cos hmc (Real.arccos (Real.cos ψ))
    rw [Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _), h3] at h4
    rw [← hψ]
    simp only [dens]
    linarith
  have hclose : cpot 0 (dens r γ') (Real.arccos (x n i)) - pmin (dens r γ') ≤ ε / 16 := by
    rw [← hmin]
    refine (le_abs_self _).trans ((abs_cpot_zero_sub_le hmc _ _).trans ?_)
    have h3 := abs_arccos_sub_le (hx n hn2' i).1 (cos_mem_Icc ψ)
    rw [abs_sub_comm (x n i)] at h3
    have h4 : √|Real.cos ψ - x n i| ≤ (ε / (128 * G)) ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      refine hi.trans (le_of_eq ?_)
      rw [hδ]
      ring
    have h5 : √|Real.arccos (x n i) - Real.arccos (Real.cos ψ)| ≤ 2 * (ε / (128 * G)) := by
      rw [Real.sqrt_le_left (by positivity)]
      calc _ ≤ Real.pi * √|Real.cos ψ - x n i| := h3
        _ ≤ 4 * (ε / (128 * G)) ^ 2 := by
            have := Real.pi_le_four
            gcongr
        _ = _ := by ring
    calc 2 * G * √|Real.arccos (x n i) - Real.arccos (Real.cos ψ)| ≤
          2 * G * (2 * (ε / (128 * G))) := by gcongr
      _ = ε / 32 := by field_simp; norm_num
      _ ≤ ε / 16 := by linarith
  rw [Real.dist_eq] at h1' h2' ⊢
  rw [sub_zero, mul_div_assoc'] at h2'
  have h3 := (abs_lt.1 h2').2
  obtain ⟨h4, h5⟩ := abs_lt.1 h1'
  set V := Real.log (variance φ (x n) ⌊γ * n⌋₊) with hV
  have u1 : V / n ≤ rate r γ' + C * Real.log n / n := by
    rw [div_le_iff₀ hn0]
    calc V ≤ _ := b1
      _ = _ := by field_simp
  have u2 : rate r γ' - ε / 4 - C * Real.log n / n ≤ V / n := by
    rw [le_div_iff₀ hn0]
    refine le_trans ?_ hi2
    have h6 := mul_le_mul_of_nonneg_left hclose hn0.le
    have h7 : (rate r γ' - ε / 4 - C * Real.log n / n) * n =
        n * rate r γ' - 4 * (n * (ε / 16)) - C * Real.log n := by field_simp; ring
    rw [h7]
    linarith
  exact abs_lt.2 ⟨by linarith, by linarith⟩

include hr hα hβ hφ hx in
theorem variance_rate_below {γ : ℝ} (h0 : 0 < γ) (hγ : γ < 1) :
    Tendsto (fun n : ℕ => Real.log (variance φ (x n) ⌊γ * n⌋₊) / n) atTop (𝓝 (rate r γ)) := by
  have hrc : ContinuousAt (rate r) γ := ((rate_shape r hr).1 γ h0).continuousAt (Ioi_mem_nhds h0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hrc (ε / 4) (by positivity)
  set η := min (δ / 2) (min (γ / 2) ((1 - γ) / 2)) with hη
  have hη0 : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by linarith))
  have e1 : η ≤ δ / 2 := min_le_left _ _
  have e2 : η ≤ γ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : η ≤ (1 - γ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have r1 := hδ' (x := γ + η) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη0]
    linarith)
  have r2 := hδ' (x := γ - η) (by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hη0]
    linarith)
  rw [Real.dist_eq] at r1 r2
  obtain ⟨C, n₀, H⟩ := variance_below_upper hr hα hβ hφ h0 (show γ < γ + η by linarith) (by linarith)
  obtain ⟨C', n₀', H'⟩ := variance_below_lower hr hα hβ hφ (show 0 < γ - η by linarith)
    (show γ - η < γ by linarith) hγ (ε := ε / 4) (by positivity)
  have hln := tendsto_log_div.const_mul (|C| + |C'|)
  rw [mul_zero] at hln
  obtain ⟨n₂, h2⟩ := Metric.tendsto_atTop.1 hln (ε / 4) (by positivity)
  obtain ⟨n₃, h3⟩ := exists_nat_gt (1 / γ)
  refine ⟨max (max n₀ n₀') (max (max n₂ n₃) 2), fun n hn => ?_⟩
  have hn2' : 2 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2'
  have hn0 : (0 : ℝ) < n := by linarith
  have hln0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have a1 := H closed n ((le_max_left _ _).trans ((le_max_left _ _).trans hn)) hn2' _ (hx n hn2')
  have a2 := H' closed n ((le_max_right _ _).trans ((le_max_left _ _).trans hn)) hn2' _ (hx n hn2')
  have a3 := h2 n ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn)))
  have hn3 : n₃ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hp : 1 ≤ ⌊γ * n⌋₊ := by
    refine Nat.le_floor ?_
    have h4 : 1 / γ < n := h3.trans_le (by exact_mod_cast hn3)
    rw [div_lt_iff₀ h0] at h4
    push_cast
    linarith
  have hpos := variance_pos (isWeight_jacobi hα hβ) hφ ((hx n hn2').strictMono hr hn2').injective
    (by omega) hp
  rw [← Real.log_le_iff_le_exp hpos] at a1
  rw [← Real.le_log_iff_exp_le hpos] at a2
  rw [Real.dist_eq] at a3 ⊢
  rw [sub_zero, mul_div_assoc'] at a3
  have a4 := (abs_lt.1 a3).2
  obtain ⟨r3, r4⟩ := abs_lt.1 r1
  obtain ⟨r5, r6⟩ := abs_lt.1 r2
  set V := Real.log (variance φ (x n) ⌊γ * n⌋₊) with hV
  have u0 : C * Real.log n ≤ (|C| + |C'|) * Real.log n := by
    gcongr
    linarith [le_abs_self C, abs_nonneg C']
  have u0' : C' * Real.log n ≤ (|C| + |C'|) * Real.log n := by
    gcongr
    linarith [le_abs_self C', abs_nonneg C]
  have u1 : V / n ≤ rate r (γ + η) + (|C| + |C'|) * Real.log n / n := by
    rw [div_le_iff₀ hn0]
    calc V ≤ n * rate r (γ + η) + (|C| + |C'|) * Real.log n := by linarith
      _ = _ := by field_simp
  have u2 : rate r (γ - η) - ε / 4 - (|C| + |C'|) * Real.log n / n ≤ V / n := by
    rw [le_div_iff₀ hn0]
    calc _ = n * (rate r (γ - η) - ε / 4) - (|C| + |C'|) * Real.log n := by field_simp
      _ ≤ V := by linarith
  exact abs_lt.2 ⟨by linarith, by linarith⟩

end

/-- **Part (1), the rate of the variance.** Let `ρ = r η` be a design density with nodes `x` under
one of the two rules, and let `φ` be orthonormal for a Jacobi weight with exponents at least `-1/2`.
For every fixed `γ > 0`, `(1/n) log V(n, ⌊γ n⌋) → Λ(γ)`. The rate depends neither on the weight nor
on the rule. `V(n,p) > 0` for `n ≥ 2` and `p ≥ 1`, so the logarithm is of a positive number for all
large `n`. For small `n` the number `⌊γ n⌋` can be `0`, which does not matter for the limit. -/
theorem variance_rate (r : ℝ → ℝ) (hr : IsDesign r) (α β : ℝ) (hα : -1 / 2 ≤ α)
    (hβ : -1 / 2 ≤ β) (φ : ℕ → ℝ[X]) (hφ : IsOrthonormal (jacobi α β) φ) (closed : Bool)
    (x : ∀ n : ℕ, Fin n → ℝ) (hx : ∀ n, 2 ≤ n → IsNodes r closed n (x n)) :
    (∀ n p : ℕ, 2 ≤ n → 1 ≤ p → 0 < variance φ (x n) p) ∧
      ∀ γ : ℝ, 0 < γ →
        Tendsto (fun n : ℕ => Real.log (variance φ (x n) ⌊γ * n⌋₊) / n) atTop
          (𝓝 (rate r γ)) := by
  refine ⟨fun n p hn hp => ?_, fun γ hγ => ?_⟩
  · exact variance_pos (isWeight_jacobi hα hβ) hφ ((hx n hn).strictMono hr hn).injective (by omega) hp
  · rcases le_or_gt 1 γ with h | h
    · exact variance_rate_above hr hα hβ hφ hx h
    · exact variance_rate_below hr hα hβ hφ hx hγ h

end ExponentialWindow
