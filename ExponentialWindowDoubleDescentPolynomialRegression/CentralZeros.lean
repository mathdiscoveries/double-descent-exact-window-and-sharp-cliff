/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.CentralNorm

/-!
# The zeros of the excess density for a central node

The written proof's Lemma 14 for the density `ν = h_γ - ρ`, in the setting of `sharp_cliff`, for `γ = P/n` with `n ≤ P < γ₊ n`: near
the centre `ν ≤ C |t|^q`, because `h_γ ≤ γ₊ η`. So few zeros are near a central node. If `0 < δ < T ≤ 1/8` and `n δ T^q` is
small enough, no zero is nearer than `δ` to the node `x₀`, and the quotient of the products at `z` and at `x₀` is at most
`e^{n (U^ν(z) - U^ν(x₀))}` times a constant times a power of `T/δ`, for `|z|, |x₀| ≤ T`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

variable {r : ℝ → ℝ} {q κ : ℝ} (hr : IsDesign r) (hp : IsPeaked r) (hq : 0 < q) (hk : HasPowerPeak r q κ)
include hr hp hq hk

theorem exists_peak_bound : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 1, r 0 - r t ≤ C * |t| ^ q := by
  obtain ⟨δ, hδ, h⟩ := hk.bounds one_pos
  have hr1 : 0 < r 0 := by linarith [(hp.lt_one_lt hr).2]
  refine ⟨max (|κ| + 1) (r 0 / δ ^ q), lt_max_of_lt_left (by positivity), fun t ht => ?_⟩
  have hat : |t| ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [abs_nonneg t], abs_le.2 ht⟩
  rw [← hp.abs ht]
  rcases eq_or_lt_of_le (abs_nonneg t) with h0 | h0
  · rw [← h0, sub_self]; positivity
  have h1 : 0 < |t| ^ q := Real.rpow_pos_of_pos h0 q
  by_cases hd : |t| < δ
  · refine (h |t| h0 hd).2.trans (mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_left _ _)) h1.le)
    linarith [le_abs_self κ]
  · have h2 : 0 ≤ r |t| := by
      rcases eq_or_lt_of_le hat.2 with h3 | h3
      · rw [h3, ← hp.ratioMin_eq hr]; exact (ratio_bounds r hr).2.2.1
      · exact (hr.pos _ ⟨by linarith, h3⟩).le
    have h3 : r 0 ≤ r 0 / δ ^ q * |t| ^ q := by
      have h4 := Real.rpow_le_rpow hδ.le (not_lt.1 hd) hq.le
      have h5 : 0 < δ ^ q := Real.rpow_pos_of_pos hδ q
      rw [div_mul_eq_mul_div, le_div_iff₀ h5]; gcongr
    calc _ ≤ r 0 := by linarith
      _ ≤ _ := h3
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) h1.le

theorem exists_excess_bound : ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ Set.Ioo 0 (r 0), ∀ᵐ t ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), |t| ≤ 1 / 4 → excess r γ t ≤ C * |t| ^ q := by
  obtain ⟨C, hC, h⟩ := exists_peak_bound hr hp hq hk
  refine ⟨C, hC, fun γ hγ => ?_⟩
  obtain ⟨-, h1, h2⟩ := extremal_densities r hr
  have hmax := hp.ratioMax_eq hr
  filter_upwards [h1 γ (r 0) hγ.1 hγ.2, h2 (r 0) (hγ.1.trans hγ.2) (Or.inr hmax.le), ae_restrict_mem measurableSet_Ioo] with t a1 a2 a3 a4
  have h3 := h t (Set.Ioo_subset_Icc_self a3)
  have h4 : 0 ≤ r 0 - r t := by linarith [hp.le_zero (Set.Ioo_subset_Icc_self a3)]
  have h5 : 0 ≤ arcsine t := (arcsine_pos a3).le
  have h6 : arcsine t ≤ 1 := by
    have h7 : (1 / 2 : ℝ) ≤ √(1 - t ^ 2) := Real.le_sqrt_of_sq_le (by
      obtain ⟨b1, b2⟩ := abs_le.1 a4; nlinarith)
    rw [arcsine, div_le_one (by have := Real.pi_pos; positivity)]
    nlinarith [Real.pi_gt_three]
  rw [excess, rho]
  calc _ ≤ (r 0 - r t) * arcsine t := by rw [a2] at a1; linarith
    _ ≤ (r 0 - r t) * 1 := mul_le_mul_of_nonneg_left h6 h4
    _ ≤ _ := by linarith

/-- The zeros for one node. -/
theorem exists_central_zeros : ∃ S₀ : ℝ, 0 < S₀ ∧ ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ n : ℕ, 2 ≤ n → ∀ P : ℕ, n ≤ P → (P : ℝ) < r 0 * n → ∀ T δ x₀ : ℝ, 0 < δ → δ < T → T ≤ 1 / 8 →
    |x₀| ≤ T → 4 * n * δ * (S₀ * (2 * T) ^ q) ≤ 1 → ∃ y : Fin (P - n) → ℝ, (∀ j, δ ≤ |x₀ - y j|) ∧
      (∀ z ∈ Set.Icc (-1 : ℝ) 1, ∏ j, |z - y j| ≤ Real.exp (n * potential (excess r ((P : ℝ) / n)) z + C₃ * Real.log n)) ∧
      Real.exp (n * potential (excess r ((P : ℝ) / n)) x₀ - C₃ * Real.log n) ≤ ∏ j, |x₀ - y j| ∧
      ∀ z, |z| ≤ T → ∏ j, |z - y j| ≤ (∏ j, |x₀ - y j|) *
        Real.exp (n * (potential (excess r ((P : ℝ) / n)) z - potential (excess r ((P : ℝ) / n)) x₀) + (2 + 4 * Real.log (3 * T / δ) + 10 * Real.pi)) := by
  obtain ⟨S₀, hS₀, hexc⟩ := exists_excess_bound hr hp hq hk
  obtain ⟨C₃, hC₃, hz⟩ := exists_excess_zeros_disc hr (r 0)
  refine ⟨S₀, hS₀, C₃, hC₃, fun n hn P hnP hP T δ x₀ hδ hδT hT hx₀ hsmall => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hT0 : 0 < T := hδ.trans hδT
  obtain ⟨x1, x2⟩ := abs_le.1 hx₀
  have hx₀I : x₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨y, h1, h2, h3, h4, h5⟩ := hz n hn P hnP hP.le x₀ hx₀I
  set γ := (P : ℝ) / n with hγ
  have hγ1 : 1 ≤ γ := (one_le_div hn0).2 (by exact_mod_cast hnP)
  have hγ0 : γ ∈ Set.Ioo 0 (r 0) := ⟨by linarith, (div_lt_iff₀ hn0).2 hP⟩
  have hae := hexc γ hγ0
  set S := S₀ * (2 * T) ^ q with hS
  have hS0 : 0 < S := by positivity
  have hloc : ∀ z, |z| ≤ T → ∀ᵐ t ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), |z - t| ≤ δ → excess r γ t ≤ S := fun z hz => by
    filter_upwards [hae] with t a1 a2
    have h6 : |t| ≤ 2 * T := by have := abs_sub_abs_le_abs_sub t z; rw [abs_sub_comm] at this; linarith
    refine (a1 (by linarith)).trans ?_
    rw [hS]
    have := Real.rpow_le_rpow (abs_nonneg t) h6 hq.le
    gcongr
  have hsep := h5 δ fun u hu v hv huv h6 h7 => by
    have h8 : ∫ t in u..v, excess r γ t ≤ ∫ _ in u..v, S := by
      have hi := (excess_integrable hr hγ0.1).mono_set (show Set.uIcc u v ⊆ Set.uIcc (-1) 1 by
        rw [Set.uIcc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]; exact Set.uIcc_subset_Icc hu hv)
      refine intervalIntegral.integral_mono_ae_restrict huv hi intervalIntegrable_const ?_
      rw [← restrict_Ioo_eq_restrict_Icc]
      have h9 := ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo hu.1 hv.2) le_rfl) (hloc x₀ hx₀)
      filter_upwards [h9, ae_restrict_mem measurableSet_Ioo] with t a1 a2
      refine a1 (abs_le.2 ⟨?_, ?_⟩)
      · linarith [(abs_lt.1 h7).1, a2.2]
      · linarith [(abs_lt.1 h6).2, a2.1]
    rw [intervalIntegral.integral_const, smul_eq_mul] at h8
    have h9 : v - u ≤ 2 * δ := by linarith [(abs_lt.1 h7).1, (abs_lt.1 h6).2]
    calc _ ≤ (n : ℝ) * (2 * δ * S) := by
          refine mul_le_mul_of_nonneg_left (h8.trans ?_) hn0.le
          gcongr
      _ < 1 := by linarith
  refine ⟨y, hsep, h1, h2, fun z hz => ?_⟩
  have hps := potential_spec (excess r γ) (excess_integrable hr hγ0.1) _ (ang_bound (isCirc_excess hr hγ0.1))
  refine (prod_ratio_le h4 hn0.le (fun j _ => h3 j) (excess_integrable hr hγ0.1) hps.1 (excess_nonneg hr hγ1) hδ hδT (by linarith) hz hx₀ hS0.le
    (hloc z hz) fun j _ => hsep j).trans ?_
  have h10 : 0 ≤ ∏ j, |x₀ - y j| := Finset.prod_nonneg fun _ _ => abs_nonneg _
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h10
  linarith

end

end ExponentialWindow
