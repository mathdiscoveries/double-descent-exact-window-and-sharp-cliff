/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.VarianceBelow
public import ExponentialWindowDoubleDescentPolynomialRegression.PeakGrowth

/-!
# The gap of the support of the excess density

For a design density with one peak at `0` and `1 < γ < γ₊` the density `ν = h_γ - ρ` vanishes on an interval `(-b, b)` and is even, and the extremal potential takes its
maximum at all points `y` with `b ≤ |y| ≤ 1`. The zeros in the lower bound for the variance have to stay off the gap.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

variable {r : ℝ → ℝ} (hr : IsDesign r) (hp : IsPeaked r)
include hr hp

/-- For `1 < γ < γ₊` the potential of `h_γ` is constant on `b ≤ |y| ≤ 1`, and `h_γ - ρ` has no mass
on `|y| < b`. Section 6.5 of the written proof needs this gap for the points `y_k`. -/
theorem exists_excess_gap {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 (r 0)) : ∃ b ∈ Set.Ioo (0 : ℝ) 1,
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, b ≤ |y| → potential (density r γ) y = potential (density r γ) 0 + rate r γ / 2) ∧
      ∀ y, |y| < b → ∫ t in (-1 : ℝ)..y, excess r γ t = (γ - 1) / 2 := by
  obtain ⟨a, ha⟩ := exists_innerInv hr hp
  have h0 : 0 < γ := by linarith [hγ.1]
  have hb := (ha γ hγ).1
  have hae := (density_isExtremal hr h0).ae_eq hr (isExtremal_innerDensity hr hp ha hγ)
  refine ⟨a γ, hb, fun y hy hby => ?_, fun y hy => ?_⟩
  · obtain ⟨K, hK⟩ := exists_potential_innerDensity hr hp ha hγ
    rw [potential_congr_ae hae, hK y hy, hK 0 ⟨by norm_num, by norm_num⟩, (rate_inner hr hp ha hγ).2,
      intervalIntegral.integral_of_le hγ.2.le, integral_Ioc_eq_integral_Ioo]
    have h1 : ∫ s in Set.Ioo γ (r 0), gapGreen (a s) y = 0 := by
      rw [setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioo fun s hs => ?_, integral_zero]
      obtain ⟨h7, h8⟩ := mem_of_Ioo hr hp ha hγ hs
      exact gapGreen_eq_zero h7.1.le h7.2 (h8.le.trans hby)
    have h2 : ∫ s in Set.Ioo γ (r 0), gapGreen (a s) 0 = ∫ s in Set.Ioo γ (r 0), Real.artanh (a s) :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs => by
        obtain ⟨h7, -⟩ := mem_of_Ioo hr hp ha hγ hs
        exact gapGreen_zero h7.1.le h7.2
    rw [h1, h2]; ring
  · set E : ℝ → ℝ := fun t => innerDensity r a γ t - rho r t with hE
    have hEe : ∀ t ∈ Set.Icc (-1 : ℝ) 1, E (-t) = E t := fun t ht => by
      simp only [hE, innerDensity_neg, rho, arcsine_neg, hp.even t ht]
    have hEi : IntervalIntegrable E volume (-1) 1 := (innerDensity_integrable hr hp ha hγ).sub hr.intervalIntegrable_rho
    have hsub : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ v ∈ Set.Icc (-1 : ℝ) 1, IntervalIntegrable E volume u v := fun u hu v hv => hEi.mono_set (by
      rw [Set.uIcc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]; exact Set.uIcc_subset_Icc hu hv)
    have hae2 : ∀ᵐ t ∂volume, t ∈ Set.Ioc (-1 : ℝ) 1 → excess r γ t = E t := by
      rw [← ae_restrict_iff' measurableSet_Ioc, ← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [hae] with t h
      rw [excess, h]
    have hy1 : y ∈ Set.Icc (-1 : ℝ) 1 := by obtain ⟨h1, h2⟩ := abs_lt.1 hy; exact ⟨by linarith [hb.2], by linarith [hb.2]⟩
    have hcon : ∀ v ∈ Set.Icc (-1 : ℝ) 1, ∫ t in (-1 : ℝ)..v, excess r γ t = ∫ t in (-1 : ℝ)..v, E t := fun v hv => by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae2] with t h ht
      rw [Set.uIoc_of_le hv.1] at ht
      exact h ⟨ht.1, ht.2.trans hv.2⟩
    have m0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have m1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have m2 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hfull : ∫ t in (-1 : ℝ)..1, E t = γ - 1 := by rw [← hcon 1 m1, integral_excess hr h0]
    have hhalf : ∫ t in (0 : ℝ)..1, E t = ∫ t in (-1 : ℝ)..0, E t := by
      have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := 1) (fun t => E t)
      rw [neg_zero] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact (hEe t ⟨by linarith [ht.1], ht.2⟩).symm
    have hzero : ∫ t in (0 : ℝ)..y, E t = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => 0), intervalIntegral.integral_zero]
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht0 ht
      have h1 : |t| ≤ |y| := by
        have := Set.abs_sub_left_of_mem_uIcc (Set.uIoc_subset_uIcc ht)
        simpa using this
      have h2 := abs_lt.1 (h1.trans_lt (hy.trans hb.2))
      have h3 := (innerSum_facts hr hp ha hγ ⟨h2.1, h2.2⟩ ht0).2.2.2 (h1.trans hy.le)
      simp only [hE, innerDensity, h3, rho]; ring
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hsub _ m2 _ m0) (hsub _ m0 _ m1)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hsub _ m2 _ m0) (hsub _ m0 _ hy1)
    rw [hcon y hy1, ← h2, hzero]
    linarith

end

end ExponentialWindow
