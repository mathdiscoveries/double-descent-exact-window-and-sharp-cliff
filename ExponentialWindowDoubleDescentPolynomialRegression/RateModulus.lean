/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.UpperEnd
public import ExponentialWindowDoubleDescentPolynomialRegression.CenterMinimum
public import ExponentialWindowDoubleDescentPolynomialRegression.Lebesgue

/-!
# The extremal potential and the rate near the upper end

The two estimates of the written section 6.4 that make the interpolant precise: the extremal potential changes little over
short distances near the centre, and the rate changes little when a few degrees are given to the cut-off (6.9).
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

theorem arcosh_sub_le {u v : ℝ} (hv : 1 ≤ v) (huv : v ≤ u) : Real.arcosh u - Real.arcosh v ≤ √(2 * (u - v)) := by
  have h0 : 0 ≤ u - v := by linarith
  have hu : 1 ≤ u := hv.trans huv
  set B := √(2 * (u - v)) with hB
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hA0 := Real.arcosh_nonneg hv
  have h1 : 1 + (u - v) ≤ Real.cosh B := by
    have h2 : B ^ 2 = 2 * (u - v) := Real.sq_sqrt (by linarith)
    have := one_add_sq_half_le_cosh B
    rw [h2] at this
    linarith
  have h2 : u ≤ Real.cosh (Real.arcosh v + B) := by
    rw [Real.cosh_add, Real.cosh_arcosh hv]
    have h3 : 0 ≤ Real.sinh (Real.arcosh v) * Real.sinh B := mul_nonneg (Real.sinh_nonneg_iff.2 hA0) (Real.sinh_nonneg_iff.2 hB0)
    nlinarith [mul_nonneg (sub_nonneg.2 hv) (sub_nonneg.2 (Real.one_le_cosh B))]
  rw [← Real.cosh_arcosh hu, Real.cosh_le_cosh, abs_of_nonneg (Real.arcosh_nonneg hu), abs_of_nonneg (by linarith)] at h2
  linarith

theorem gapGreen_sub_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2) (x y : ℝ) : gapGreen a x - gapGreen a y ≤ 2 * √|x ^ 2 - y ^ 2| := by
  have ha : 0 < 1 - a ^ 2 := by nlinarith
  set u := max 1 ((1 + a ^ 2 - 2 * x ^ 2) / (1 - a ^ 2)) with hu
  set v := max 1 ((1 + a ^ 2 - 2 * y ^ 2) / (1 - a ^ 2)) with hv
  have hu1 : 1 ≤ u := le_max_left _ _
  have hv1 : 1 ≤ v := le_max_left _ _
  rw [gapGreen, gapGreen, ← hu, ← hv]
  rcases le_total u v with h | h
  · have h3 : Real.arcosh u ≤ Real.arcosh v := (Real.arcosh_le_arcosh (by linarith) (by linarith)).2 h
    have := Real.sqrt_nonneg |x ^ 2 - y ^ 2|
    linarith
  · have h2 : u - v ≤ 8 / 3 * |x ^ 2 - y ^ 2| := by
      have h3 : u ≤ v + 8 / 3 * |x ^ 2 - y ^ 2| := by
        refine max_le (by linarith [abs_nonneg (x ^ 2 - y ^ 2)]) ?_
        have h4 : (1 + a ^ 2 - 2 * x ^ 2) / (1 - a ^ 2) = (1 + a ^ 2 - 2 * y ^ 2) / (1 - a ^ 2) + 2 * (y ^ 2 - x ^ 2) / (1 - a ^ 2) := by
          field_simp; ring
        have h5 : 2 * (y ^ 2 - x ^ 2) / (1 - a ^ 2) ≤ 8 / 3 * |x ^ 2 - y ^ 2| := by
          rw [div_le_iff₀ ha]
          have h6 : y ^ 2 - x ^ 2 ≤ |x ^ 2 - y ^ 2| := by rw [abs_sub_comm]; exact le_abs_self _
          nlinarith [abs_nonneg (x ^ 2 - y ^ 2), mul_nonneg (abs_nonneg (x ^ 2 - y ^ 2)) (by nlinarith : 0 ≤ 1 / 4 - a ^ 2)]
        rw [h4]
        linarith [le_max_right 1 ((1 + a ^ 2 - 2 * y ^ 2) / (1 - a ^ 2))]
      linarith
    have h3 := arcosh_sub_le hv1 h
    have h4 : √(2 * (u - v)) ≤ 4 * √|x ^ 2 - y ^ 2| := by
      rw [show (4 : ℝ) = √(4 ^ 2) by rw [Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      linarith [abs_nonneg (x ^ 2 - y ^ 2)]
    linarith

variable {r : ℝ → ℝ} {q κ : ℝ} (hr : IsDesign r) (hp : IsPeaked r) (hq : 0 < q) (hκ : 0 < κ) (hk : HasPowerPeak r q κ)
include hr hp hq hκ hk

/-- The modulus of continuity of the potential for `γ` near `γ₊`. For `y = 0` it is the upper bound in
(6.1) of the written proof, which does not assume the power law of `r` at `0`. -/
theorem exists_potential_modulus : ∃ s₀ ∈ Set.Ioo 1 (r 0), ∀ γ ∈ Set.Ioo s₀ (r 0), ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
    potential (density r γ) x - potential (density r γ) y ≤ 2 * (r 0 - γ) * √|x ^ 2 - y ^ 2| := by
  obtain ⟨a, ha⟩ := exists_innerInv hr hp
  obtain ⟨s₀, hs₀, h⟩ := ha.small hr hp hq hκ hk (δ := 1 / 2) (by norm_num)
  refine ⟨s₀, hs₀, fun γ hγ x hx y hy => ?_⟩
  have hγ1 : γ ∈ Set.Ioo 1 (r 0) := ⟨hs₀.1.trans hγ.1, hγ.2⟩
  obtain ⟨K, hK⟩ := exists_potential_innerDensity hr hp ha hγ1
  have h1 := potential_congr_ae ((density_isExtremal hr (by linarith [hγ1.1])).ae_eq hr (isExtremal_innerDensity hr hp ha hγ1))
  rw [h1, hK x hx, hK y hy]
  have i1 := integrableOn_gapGreen hr hp ha hγ1 x
  have i2 := integrableOn_gapGreen hr hp ha hγ1 y
  have e : (K - ∫ s in Set.Ioo γ (r 0), gapGreen (a s) x) - (K - ∫ s in Set.Ioo γ (r 0), gapGreen (a s) y) =
      ∫ s in Set.Ioo γ (r 0), (gapGreen (a s) y - gapGreen (a s) x) := by rw [integral_sub i2 i1]; ring
  rw [e]
  calc _ ≤ ∫ _ in Set.Ioo γ (r 0), 2 * √|x ^ 2 - y ^ 2| := by
        refine setIntegral_mono_on (i2.sub i1) (integrableOn_const (by simp)) measurableSet_Ioo fun s hs => ?_
        have h2 := (ha s ⟨hγ1.1.trans hs.1, hs.2⟩).1
        rw [abs_sub_comm]
        exact gapGreen_sub_le h2.1.le (h s ⟨hγ.1.trans hs.1, hs.2⟩).le y x
    _ = _ := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le hγ.2.le, smul_eq_mul]; ring

/-- (6.9) of the written proof: the change of the rate between two ratios near `γ₊`. -/
theorem exists_rate_sub_le : ∃ s₀ ∈ Set.Ioo 1 (r 0), ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ Set.Ioo s₀ (r 0), ∀ γ' ∈ Set.Ioo s₀ (r 0), γ' ≤ γ →
    rate r γ' - rate r γ ≤ C * (γ - γ') * (r 0 - γ') ^ (1 / q) := by
  obtain ⟨a, ha⟩ := exists_innerInv hr hp
  obtain ⟨s₀, hs₀, h⟩ := artanh_bounds hr hp hq hκ hk ha one_pos
  have hS : 0 < κ * sinMoment q := mul_pos hκ (sinMoment_pos hq)
  refine ⟨s₀, hs₀, 4 / (κ * sinMoment q) ^ (1 / q), by positivity, fun γ hγ γ' hγ' hle => ?_⟩
  have hγ1 : γ ∈ Set.Ioo 1 (r 0) := ⟨hs₀.1.trans hγ.1, hγ.2⟩
  have hγ1' : γ' ∈ Set.Ioo 1 (r 0) := ⟨hs₀.1.trans hγ'.1, hγ'.2⟩
  obtain ⟨i1, e1⟩ := rate_inner hr hp ha hγ1
  obtain ⟨i2, e2⟩ := rate_inner hr hp ha hγ1'
  have i3 : IntervalIntegrable (fun s => Real.artanh (a s)) volume γ' γ := i2.mono_set (by
    rw [Set.uIcc_of_le hle, Set.uIcc_of_le hγ'.2.le]; exact Set.Icc_subset_Icc_right hγ.2.le)
  rw [e1, e2, ← intervalIntegral.integral_add_adjacent_intervals i3 i1]
  have h1 : ∫ s in γ'..γ, Real.artanh (a s) ≤ ∫ _ in γ'..γ, 2 * ((r 0 - γ') / (κ * sinMoment q)) ^ (1 / q) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hle i3 intervalIntegrable_const fun s hs => ?_
    refine (h s ⟨hγ'.1.trans hs.1, hs.2.trans hγ.2⟩).2.trans ?_
    have h2 : 0 ≤ r 0 - s := by linarith [hs.2, hγ.2]
    have h3 : (r 0 - s) / (κ * sinMoment q) ≤ (r 0 - γ') / (κ * sinMoment q) := by
      have := hs.1; gcongr
    have := Real.rpow_le_rpow (by positivity) h3 (by positivity : 0 ≤ 1 / q)
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul, Real.div_rpow (by linarith [hγ'.2]) hS.le] at h1
  have e3 : 4 / (κ * sinMoment q) ^ (1 / q) * (γ - γ') * (r 0 - γ') ^ (1 / q) =
      2 * ((γ - γ') * (2 * ((r 0 - γ') ^ (1 / q) / (κ * sinMoment q) ^ (1 / q)))) := by ring
  rw [e3]
  linarith

end

end ExponentialWindow
