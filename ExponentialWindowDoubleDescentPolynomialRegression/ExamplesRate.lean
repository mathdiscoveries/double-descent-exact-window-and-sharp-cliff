/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Examples
public import ExponentialWindowDoubleDescentPolynomialRegression.Extremal

/-!
# Examples of extremal densities and rates

For every design density `ρ` itself is extremal at `γ = 1`. For the constant density `1/2` the
potential is elementary and `Λ(1) = 2 log 2`. For the arcsine density `γ η` is extremal for every
`γ > 0`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory Filter Topology

/-! ## Any design density at `γ = 1` -/

theorem density_one {r : ℝ → ℝ} (hr : IsDesign r) :
    ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), density r 1 x = rho r x :=
  (Classical.epsilon_spec (⟨_, isExtremal_one hr⟩ : ∃ h, IsExtremal r 1 h)).at_one rfl

/-! ## The constant density `1/2` -/

theorem potential_half (x : ℝ) : potential (fun _ => 1 / 2) x =
    1 / 2 * ((1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)) - 1 := by
  have h := intervalIntegral.integral_comp_sub_left (a := -1) (b := 1) (fun t => Real.log |t|) x
  simp only [Real.log_abs] at h
  simp only [potential, intervalIntegral.integral_mul_const, Real.log_abs]
  rw [h, integral_log, ← Real.log_neg_eq_log (x - 1), show x - -1 = 1 + x by ring,
    show -(x - 1) = 1 - x by ring]
  ring

theorem mul_log_two_sub {t : ℝ} (h0 : 0 < t) (h2 : t < 2) : t * Real.log t < t * Real.log 2 :=
  mul_lt_mul_of_pos_left (Real.log_lt_log h0 h2) h0

theorem potential_half_one : potential (fun _ => 1 / 2) 1 = Real.log 2 - 1 := by
  rw [potential_half]
  norm_num
  ring

theorem potential_half_zero : potential (fun _ => 1 / 2) 0 = -1 := by
  rw [potential_half]
  norm_num

theorem potential_half_lt {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    potential (fun _ => 1 / 2) x < Real.log 2 - 1 := by
  rw [potential_half]
  have h1 := mul_log_two_sub (t := 1 + x) (by linarith [hx.1]) (by linarith [hx.2])
  have h2 := mul_log_two_sub (t := 1 - x) (by linarith [hx.2]) (by linarith [hx.1])
  linarith

theorem potential_half_le {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    potential (fun _ => 1 / 2) x ≤ Real.log 2 - 1 := by
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, potential_half]
    norm_num
    linarith
  · rcases hx.2.eq_or_lt with h' | h'
    · rw [h', potential_half_one]
    · exact (potential_half_lt ⟨h, h'⟩).le

theorem le_potential_half {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    -1 ≤ potential (fun _ => 1 / 2) x := by
  have key : ∀ t : ℝ, 0 ≤ t → t - 1 ≤ t * Real.log t := fun t ht => by
    rcases ht.eq_or_lt with h | h
    · rw [← h]; norm_num
    · have h1 := Real.one_sub_inv_le_log_of_pos h
      have h2 := mul_le_mul_of_nonneg_left h1 ht
      rwa [mul_sub, mul_inv_cancel₀ h.ne', mul_one] at h2
  rw [potential_half]
  linarith [key (1 + x) (by linarith [hx.1]), key (1 - x) (by linarith [hx.2])]

theorem rate_equiRatio_one : rate equiRatio 1 = 2 * Real.log 2 := by
  have h : potential (density equiRatio 1) = potential fun _ => 1 / 2 := by
    refine potential_congr_ae ?_
    filter_upwards [density_one isDesign_equiRatio, ae_rho_equiRatio] with x h1 h2
    rw [h1, h2]
  have h1 : sSup (potential (density equiRatio 1) '' Set.Icc (-1) 1) = Real.log 2 - 1 := by
    rw [h]
    refine IsGreatest.csSup_eq ⟨⟨1, by norm_num, potential_half_one⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact potential_half_le hx
  have h2 : sInf (potential (density equiRatio 1) '' Set.Icc (-1) 1) = -1 := by
    rw [h]
    refine IsLeast.csInf_eq ⟨⟨0, by norm_num, potential_half_zero⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact le_potential_half hx
  rw [rate, h1, h2]
  ring

/-- The constant density `1` has the mass `2` and lies above `ρ = 1/2`, but its potential is not
maximal where it does. -/
theorem not_isExtremal_const : ¬ IsExtremal equiRatio 2 fun _ => 1 := fun h => by
  have hp : ∀ x, potential (fun _ => 1) x = 2 * potential (fun _ => 1 / 2) x := fun x => by
    rw [← potential_const_mul]
    norm_num
  have h1 : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), False := by
    filter_upwards [(h.above (by norm_num)).2, ae_rho_equiRatio,
      ae_restrict_mem measurableSet_Ioo] with x hx hr hm
    have h2 := hx (by rw [hr]; norm_num) 1 (by norm_num)
    rw [hp, hp, potential_half_one] at h2
    linarith [potential_half_lt hm]
  rw [ae_iff] at h1
  simp at h1
  linarith

/-! ## The arcsine density -/

/-- For `ρ = η` the density `γ η` is extremal, on both sides of `1`. -/
theorem isExtremal_arcsine {γ : ℝ} (hγ : 0 < γ) :
    IsExtremal (fun _ => 1) γ fun x => γ * arcsine x where
  integrable := intervalIntegrable_arcsine.const_mul _
  bounded := ⟨γ, by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [abs_of_pos (mul_pos hγ (arcsine_pos hx))]⟩
  mass := by rw [intervalIntegral.integral_const_mul, integral_arcsine, mul_one]
  above := fun h => by
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [rho_one]
      nlinarith [arcsine_pos hx]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx _ y hy
      rw [potential_const_mul, potential_const_mul, potential_arcsine hy,
        potential_arcsine ⟨hx.1.le, hx.2.le⟩]
  below := fun h => by
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [rho_one]
      constructor <;> nlinarith [arcsine_pos hx]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx _ y hy
      rw [potential_const_mul, potential_const_mul, potential_arcsine hy,
        potential_arcsine ⟨hx.1.le, hx.2.le⟩]
  at_one := fun h => Eventually.of_forall fun x => by rw [h, one_mul, rho_one]

theorem rate_arcsine_one : rate (fun _ => 1) 1 = 0 := by
  have h : potential (density (fun _ => 1) 1) = potential arcsine := by
    refine potential_congr_ae ?_
    filter_upwards [density_one isDesign_one] with x h1
    rw [h1, rho_one]
  have h1 : potential arcsine '' Set.Icc (-1) 1 = {-Real.log 2} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact potential_arcsine hx
    · rintro rfl
      exact ⟨0, by norm_num, potential_arcsine (by norm_num)⟩
  rw [rate, h, h1, csSup_singleton, csInf_singleton, sub_self, mul_zero]

/-! ## Hölder continuity -/

theorem isLocallyHolder_equiRatio : IsLocallyHolder equiRatio := by
  intro a b ha hab hb
  refine ⟨Real.pi / 2 * √2, 1 / 2, by norm_num, fun x hx y hy => ?_⟩
  have hx0 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hy0 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have h1 : |√(1 - x ^ 2) - √(1 - y ^ 2)| ≤ √(2 * |x - y|) := by
    refine Real.abs_le_sqrt ?_
    have hu := Real.sqrt_nonneg (1 - x ^ 2)
    have hv := Real.sqrt_nonneg (1 - y ^ 2)
    have hu2 := Real.sq_sqrt hx0
    have hv2 := Real.sq_sqrt hy0
    set u := √(1 - x ^ 2)
    set v := √(1 - y ^ 2)
    have h2 : (u - v) ^ 2 ≤ |u ^ 2 - v ^ 2| := by
      rcases le_total v u with h | h
      · rw [abs_of_nonneg (by nlinarith)]; nlinarith
      · rw [abs_of_nonpos (by nlinarith)]; nlinarith
    refine h2.trans ?_
    rw [hu2, hv2, show 1 - x ^ 2 - (1 - y ^ 2) = -((x - y) * (x + y)) by ring, abs_neg, abs_mul,
      mul_comm]
    refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) <;>
      linarith [hx.1, hx.2, hy.1, hy.2]
  rw [equiRatio, equiRatio, ← mul_sub, abs_mul, abs_of_pos Real.pi_div_two_pos,
    ← Real.sqrt_eq_rpow, mul_assoc, ← Real.sqrt_mul zero_le_two]
  exact mul_le_mul_of_nonneg_left h1 Real.pi_div_two_pos.le

theorem not_isLocallyHolder_step : ¬ IsLocallyHolder fun x => if x < 0 then 0 else 1 := fun h => by
  obtain ⟨C, s, hs, hC⟩ := h (-1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have h1 : Tendsto (fun x : ℝ => C * |x| ^ s) (𝓝[<] 0) (𝓝 0) := by
    have : ContinuousAt (fun x : ℝ => C * |x| ^ s) 0 :=
      continuousAt_const.mul (continuous_abs.continuousAt.rpow_const (Or.inr hs.le))
    have h2 := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))
    simpa [Real.zero_rpow hs.ne'] using h2
  have h2 : ∀ᶠ x : ℝ in 𝓝[<] 0, 1 ≤ C * |x| ^ s := by
    filter_upwards [Ioo_mem_nhdsLT (show (-1 / 2 : ℝ) < 0 by norm_num)] with x hx
    have := hC x ⟨hx.1.le, by linarith [hx.2]⟩ 0 (by norm_num)
    simpa [hx.2] using this
  exact absurd (ge_of_tendsto h1 h2) (by norm_num)

end ExponentialWindow
