/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.OuterRate
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ExponentialWindowDoubleDescentPolynomialRegression.Examples

/-!
# The rate of the semicircle density and of equispaced nodes

Cases (i) and (ii) of part (3): the two functions `G` and `H`, the integrals of the explicit rate, and
the value at `γ = 1`, which is the limit of the rate as `γ` increases to `1`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-! ## Two integrals -/

theorem hasDerivAt_artanh {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt Real.artanh (1 / (1 - x ^ 2)) x := by
  have h1 : 0 < 1 + x := by linarith [hx.1]
  have h2 : 0 < 1 - x := by linarith [hx.2]
  have h3 : HasDerivAt (fun y => (Real.log (1 + y) - Real.log (1 - y)) / 2)
      ((1 / (1 + x) - -1 / (1 - x)) / 2) x :=
    ((((hasDerivAt_id x).const_add 1).log h1.ne').sub
      (((hasDerivAt_id x).const_sub 1).log h2.ne')).div_const 2
  have h4 : Real.artanh =ᶠ[𝓝 x] fun y => (Real.log (1 + y) - Real.log (1 - y)) / 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hy),
      Real.log_div (by linarith [hy.1]) (by linarith [hy.2])]
    ring
  refine (h3.congr_of_eventuallyEq h4).congr_deriv ?_
  have h5 : 1 - x ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

/-- `√v - (1-v) artanh √v`, the integral of `artanh √u` over `(0, v)`. -/
def sqrtArtanh (v : ℝ) : ℝ := √v - (1 - v) * Real.artanh √v

theorem sqrtArtanh_eq {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    sqrtArtanh v = √v - (1 - v) * Real.log (1 + √v) + (1 - v) * Real.log (1 - v) / 2 := by
  have h2 : √v ≤ 1 := Real.sqrt_le_one.2 h1
  have h3 : 0 ≤ √v := Real.sqrt_nonneg v
  rcases h1.eq_or_lt with rfl | h1
  · simp [sqrtArtanh]
  have h4 : √v < 1 := (Real.sqrt_lt' one_pos).2 (by linarith)
  have h5 : 1 - v = (1 + √v) * (1 - √v) := by nlinarith [Real.sq_sqrt h0]
  have h6 : Real.log (1 - v) = Real.log (1 + √v) + Real.log (1 - √v) := by
    rw [h5, Real.log_mul (by linarith) (by linarith)]
  rw [sqrtArtanh, Real.artanh_eq_half_log ⟨by linarith, h2⟩, Real.log_div (by linarith) (by linarith),
    h6]
  ring

theorem continuousOn_sqrtArtanh : ContinuousOn sqrtArtanh (Set.Icc 0 1) := by
  have h : Continuous fun v : ℝ => √v - (1 - v) * Real.log (1 + √v) + (1 - v) * Real.log (1 - v) / 2 := by
    refine (Real.continuous_sqrt.sub ((continuous_const.sub continuous_id).mul
      (Continuous.log (by fun_prop) fun v => by linarith [Real.sqrt_nonneg v]))).add ?_
    exact (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).div_const 2
  exact h.continuousOn.congr fun v hv => sqrtArtanh_eq hv.1 hv.2

theorem hasDerivAt_sqrtArtanh {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt sqrtArtanh (Real.artanh √v) v := by
  have h1 : √v < 1 := (Real.sqrt_lt' one_pos).2 (by linarith [hv.2])
  have h2 : 0 < √v := Real.sqrt_pos.2 hv.1
  have h3 := Real.hasDerivAt_sqrt hv.1.ne'
  have h4 := (hasDerivAt_artanh (x := √v) ⟨by linarith, h1⟩).comp v h3
  rw [Real.sq_sqrt hv.1.le] at h4
  refine (h3.sub (((hasDerivAt_id v).const_sub 1).mul h4)).congr_deriv ?_
  have h5 : 1 - v ≠ 0 := by linarith [hv.2]
  simp only [id_eq, Function.comp_apply]
  field_simp
  ring

theorem sqrtArtanh_zero : sqrtArtanh 0 = 0 := by simp [sqrtArtanh]

theorem sqrtArtanh_one : sqrtArtanh 1 = 1 := by simp [sqrtArtanh]

theorem integral_artanh_sqrt {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hi : IntervalIntegrable (fun v => Real.artanh √v) volume 0 u) :
    ∫ v in (0 : ℝ)..u, Real.artanh √v = sqrtArtanh u := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1.le
    (continuousOn_sqrtArtanh.mono (Set.Icc_subset_Icc_right hu.2.le))
    (fun v hv => hasDerivAt_sqrtArtanh ⟨hv.1, hv.2.trans hu.2⟩) hi, sqrtArtanh_zero, sub_zero]

/-- `(1+v) log(1+v) + (1-v) log(1-v)`, twice the integral of `artanh` over `(0, v)`. -/
def logEntropy (v : ℝ) : ℝ := (1 + v) * Real.log (1 + v) + (1 - v) * Real.log (1 - v)

theorem continuous_logEntropy : Continuous logEntropy :=
  (Real.continuous_mul_log.comp (continuous_const.add continuous_id)).add
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))

theorem hasDerivAt_logEntropy {v : ℝ} (hv : v ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt logEntropy (2 * Real.artanh v) v := by
  have h1 : 1 + v ≠ 0 := by linarith [hv.1]
  have h2 : 1 - v ≠ 0 := by linarith [hv.2]
  have h3 := (Real.hasDerivAt_mul_log h1).comp v ((hasDerivAt_id v).const_add 1)
  have h4 := (Real.hasDerivAt_mul_log h2).comp v ((hasDerivAt_id v).const_sub 1)
  refine (h3.add h4).congr_deriv ?_
  rw [Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hv), Real.log_div h1 h2]
  ring

/-- The rate at `1` is the limit from the left. -/
theorem rate_one_of_tendsto {r f : ℝ → ℝ} (hr : IsDesign r) (h1 : ratioMin r < 1)
    (h : ∀ γ ∈ Set.Ioo (ratioMin r) 1, rate r γ = f γ) (hf : ContinuousWithinAt f (Set.Iio 1) 1) :
    rate r 1 = f 1 := by
  have h2 := ((rate_shape r hr).1.continuousAt (Ioi_mem_nhds one_pos)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Iio 1))
  refine tendsto_nhds_unique (h2.congr' ?_) hf
  filter_upwards [Ioo_mem_nhdsLT h1] with γ hγ using h γ hγ

/-! ## The semicircle density -/

/-- `r(x) = 2 (1 - x²)`. -/
def semiRatio (x : ℝ) : ℝ := 2 * (1 - x ^ 2)

theorem isDesign_semi : IsDesign semiRatio := by
  refine ⟨by unfold semiRatio; fun_prop, fun x hx => ?_, ?_⟩
  · rw [semiRatio]
    nlinarith [hx.1, hx.2]
  · have h := integral_mul_arcsine semiRatio
    have h1 : ∀ θ : ℝ, semiRatio (Real.cos θ) = 2 * Real.sin θ ^ 2 := fun θ => by
      rw [semiRatio, Real.sin_sq]
    simp only [h1] at h
    rw [intervalIntegral.integral_const_mul, integral_sin_sq] at h
    have hpi := Real.pi_pos
    simp only [rho]
    rw [h]
    simp
    field_simp

theorem isPeaked_semi : IsPeaked semiRatio := by
  refine ⟨fun x _ => by rw [semiRatio, semiRatio, neg_sq], fun x hx y hy h => ?_, 1,
    ⟨by norm_num, le_rfl⟩, by norm_num [semiRatio]⟩
  rw [semiRatio, semiRatio]
  nlinarith [hx.1]

theorem innerMean_semi (a : ℝ) : innerMean semiRatio a = 2 - a ^ 2 := by
  have hpi := Real.pi_pos
  have h1 : ∀ s : ℝ, semiRatio (a * Real.sin s) = 2 - 2 * a ^ 2 * Real.sin s ^ 2 := fun s => by
    rw [semiRatio]
    ring
  simp only [innerMean, h1]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous fun s => 2 * a ^ 2 * Real.sin s ^ 2).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_sin_sq_quarter, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero]
  field_simp
  ring

theorem outerMean_semi {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) : outerMean semiRatio b = 1 - b ^ 2 := by
  have hpi := Real.pi_pos
  have h1 : ∀ s : ℝ, semiRatio √(b ^ 2 + (1 - b ^ 2) * Real.sin s ^ 2) =
      2 * (1 - b ^ 2) - 2 * (1 - b ^ 2) * Real.sin s ^ 2 := fun s => by
    have h2 : 0 ≤ 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
    rw [semiRatio, Real.sq_sqrt (by positivity)]
    ring
  simp only [outerMean, h1]
  generalize 1 - b ^ 2 = y
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous fun s => 2 * y * Real.sin s ^ 2).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul (2 * y) (fun s => Real.sin s ^ 2), integral_sin_sq_quarter, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero]
  field_simp
  ring

theorem integral_congr_of_uIoc {f g : ℝ → ℝ} {c d : ℝ} (h : ∀ s ∈ Set.uIoc c d, f s = g s) :
    ∫ s in c..d, f s = ∫ s in c..d, g s :=
  intervalIntegral.integral_congr_ae (Eventually.of_forall h)

theorem rate_semi_above {γ : ℝ} (hγ : γ ∈ Set.Ioo (1 : ℝ) 2) :
    rate semiRatio γ = 2 * sqrtArtanh (2 - γ) := by
  have h0 : semiRatio 0 = 2 := by norm_num [semiRatio]
  have ha : IsInnerInv semiRatio fun s => √(2 - s) := fun s hs => by
    rw [h0] at hs
    refine ⟨⟨Real.sqrt_pos.2 (by linarith [hs.2]), (Real.sqrt_lt' one_pos).2 (by linarith [hs.1])⟩, ?_⟩
    rw [innerMean_semi, Real.sq_sqrt (by linarith [hs.2])]
    ring
  obtain ⟨h1, h2⟩ := rate_inner isDesign_semi isPeaked_semi ha (γ := γ) (by rwa [h0])
  rw [h0] at h1 h2
  have h3 := (h1.comp_sub_left 2).symm
  simp only [sub_sub_cancel, sub_self] at h3
  have h4 := intervalIntegral.integral_comp_sub_left (a := γ) (b := 2) (fun s => Real.artanh √s) 2
  rw [sub_self] at h4
  rw [h2, h4, integral_artanh_sqrt ⟨by linarith [hγ.2], by linarith [hγ.1]⟩ h3]

theorem rate_semi_below {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    rate semiRatio γ = 2 * sqrtArtanh γ := by
  have h0 : semiRatio 1 = 0 := by norm_num [semiRatio]
  have hb : IsOuterInv semiRatio fun s => √(1 - s) := fun s hs => by
    rw [h0] at hs
    have h1 : √(1 - s) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.sqrt_pos.2 (by linarith [hs.2]), (Real.sqrt_lt' one_pos).2 (by linarith [hs.1])⟩
    refine ⟨h1, ?_⟩
    rw [outerMean_semi (Set.Ioo_subset_Icc_self h1), Real.sq_sqrt (by linarith [hs.2])]
    ring
  obtain ⟨h1, h2⟩ := rate_outer isDesign_semi isPeaked_semi hb (γ := γ) (by rwa [h0])
  rw [h0] at h1 h2
  have h3 : ∀ s ∈ Set.uIoc 0 γ, Real.arcosh (1 / √(1 - s)) = Real.artanh √s := fun s hs => by
    rw [Set.uIoc_of_le hγ.1.le] at hs
    have h4 : s < 1 := hs.2.trans_lt hγ.2
    have h5 := artanh_sqrt (b := √(1 - s)) ⟨Real.sqrt_pos.2 (by linarith),
      (Real.sqrt_lt' one_pos).2 (by linarith [hs.1])⟩
    rw [Real.sq_sqrt (by linarith), sub_sub_cancel] at h5
    exact h5.symm
  rw [h2, integral_congr_of_uIoc h3, integral_artanh_sqrt hγ (h1.congr h3)]

/-- **Part (3), case (i), the semicircle density.** For `ρ(x) = (2/π) √(1-x²)`, that is
`r(x) = 2 (1-x²)`, the ends of the window are `γ₋ = 0` and `γ₊ = 2`. For `0 < γ < 2` with `γ ≠ 1`
the rate is `Λ(γ) = 2 (√u - (1-u) artanh √u)` with `u = min(γ, 2-γ)`, and `Λ(1) = 2`. -/
theorem semicircle_rate :
    IsDesign (fun x => 2 * (1 - x ^ 2)) ∧ IsPeaked (fun x => 2 * (1 - x ^ 2)) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        rho (fun x => 2 * (1 - x ^ 2)) x = 2 / Real.pi * √(1 - x ^ 2)) ∧
      ratioMin (fun x => 2 * (1 - x ^ 2)) = 0 ∧ ratioMax (fun x => 2 * (1 - x ^ 2)) = 2 ∧
      (∀ γ ∈ Set.Ioo (0 : ℝ) 2, γ ≠ 1 →
        rate (fun x => 2 * (1 - x ^ 2)) γ =
          2 * (√(min γ (2 - γ)) - (1 - min γ (2 - γ)) * Real.artanh √(min γ (2 - γ)))) ∧
      rate (fun x => 2 * (1 - x ^ 2)) 1 = 2 := by
  change IsDesign semiRatio ∧ IsPeaked semiRatio ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, rho semiRatio x = 2 / Real.pi * √(1 - x ^ 2)) ∧
      ratioMin semiRatio = 0 ∧ ratioMax semiRatio = 2 ∧
      (∀ γ ∈ Set.Ioo (0 : ℝ) 2, γ ≠ 1 → rate semiRatio γ =
          2 * (√(min γ (2 - γ)) - (1 - min γ (2 - γ)) * Real.artanh √(min γ (2 - γ)))) ∧
      rate semiRatio 1 = 2
  have h0 : ratioMin semiRatio = 0 := by
    rw [isPeaked_semi.ratioMin_eq isDesign_semi]
    norm_num [semiRatio]
  refine ⟨isDesign_semi, isPeaked_semi, fun x hx => ?_, h0, ?_, fun γ hγ h1 => ?_, ?_⟩
  · have h1 := sqrt_pos_of_mem hx
    have h2 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
    rw [rho, semiRatio, arcsine, ← h2]
    field_simp
    rw [Real.sqrt_sq h1.le]
  · rw [isPeaked_semi.ratioMax_eq isDesign_semi]
    norm_num [semiRatio]
  · rcases lt_or_gt_of_ne h1 with h2 | h2
    · rw [min_eq_left (by linarith), rate_semi_below ⟨hγ.1, h2⟩, sqrtArtanh]
    · rw [min_eq_right (by linarith), rate_semi_above ⟨h2, hγ.2⟩, sqrtArtanh]
  · have h1 := rate_one_of_tendsto (f := fun γ => 2 * sqrtArtanh γ) isDesign_semi
      (by rw [h0]; exact one_pos) (fun γ hγ => rate_semi_below (by rwa [h0] at hγ)) ?_
    · rw [h1, sqrtArtanh_one, mul_one]
    · have h2 := (continuousOn_sqrtArtanh 1 ⟨zero_le_one, le_rfl⟩).const_mul 2
      refine (h2.mono_of_mem_nhdsWithin ?_)
      exact mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Set.Ioo_subset_Icc_self

/-! ## Equispaced nodes -/

theorem equiRatio_mul_arcsine {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : rho equiRatio x = 1 / 2 := by
  have h1 := sqrt_pos_of_mem hx
  have hpi := Real.pi_pos
  rw [rho, equiRatio, arcsine]
  field_simp

theorem integral_rho_equi {a b : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1)
    (hab : a ≤ b) : ∫ t in a..b, rho equiRatio t = (b - a) / 2 := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun (g := fun _ => (1 / 2 : ℝ)) measurableSet_Ioo fun t ht =>
      equiRatio_mul_arcsine ⟨ha.1.trans_lt ht.1, ht.2.trans_le hb.2⟩, setIntegral_const,
    Real.volume_real_Ioo_of_le hab, smul_eq_mul]
  ring

theorem isDesign_equi : IsDesign equiRatio := by
  refine ⟨by unfold equiRatio; fun_prop, fun x hx => ?_, ?_⟩
  · have := sqrt_pos_of_mem hx
    have hpi := Real.pi_pos
    rw [equiRatio]
    positivity
  · rw [integral_rho_equi ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)]
    norm_num

theorem equiRatio_zero : equiRatio 0 = Real.pi / 2 := by simp [equiRatio]

theorem equiRatio_one : equiRatio 1 = 0 := by simp [equiRatio]

theorem isPeaked_equi : IsPeaked equiRatio := by
  have hpi := Real.pi_pos
  refine ⟨fun x _ => by rw [equiRatio, equiRatio, neg_sq], fun x hx y hy h => ?_, 1,
    ⟨by norm_num, le_rfl⟩, ?_⟩
  · rw [equiRatio, equiRatio]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    nlinarith [hx.1]
  · rw [equiRatio_zero, equiRatio_one]
    positivity

theorem innerMean_equi (a : ℝ) :
    innerMean equiRatio a = ∫ s in (0 : ℝ)..(Real.pi / 2), √(1 - a ^ 2 * Real.sin s ^ 2) := by
  have hpi := Real.pi_pos
  simp only [innerMean, equiRatio, mul_pow]
  rw [intervalIntegral.integral_const_mul]
  field_simp

theorem outerMean_equi {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) : outerMean equiRatio b = √(1 - b ^ 2) := by
  have hpi := Real.pi_pos
  have h2 : 0 ≤ 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
  have h1 : ∀ s ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      equiRatio √(b ^ 2 + (1 - b ^ 2) * Real.sin s ^ 2) =
      Real.pi / 2 * √(1 - b ^ 2) * Real.cos s := fun s hs => by
    rw [Set.uIcc_of_le (by positivity)] at hs
    rw [equiRatio, Real.sq_sqrt (by positivity), show 1 - (b ^ 2 + (1 - b ^ 2) * Real.sin s ^ 2) =
      (1 - b ^ 2) * Real.cos s ^ 2 by rw [Real.cos_sq']; ring, Real.sqrt_mul h2,
      Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1], hs.2⟩)]
    ring
  rw [outerMean, intervalIntegral.integral_congr h1, intervalIntegral.integral_const_mul, integral_cos,
    Real.sin_pi_div_two, Real.sin_zero]
  field_simp
  ring

theorem rate_equi_below {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) : rate equiRatio γ = logEntropy γ := by
  have hb : IsOuterInv equiRatio fun s => √(1 - s ^ 2) := fun s hs => by
    rw [equiRatio_one] at hs
    have h1 := sqrt_one_sub_mem hs
    exact ⟨h1, by rw [outerMean_equi (Set.Ioo_subset_Icc_self h1),
      sqrt_sqrt_one_sub (Set.Ioo_subset_Icc_self hs)]⟩
  obtain ⟨h1, h2⟩ := rate_outer isDesign_equi isPeaked_equi hb (γ := γ) (by rwa [equiRatio_one])
  rw [equiRatio_one] at h1 h2
  have h3 : ∀ s ∈ Set.uIoc 0 γ, Real.arcosh (1 / √(1 - s ^ 2)) = Real.artanh s := fun s hs => by
    rw [Set.uIoc_of_le hγ.1.le] at hs
    have h4 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_lt hγ.2⟩
    rw [← artanh_sqrt (sqrt_one_sub_mem h4), sqrt_sqrt_one_sub (Set.Ioo_subset_Icc_self h4)]
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hγ.1.le
    continuous_logEntropy.continuousOn
    (fun v hv => hasDerivAt_logEntropy ⟨by linarith [hv.1], hv.2.trans hγ.2⟩)
    ((h1.congr h3).const_mul 2)
  rw [h2, integral_congr_of_uIoc h3, ← intervalIntegral.integral_const_mul, h4]
  simp [logEntropy]

/-- **Part (3), case (ii), equispaced nodes.** The constant density `1/2` is a design density with
the ratio `r(x) = (π/2) √(1-x²)`, which is even, nonincreasing on `[0, 1]` and not constant. Its
nodes under the closed rule are `-1 + 2i/(n-1)`, for `n ≥ 2`. The ends of the window are `γ₋ = 0`
and `γ₊ = π/2`. For `a, b ∈ [0, 1]`, `G(a) = ∫_0^{π/2} (1 - a² sin² s)^{1/2} ds` and
`H(b) = √(1-b²)`. The largest rate is `Λ(1) = 2 log 2`. -/
theorem equispaced_rate :
    IsDesign equiRatio ∧ IsPeaked equiRatio ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, rho equiRatio x = 1 / 2) ∧
      (∀ n : ℕ, 2 ≤ n → IsNodes equiRatio true n (equispaced n)) ∧
      ratioMin equiRatio = 0 ∧ ratioMax equiRatio = Real.pi / 2 ∧
      (∀ a ∈ Set.Icc (0 : ℝ) 1, innerMean equiRatio a =
        ∫ s in (0 : ℝ)..(Real.pi / 2), √(1 - a ^ 2 * Real.sin s ^ 2)) ∧
      (∀ b ∈ Set.Icc (0 : ℝ) 1, outerMean equiRatio b = √(1 - b ^ 2)) ∧
      rate equiRatio 1 = 2 * Real.log 2 := by
  have h0 : ratioMin equiRatio = 0 := by rw [isPeaked_equi.ratioMin_eq isDesign_equi, equiRatio_one]
  refine ⟨isDesign_equi, isPeaked_equi, fun x hx => equiRatio_mul_arcsine hx,
    fun n hn => isNodes_equispaced hn, h0, ?_, fun a _ => innerMean_equi a,
    fun b hb => outerMean_equi hb, ?_⟩
  · rw [isPeaked_equi.ratioMax_eq isDesign_equi, equiRatio_zero]
  · rw [rate_one_of_tendsto isDesign_equi (by rw [h0]; exact one_pos)
      (fun γ hγ => rate_equi_below (by rwa [h0] at hγ)) continuous_logEntropy.continuousWithinAt]
    norm_num [logEntropy]

end ExponentialWindow
