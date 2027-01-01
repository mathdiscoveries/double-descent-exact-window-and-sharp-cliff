/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.ArcsinePotential
public import ExponentialWindowDoubleDescentPolynomialRegression.Orthonormal
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLawExists

/-!
# Examples of designs, weights and noise

The arcsine density, the constant density `1/2` and the semicircle density are design densities, the
Legendre weight has orthonormal polynomials, and every `n` and `σ` admit noise on some probability
space. `Sanity.lean` uses them as witnesses.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-- The exponent `0` of the Legendre weight is at least `-1/2`. -/
theorem neg_half_le_zero : (-1 / 2 : ℝ) ≤ 0 := by norm_num

/-! ## The arcsine density -/

theorem rho_one : rho (fun _ => 1) = arcsine := by
  ext x
  rw [rho, one_mul]

theorem isDesign_one : IsDesign fun _ => 1 where
  continuousOn := continuousOn_const
  pos := fun _ _ => one_pos
  mass := by rw [rho_one]; exact integral_arcsine

theorem integral_arcsine_to {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ t in (-1 : ℝ)..x, arcsine t = Real.arcsin x / Real.pi + 1 / 2 := by
  have h : ∀ t ∈ Set.Ioo (-1 : ℝ) x,
      HasDerivAt (fun t => 1 / Real.pi * Real.arcsin t) (arcsine t) t := fun t ht => by
    rw [arcsine_eq]
    exact (Real.hasDerivAt_arcsin ht.1.ne' (ht.2.trans_le hx.2).ne).const_mul _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (Real.continuous_arcsin.const_mul _).continuousOn h (intervalIntegrable_arcsine.mono_set (by
      rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc_right hx.2))]
  simp only [Real.arcsin_one, Real.arcsin_neg]
  field_simp
  ring

theorem level_mem {closed : Bool} {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    level closed n i ∈ Set.Icc (0 : ℝ) 1 := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (show (i : ℕ) + 1 ≤ n from i.2)
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  unfold level
  split_ifs
  · exact ⟨div_nonneg hi0 (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  · exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

/-- The nodes of the arcsine density are `sin(π (u - 1/2))` at the levels `u`. -/
theorem isNodes_arcsine (closed : Bool) {n : ℕ} (hn : 2 ≤ n) :
    IsNodes (fun _ => 1) closed n fun i => Real.sin (Real.pi * (level closed n i - 1 / 2)) := by
  intro i
  have h := level_mem (closed := closed) hn i
  have hpi := Real.pi_pos
  refine ⟨⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩, ?_⟩
  rw [rho_one, integral_arcsine_to ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩,
    Real.arcsin_sin (by nlinarith [h.1]) (by nlinarith [h.2])]
  field_simp
  ring

/-! ## The constant density `1/2` -/

theorem rho_equiRatio {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : rho equiRatio x = 1 / 2 := by
  have := sqrt_pos_of_mem hx
  rw [rho, equiRatio, arcsine]
  field_simp

theorem ae_rho_equiRatio :
    ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), rho equiRatio x = 1 / 2 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using rho_equiRatio hx

/-- The distribution function of the constant density. -/
theorem integral_rho_equiRatio {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ t in (-1 : ℝ)..x, rho equiRatio t = (x + 1) / 2 := by
  have h : ∫ t in (-1 : ℝ)..x, rho equiRatio t = ∫ _t in (-1 : ℝ)..x, (1 / 2 : ℝ) := by
    rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht =>
      rho_equiRatio ⟨ht.1, ht.2.trans_le hx.2⟩
  rw [h, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem continuous_equiRatio : Continuous equiRatio := by
  unfold equiRatio
  fun_prop

theorem isDesign_equiRatio : IsDesign equiRatio where
  continuousOn := continuous_equiRatio.continuousOn
  pos := fun x hx => mul_pos (by positivity) (sqrt_pos_of_mem hx)
  mass := by rw [integral_rho_equiRatio ⟨by norm_num, le_rfl⟩]; norm_num

theorem isNodes_equispaced {n : ℕ} (hn : 2 ≤ n) : IsNodes equiRatio true n (equispaced n) := by
  intro i
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hi : ((i : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
    have : (i : ℕ) + 1 ≤ n := i.2
    have : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast this
    linarith
  have hq0 : 0 ≤ ((i : ℕ) : ℝ) / ((n : ℝ) - 1) := by positivity
  have hq1 : ((i : ℕ) : ℝ) / ((n : ℝ) - 1) ≤ 1 := (div_le_one h0).2 hi
  have hm : equispaced n i ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [equispaced, mul_div_assoc]
    constructor <;> linarith
  refine ⟨hm, ?_⟩
  rw [integral_rho_equiRatio hm, equispaced, level]
  simp only [ite_true]
  ring

theorem equispaced_injective {n : ℕ} (hn : 2 ≤ n) : Function.Injective (equispaced n) := by
  intro i j h
  have hn' : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simp only [equispaced, add_right_inj] at h
  rw [div_left_inj' hn'.ne'] at h
  have : (i : ℝ) = j := by linarith
  exact Fin.ext (by exact_mod_cast this)

theorem isPeaked_equiRatio : IsPeaked equiRatio where
  even := fun x _ => by simp [equiRatio]
  antitoneOn := fun x hx y hy hxy => by
    unfold equiRatio
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    nlinarith [hx.1]
  not_constant := ⟨1, by norm_num, by simpa [equiRatio] using Real.pi_div_two_pos.ne⟩

theorem image_equiRatio_le {y : ℝ} (hy : y ∈ equiRatio '' Set.Icc (-1) 1) :
    0 ≤ y ∧ y ≤ Real.pi / 2 := by
  obtain ⟨x, -, rfl⟩ := hy
  have h1 : √(1 - x ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg x])
  have hp : 0 < Real.pi / 2 := by positivity
  exact ⟨mul_nonneg hp.le (Real.sqrt_nonneg _), by unfold equiRatio; nlinarith⟩

theorem ratioMin_equiRatio : ratioMin equiRatio = 0 :=
  IsLeast.csInf_eq ⟨⟨1, by norm_num, by simp [equiRatio]⟩, fun _ hy => (image_equiRatio_le hy).1⟩

theorem ratioMax_equiRatio : ratioMax equiRatio = Real.pi / 2 :=
  IsGreatest.csSup_eq ⟨⟨0, by norm_num, by simp [equiRatio]⟩, fun _ hy => (image_equiRatio_le hy).2⟩

/-- `(π/2)(1 - √(1-x²))/x² = (π/2)/(1 + √(1-x²))`, which tends to `π/4`. -/
theorem hasPowerPeak_equiRatio : HasPowerPeak equiRatio 2 (Real.pi / 4) := by
  have hc : Tendsto (fun x : ℝ => Real.pi / 2 / (1 + √(1 - x ^ 2))) (𝓝[>] 0) (𝓝 (Real.pi / 4)) := by
    have : ContinuousAt (fun x : ℝ => Real.pi / 2 / (1 + √(1 - x ^ 2))) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      norm_num
    have h := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    convert h using 2
    norm_num
    ring
  refine hc.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
  have h0 : 0 ≤ √(1 - x ^ 2) := Real.sqrt_nonneg _
  have hs : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
  have hx0 : x ≠ 0 := hx.1.ne'
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp only [equiRatio]
  norm_num
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (Real.pi / 2) * hs

/-! ## The semicircle density -/

theorem isDesign_semicircle : IsDesign fun x => 2 * (1 - x ^ 2) where
  continuousOn := by fun_prop
  pos := fun x hx => by nlinarith [hx.1, hx.2]
  mass := by
    have h : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        rho (fun x => 2 * (1 - x ^ 2)) x = 2 / Real.pi * √(1 - x ^ 2) := fun x hx => by
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have h1 : √(1 - x ^ 2) * √(1 - x ^ 2) = 1 - x ^ 2 :=
        Real.mul_self_sqrt (by nlinarith [hx.1, hx.2])
      rcases (Real.sqrt_nonneg (1 - x ^ 2)).eq_or_lt with h0 | h0
      · rw [rho, arcsine, ← h0]; simp
      · rw [rho, arcsine]
        field_simp
        linear_combination -h1
    rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const_mul,
      integral_sqrt_one_sub_sq]
    field_simp

theorem isPeaked_semicircle : IsPeaked fun x => 2 * (1 - x ^ 2) where
  even := fun x _ => by ring
  antitoneOn := fun x hx y hy hxy => by
    change 2 * (1 - y ^ 2) ≤ 2 * (1 - x ^ 2)
    nlinarith [hx.1]
  not_constant := ⟨1, by norm_num, by norm_num⟩

theorem ratioMin_semicircle : ratioMin (fun x => 2 * (1 - x ^ 2)) = 0 :=
  IsLeast.csInf_eq ⟨⟨1, by norm_num, by norm_num⟩, by
    rintro _ ⟨x, hx, rfl⟩
    change 0 ≤ 2 * (1 - x ^ 2)
    nlinarith [hx.1, hx.2]⟩

theorem ratioMax_semicircle : ratioMax (fun x => 2 * (1 - x ^ 2)) = 2 :=
  IsGreatest.csSup_eq ⟨⟨0, by norm_num, by norm_num⟩, by
    rintro _ ⟨x, hx, rfl⟩
    change 2 * (1 - x ^ 2) ≤ 2
    nlinarith [sq_nonneg x]⟩

theorem integral_sin_sq_quarter :
    ∫ s in (0 : ℝ)..(Real.pi / 2), Real.sin s ^ 2 = Real.pi / 4 := by
  rw [integral_sin_sq]
  simp
  ring

theorem innerMean_semicircle (a : ℝ) : innerMean (fun x => 2 * (1 - x ^ 2)) a = 2 - a ^ 2 := by
  have h : ∀ s : ℝ, 2 * (1 - (a * Real.sin s) ^ 2) = 2 - 2 * a ^ 2 * Real.sin s ^ 2 := fun s => by
    ring
  simp only [innerMean, h]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    integral_sin_sq_quarter, intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

theorem outerMean_semicircle {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    outerMean (fun x => 2 * (1 - x ^ 2)) b = 1 - b ^ 2 := by
  have h : ∀ s : ℝ, 2 * (1 - √(b ^ 2 + (1 - b ^ 2) * Real.sin s ^ 2) ^ 2) =
      (2 - 2 * b ^ 2) - (2 - 2 * b ^ 2) * Real.sin s ^ 2 := fun s => by
    rw [Real.sq_sqrt]
    · ring
    · have : 0 ≤ 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
      positivity
  simp only [outerMean, h]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    integral_sin_sq_quarter, intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

/-- For the semicircle density the solutions of `G(a) = s` and `H(b) = s` are explicit. -/
theorem semicircle_solutions :
    (∀ s ∈ Set.Ioo 1 (ratioMax fun x => 2 * (1 - x ^ 2)), √(2 - s) ∈ Set.Ioo (0 : ℝ) 1 ∧
        innerMean (fun x => 2 * (1 - x ^ 2)) √(2 - s) = s) ∧
      ∀ s ∈ Set.Ioo (ratioMin fun x => 2 * (1 - x ^ 2)) 1, √(1 - s) ∈ Set.Ioo (0 : ℝ) 1 ∧
        outerMean (fun x => 2 * (1 - x ^ 2)) √(1 - s) = s := by
  rw [ratioMax_semicircle, ratioMin_semicircle]
  have key : ∀ u : ℝ, 0 < u → u < 1 → √u ∈ Set.Ioo (0 : ℝ) 1 := fun u h0 h1 =>
    ⟨Real.sqrt_pos.2 h0, by rw [Real.sqrt_lt' one_pos]; simpa using h1⟩
  constructor
  · intro s hs
    refine ⟨key _ (by linarith [hs.2]) (by linarith [hs.1]), ?_⟩
    rw [innerMean_semicircle, Real.sq_sqrt (by linarith [hs.2])]
    ring
  · intro s hs
    have h := key (1 - s) (by linarith [hs.2]) (by linarith [hs.1])
    refine ⟨h, ?_⟩
    rw [outerMean_semicircle ⟨h.1.le, h.2.le⟩, Real.sq_sqrt (by linarith [hs.2])]
    ring

/-! ## The Legendre weight and noise -/

theorem jacobi_zero (x : ℝ) : jacobi 0 0 x = 1 / 2 := by
  simp only [jacobi, Real.rpow_zero, mul_one, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

theorem isWeight_legendre : IsWeight (jacobi 0 0) := by
  rw [funext jacobi_zero]
  exact ⟨intervalIntegrable_const, by rw [intervalIntegral.integral_const]; norm_num⟩

theorem exists_isOrthonormal_legendre : ∃ φ : ℕ → ℝ[X], IsOrthonormal (jacobi 0 0) φ :=
  exists_isOrthonormal isWeight_legendre
    (Eventually.of_forall fun x => by rw [jacobi_zero]; norm_num)

/-- Independent normal variables are noise in the sense of `IsNoise`. -/
theorem exists_noise.{u} (n : ℕ) (σ : ℝ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ε : Fin n → Ω → ℝ), IsNoise P σ ε := by
  obtain ⟨Ω, mΩ, P, X, hm, hl, hi, hP⟩ :=
    exists_iid (ULift.{u} (Fin n)) (gaussianReal 0 (Real.toNNReal (σ ^ 2)))
  have hv : ((Real.toNNReal (σ ^ 2) : NNReal) : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  have hL2 : ∀ i, MemLp (X i) 2 P := fun i => by
    have h := memLp_id_gaussianReal' (μ := 0) (v := Real.toNNReal (σ ^ 2)) 2 (by simp)
    rw [← (hl i).map_eq] at h
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hl i).aemeasurable).1 h
  refine ⟨Ω, mΩ, P, hP, fun i => X ⟨i⟩, fun i => hL2 _, fun i => ?_, fun i j => ?_⟩
  · rw [(hl ⟨i⟩).integral_eq, integral_id_gaussianReal]
  · split_ifs with h
    · subst h
      rw [covariance_self (hl ⟨i⟩).aemeasurable, (hl ⟨i⟩).variance_eq, variance_id_gaussianReal, hv]
    · refine IndepFun.covariance_eq_zero (hi.indepFun fun he => h ?_) (hL2 _) (hL2 _)
      exact congrArg ULift.down he

end ExponentialWindow
