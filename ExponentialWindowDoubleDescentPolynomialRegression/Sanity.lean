/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.ExamplesCliff
public import ExponentialWindowDoubleDescentPolynomialRegression.ExamplesRate
public import ExponentialWindowDoubleDescentPolynomialRegression.Main

/-!
# Witnesses and tests

1. For each theorem of `Challenge.lean` that has arguments, a theorem that exhibits values of its
arguments and hypotheses together, and further examples for hypotheses inside the statements. The
other theorems have no arguments.
2. For each definition of `Challenge.lean`, a test that holds and a test that fails.

Many tests of the regression use the powers `X^k` in place of the orthonormal polynomials. They are
not orthonormal, but the definitions of the design matrix, the fit and the variance take any
sequence of polynomials.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow.Sanity

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-! ## 1. Witnesses for the compared theorems -/

/-- Witness for `exponential_window_and_cliff`. -/
theorem exponential_window_and_cliff_nonvacuous :
    ∃ (α β : ℝ) (_ : -1 / 2 ≤ α) (_ : -1 / 2 ≤ β) (φ : ℕ → ℝ[X])
      (_ : IsOrthonormal (jacobi α β) φ), True := by
  obtain ⟨φ, hφ⟩ := exists_isOrthonormal_legendre
  exact ⟨0, 0, neg_half_le_zero, neg_half_le_zero, φ, hφ, trivial⟩

/-- Witness for `extremal_densities`. -/
theorem extremal_densities_nonvacuous : ∃ (r : ℝ → ℝ) (_ : IsDesign r), True :=
  ⟨_, isDesign_equiRatio, trivial⟩

/-- Witness for `variance_rate`. -/
theorem variance_rate_nonvacuous :
    ∃ (r : ℝ → ℝ) (_ : IsDesign r) (α β : ℝ) (_ : -1 / 2 ≤ α) (_ : -1 / 2 ≤ β) (φ : ℕ → ℝ[X])
      (_ : IsOrthonormal (jacobi α β) φ) (closed : Bool) (x : ∀ n : ℕ, Fin n → ℝ)
      (_ : ∀ n, 2 ≤ n → IsNodes r closed n (x n)), True := by
  obtain ⟨φ, hφ⟩ := exists_isOrthonormal_legendre
  exact ⟨_, isDesign_equiRatio, 0, 0, neg_half_le_zero, neg_half_le_zero, φ, hφ, true, equispaced,
    fun _ hn => isNodes_equispaced hn, trivial⟩

/-- Witness for `rate_shape`. -/
theorem rate_shape_nonvacuous : ∃ (r : ℝ → ℝ) (_ : IsDesign r), True :=
  extremal_densities_nonvacuous

/-- Witness for `rate_duality`: `π/2 < 2`. -/
theorem rate_duality_nonvacuous :
    ∃ (r : ℝ → ℝ) (_ : IsDesign r) (c₀ : ℝ) (_ : ratioMax r < c₀), True :=
  ⟨_, isDesign_equiRatio, 2, by rw [ratioMax_equiRatio]; linarith [Real.pi_lt_four], trivial⟩

/-- Witness for `explicit_rate`. -/
theorem explicit_rate_nonvacuous : ∃ (r : ℝ → ℝ) (_ : IsDesign r) (_ : IsPeaked r), True :=
  ⟨_, isDesign_equiRatio, isPeaked_equiRatio, trivial⟩

/-- Witness for `rate_at_upper_end`. -/
theorem rate_at_upper_end_nonvacuous :
    ∃ (r : ℝ → ℝ) (_ : IsDesign r) (_ : IsPeaked r) (q κ : ℝ) (_ : 0 < q) (_ : 0 < κ)
      (_ : HasPowerPeak r q κ), True :=
  ⟨_, isDesign_equiRatio, isPeaked_equiRatio, 2, Real.pi / 4, two_pos, by positivity,
    hasPowerPeak_equiRatio, trivial⟩

/-- Witness for `variance_above_window`. -/
theorem variance_above_window_nonvacuous :
    ∃ (r : ℝ → ℝ) (_ : IsDesign r) (α β : ℝ) (_ : -1 / 2 ≤ α) (_ : -1 / 2 ≤ β) (φ : ℕ → ℝ[X])
      (_ : IsOrthonormal (jacobi α β) φ) (closed : Bool) (x : ∀ n : ℕ, Fin n → ℝ)
      (_ : ∀ n, 2 ≤ n → IsNodes r closed n (x n)), True :=
  variance_rate_nonvacuous

/-- Witness for `bias_limit`. -/
theorem bias_limit_nonvacuous :
    ∃ (r : ℝ → ℝ) (_ : IsDesign r) (_ : IsLocallyHolder r) (α β : ℝ) (_ : -1 / 2 ≤ α)
      (_ : -1 / 2 ≤ β) (φ : ℕ → ℝ[X]) (_ : IsOrthonormal (jacobi α β) φ) (closed : Bool)
      (x : ∀ n : ℕ, Fin n → ℝ) (_ : ∀ n, 2 ≤ n → IsNodes r closed n (x n)), True := by
  obtain ⟨φ, hφ⟩ := exists_isOrthonormal_legendre
  exact ⟨_, isDesign_equiRatio, isLocallyHolder_equiRatio, 0, 0, neg_half_le_zero,
    neg_half_le_zero, φ, hφ, true, equispaced, fun _ hn => isNodes_equispaced hn, trivial⟩

/-- Witness for `variance_near_upper_end`. -/
theorem variance_near_upper_end_nonvacuous :
    ∃ (r : ℝ → ℝ) (_ : IsDesign r) (_ : IsPeaked r) (α β : ℝ) (_ : -1 / 2 ≤ α) (_ : -1 / 2 ≤ β)
      (_closed : Bool), True :=
  ⟨_, isDesign_equiRatio, isPeaked_equiRatio, 0, 0, neg_half_le_zero, neg_half_le_zero, true,
    trivial⟩

/-- Witness for `sharp_cliff`. -/
theorem sharp_cliff_nonvacuous :
    ∃ (r : ℝ → ℝ) (_ : IsDesign r) (_ : IsPeaked r) (q κ : ℝ) (_ : 0 < q) (_ : 0 < κ)
      (_ : HasPowerPeak r q κ) (α β : ℝ) (_ : -1 / 2 ≤ α) (_ : -1 / 2 ≤ β) (φ : ℕ → ℝ[X])
      (_ : IsOrthonormal (jacobi α β) φ) (closed : Bool) (x : ∀ n : ℕ, Fin n → ℝ)
      (_ : ∀ n, 2 ≤ n → IsNodes r closed n (x n)), True := by
  obtain ⟨φ, hφ⟩ := exists_isOrthonormal_legendre
  exact ⟨_, isDesign_equiRatio, isPeaked_equiRatio, 2, Real.pi / 4, two_pos, by positivity,
    hasPowerPeak_equiRatio, 0, 0, neg_half_le_zero, neg_half_le_zero, φ, hφ, true, equispaced,
    fun _ hn => isNodes_equispaced hn, trivial⟩

/-- Witness for `ratio_bounds`. -/
theorem ratio_bounds_nonvacuous : ∃ (r : ℝ → ℝ) (_ : IsDesign r), True :=
  extremal_densities_nonvacuous

/-- Witness for `nodes_spec`. -/
theorem nodes_spec_nonvacuous :
    ∃ (r : ℝ → ℝ) (_ : IsDesign r) (_closed : Bool) (n : ℕ) (_ : 2 ≤ n), True :=
  ⟨_, isDesign_equiRatio, false, 2, le_rfl, trivial⟩

/-- Witness for `orthonormal_polynomials`. -/
theorem orthonormal_polynomials_nonvacuous :
    ∃ (α β : ℝ) (_ : -1 / 2 ≤ α) (_ : -1 / 2 ≤ β), True :=
  ⟨0, 0, neg_half_le_zero, neg_half_le_zero, trivial⟩

/-- Witness for `pinv_spec`, with more parameters than data. -/
theorem pinv_spec_nonvacuous :
    ∃ (α β : ℝ) (_ : -1 / 2 ≤ α) (_ : -1 / 2 ≤ β) (φ : ℕ → ℝ[X])
      (_ : IsOrthonormal (jacobi α β) φ) (n _p : ℕ) (x : Fin n → ℝ) (_ : Function.Injective x),
      True := by
  obtain ⟨φ, hφ⟩ := exists_isOrthonormal_legendre
  exact ⟨0, 0, neg_half_le_zero, neg_half_le_zero, φ, hφ, 2, 3, _, equispaced_injective le_rfl,
    trivial⟩

/-- Witness for `fit_spec`. -/
theorem fit_spec_nonvacuous :
    ∃ (α β : ℝ) (_ : -1 / 2 ≤ α) (_ : -1 / 2 ≤ β) (φ : ℕ → ℝ[X])
      (_ : IsOrthonormal (jacobi α β) φ) (n _p : ℕ) (x : Fin n → ℝ) (_ : Function.Injective x)
      (_y : Fin n → ℝ), True := by
  obtain ⟨φ, hφ⟩ := exists_isOrthonormal_legendre
  exact ⟨0, 0, neg_half_le_zero, neg_half_le_zero, φ, hφ, 2, 3, _, equispaced_injective le_rfl,
    ![0, 1], trivial⟩

/-- Witness for `risk_decomposition`, with noise of variance `1`. -/
theorem risk_decomposition_nonvacuous.{u} :
    ∃ (α β : ℝ) (_ : -1 / 2 ≤ α) (_ : -1 / 2 ≤ β) (φ : ℕ → ℝ[X])
      (_ : IsOrthonormal (jacobi α β) φ) (n _p : ℕ) (x : Fin n → ℝ) (_ : Function.Injective x)
      (_f : ℝ[X]) (Ω : Type u) (_mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (σ : ℝ) (ε : Fin n → Ω → ℝ) (_ : IsNoise P σ ε), True := by
  obtain ⟨φ, hφ⟩ := exists_isOrthonormal_legendre
  obtain ⟨Ω, mΩ, P, hP, ε, hε⟩ := exists_noise.{u} 2 1
  exact ⟨0, 0, neg_half_le_zero, neg_half_le_zero, φ, hφ, 2, 3, _, equispaced_injective le_rfl, X,
    Ω, mΩ, P, hP, 1, ε, hε, trivial⟩

/-- Witness for `potential_spec`. -/
theorem potential_spec_nonvacuous :
    ∃ (h : ℝ → ℝ) (_ : IntervalIntegrable h volume (-1) 1) (c : ℝ)
      (_ : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), |h x| ≤ c * arcsine x), True :=
  ⟨arcsine, intervalIntegrable_arcsine, 1, by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [one_mul, abs_of_pos (arcsine_pos hx)], trivial⟩

/-- Witness for `integrals_converge`. -/
theorem integrals_converge_nonvacuous :
    ∃ (r : ℝ → ℝ) (_ : IsDesign r) (α β : ℝ) (_ : -1 / 2 ≤ α) (_ : -1 / 2 ≤ β), True :=
  ⟨_, isDesign_equiRatio, 0, 0, neg_half_le_zero, neg_half_le_zero, trivial⟩

/-! ## 2. Hypotheses inside the statements -/

/-- The sequences in the cliff theorems exist for equispaced nodes: `(π n/2 - p_n)/W_n` can tend to
every real number `C`, with `p_n ≤ π n/2 - C W_n`, and to `∞` and `-∞`. -/
theorem cliff_sequences :
    (∀ C : ℝ, ∃ p : ℕ → ℕ,
      (∀ᶠ n in atTop, n ≤ p n ∧ (p n : ℝ) ≤ Real.pi / 2 * n - C * equiScale n) ∧
        Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 (Real.pi / 2)) ∧
        Tendsto (fun n : ℕ => (Real.pi / 2 * n - p n) / equiScale n) atTop (𝓝 C)) ∧
      (∃ p : ℕ → ℕ, (∀ᶠ n in atTop, n ≤ p n) ∧
        Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 (Real.pi / 2)) ∧
        Tendsto (fun n : ℕ => (Real.pi / 2 * n - p n) / equiScale n) atTop atTop) ∧
      ∃ p : ℕ → ℕ, (∀ᶠ n in atTop, n ≤ p n) ∧
        Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 (Real.pi / 2)) ∧
        Tendsto (fun n : ℕ => (Real.pi / 2 * n - p n) / equiScale n) atTop atBot :=
  ⟨exists_cliff_real, exists_cliff_atTop, exists_cliff_atBot⟩

/-- Functions `a` and `b` as in `explicit_rate` exist for the semicircle density: `√(2-s)` and
`√(1-s)`. -/
theorem explicit_rate_inner :
    (∀ s ∈ Set.Ioo 1 (ratioMax fun x => 2 * (1 - x ^ 2)), √(2 - s) ∈ Set.Ioo (0 : ℝ) 1 ∧
        innerMean (fun x => 2 * (1 - x ^ 2)) √(2 - s) = s) ∧
      ∀ s ∈ Set.Ioo (ratioMin fun x => 2 * (1 - x ^ 2)) 1, √(1 - s) ∈ Set.Ioo (0 : ℝ) 1 ∧
        outerMean (fun x => 2 * (1 - x ^ 2)) √(1 - s) = s :=
  semicircle_solutions

/-- The intervals of `γ` in `explicit_rate` are not empty for equispaced nodes. -/
theorem explicit_rate_ranges :
    3 / 2 ∈ Set.Ioo 1 (ratioMax equiRatio) ∧ 1 / 2 ∈ Set.Ioo (ratioMin equiRatio) 1 := by
  rw [ratioMax_equiRatio, ratioMin_equiRatio]
  exact ⟨⟨by norm_num, by linarith [Real.pi_gt_three]⟩, by norm_num, by norm_num⟩

/-- The nodes in `exceptional_example` exist under both rules. -/
theorem exceptional_example_inner (closed : Bool) {n : ℕ} (hn : 2 ≤ n) :
    ∃ x : Fin n → ℝ, IsNodes (fun _ => 1) closed n x :=
  ⟨_, isNodes_arcsine closed hn⟩

/-- The numbers `n = 2` and `p = 3` satisfy the inner hypotheses of `variance_near_upper_end` for
equispaced nodes. -/
theorem variance_near_upper_end_inner :
    IsNodes equiRatio true 2 (equispaced 2) ∧ ((3 : ℕ) : ℝ) ≤ ratioMax equiRatio * (2 : ℕ) := by
  rw [ratioMax_equiRatio]
  refine ⟨isNodes_equispaced le_rfl, ?_⟩
  push_cast
  linarith [Real.pi_gt_three]

/-! ## 3. Densities, nodes and weights -/

/-- **`arcsine`, test that holds.** -/
theorem arcsine_zero : arcsine 0 = 1 / Real.pi := by simp [arcsine]

/-- **`arcsine`, test that fails.** The arcsine density is not constant. -/
theorem arcsine_ne : arcsine (3 / 5) ≠ arcsine 0 := by
  have h : √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [arcsine_zero, arcsine, h]
  intro h'
  field_simp at h'
  norm_num at h'

/-- **`rho`, test that holds.** -/
theorem rho_values : rho equiRatio 0 = 1 / 2 ∧ rho (fun _ => 1) 0 = 1 / Real.pi :=
  ⟨rho_equiRatio (by norm_num), by rw [rho_one, arcsine_zero]⟩

/-- **`rho`, test that fails.** `ρ` is not the ratio `r` itself. -/
theorem rho_ne : rho equiRatio 0 ≠ equiRatio 0 := by
  rw [rho_values.1]
  simp only [equiRatio]
  norm_num
  linarith [Real.pi_gt_three]

/-- **`IsDesign`, tests that hold**: the arcsine density, the constant density and the semicircle
density. The last two ratios vanish at the ends. -/
theorem isDesign_tests :
    IsDesign (fun _ => 1) ∧ IsDesign equiRatio ∧ IsDesign fun x => 2 * (1 - x ^ 2) :=
  ⟨isDesign_one, isDesign_equiRatio, isDesign_semicircle⟩

/-- **`IsDesign`, test that fails.** The density `2 η` has the mass `2`. -/
theorem not_isDesign_two : ¬ IsDesign fun _ => 2 := fun h => by
  have h1 := h.mass
  simp only [rho, intervalIntegral.integral_const_mul, integral_arcsine] at h1
  norm_num at h1

/-- **`ratioMin`, test that holds.** -/
theorem ratioMin_values : ratioMin equiRatio = 0 ∧ ratioMin (fun _ => 1) = 1 :=
  ⟨ratioMin_equiRatio, by
    rw [ratioMin, Set.Nonempty.image_const ⟨0, by norm_num⟩, csInf_singleton]⟩

/-- **`ratioMin`, test that fails.** -/
theorem ratioMin_ne : ratioMin equiRatio ≠ equiRatio 0 := by
  rw [ratioMin_equiRatio]
  simpa [equiRatio] using Real.pi_div_two_pos.ne

/-- **`ratioMax`, test that holds.** -/
theorem ratioMax_values : ratioMax equiRatio = Real.pi / 2 ∧ ratioMax (fun _ => 1) = 1 :=
  ⟨ratioMax_equiRatio, by
    rw [ratioMax, Set.Nonempty.image_const ⟨0, by norm_num⟩, csSup_singleton]⟩

/-- **`ratioMax`, test that fails.** -/
theorem ratioMax_ne : ratioMax equiRatio ≠ equiRatio 1 := by
  rw [ratioMax_equiRatio]
  simp [equiRatio]

/-- **`level`, tests that hold.** The middle one of three nodes, and the first of two. -/
theorem level_values :
    level true 3 1 = 1 / 2 ∧ level false 3 1 = 1 / 2 ∧ level true 2 0 = 0 ∧
      level false 2 0 = 1 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [level]

/-- **`level`, test that fails.** The two rules differ. -/
theorem level_ne : level true 2 0 ≠ level false 2 0 := by
  rw [level_values.2.2.1, level_values.2.2.2]
  norm_num

/-- **`IsNodes`, test that holds.** -/
theorem isNodes_three : IsNodes equiRatio true 3 (equispaced 3) := isNodes_equispaced (by norm_num)

/-- **`IsNodes`, test that fails.** The nodes `-1, 1` are not the nodes of the open rule. -/
theorem not_isNodes_open : ¬ IsNodes equiRatio false 2 (equispaced 2) := fun h => by
  have h1 := (h 0).2
  rw [(isNodes_equispaced le_rfl 0).2] at h1
  exact level_ne h1

/-- **`equispaced`, test that holds.** Three nodes are `-1, 0, 1`. -/
theorem equispaced_three :
    equispaced 3 0 = -1 ∧ equispaced 3 1 = 0 ∧ equispaced 3 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [equispaced]

/-- **`equispaced`, test that fails.** The second of four nodes is `-1/3`, not `-1/2`. -/
theorem equispaced_four_ne : equispaced 4 1 ≠ -1 / 2 := by norm_num [equispaced]

/-- **`equiRatio`, test that holds.** -/
theorem equiRatio_values : equiRatio 0 = Real.pi / 2 ∧ equiRatio 1 = 0 := by
  constructor <;> simp [equiRatio]

/-- **`equiRatio`, test that fails.** -/
theorem equiRatio_ne : equiRatio 1 ≠ equiRatio 0 := by
  rw [equiRatio_values.1, equiRatio_values.2]
  exact Real.pi_div_two_pos.ne

/-- **`jacobi`, tests that hold.** The Legendre weight and the weight `(1-x)/2`. -/
theorem jacobi_values : (∀ x, jacobi 0 0 x = 1 / 2) ∧ ∀ x, jacobi 1 0 x = (1 - x) / 2 := by
  refine ⟨jacobi_zero, fun x => ?_⟩
  have h : ∫ t in (-1 : ℝ)..1, (1 - t) = 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (show IntervalIntegrable (fun t : ℝ => t) volume (-1) 1 from
        continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
    norm_num
  simp only [jacobi, Real.rpow_one, Real.rpow_zero, mul_one, h]

/-- **`jacobi`, test that fails.** The exponent `α` belongs to the end `1`. -/
theorem jacobi_ne : jacobi 1 0 1 ≠ jacobi 1 0 (-1) := by
  rw [jacobi_values.2, jacobi_values.2]
  norm_num

theorem orthonormal_zero (φ : ℕ → ℝ[X]) (hφ : IsOrthonormal (jacobi 0 0) φ) :
    φ 0 = C 1 ∨ φ 0 = C (-1) := by
  have h0 : φ 0 = C ((φ 0).coeff 0) := eq_C_of_degree_le_zero (by rw [hφ.1 0]; simp)
  have h1 := hφ.2 0 0
  rw [h0] at h1
  simp only [eval_C, jacobi_zero, intervalIntegral.integral_const, ite_true] at h1
  have h2 : ((φ 0).coeff 0 - 1) * ((φ 0).coeff 0 + 1) = 0 := by
    norm_num at h1
    linarith
  rcases mul_eq_zero.1 h2 with h | h
  · left; rw [h0]; congr 1; linarith
  · right; rw [h0]; congr 1; linarith

/-- **`IsOrthonormal`, test that holds.** Orthonormal polynomials for the Legendre weight exist, and
the first of them is `1` or `-1`. -/
theorem isOrthonormal_legendre :
    (∃ φ : ℕ → ℝ[X], IsOrthonormal (jacobi 0 0) φ) ∧
      ∀ φ : ℕ → ℝ[X], IsOrthonormal (jacobi 0 0) φ → φ 0 = C 1 ∨ φ 0 = C (-1) :=
  ⟨exists_isOrthonormal_legendre, orthonormal_zero⟩

/-- The powers `X^k`. -/
abbrev powers : ℕ → ℝ[X] := fun k => X ^ k

/-- The two nodes `-1, 1`. -/
abbrev pair : Fin 2 → ℝ := equispaced 2

/-- The node `-1`. -/
abbrev single : Fin 1 → ℝ := equispaced 1

/-- **`IsOrthonormal`, test that fails.** The square of `X` has the mean `1/3`. -/
theorem not_isOrthonormal_powers : ¬ IsOrthonormal (jacobi 0 0) powers := fun h => by
  have h1 := h.2 1 1
  simp only [jacobi_zero] at h1
  have h2 : ∫ x in (-1 : ℝ)..1, (powers 1).eval x * (powers 1).eval x * (1 / 2) = 1 / 3 := by
    have : ∀ x : ℝ, (powers 1).eval x * (powers 1).eval x * (1 / 2) = x ^ 2 * (1 / 2) := fun x => by
      simp [powers]; ring
    simp only [this, intervalIntegral.integral_mul_const, integral_pow]
    norm_num
  rw [h2] at h1
  norm_num at h1

/-! ## 4. The regression -/

/-- **`design`, test that holds.** Two nodes and two powers. -/
theorem design_two : design powers pair 2 = !![1, -1; 1, 1] := by
  ext i k
  fin_cases i <;> fin_cases k <;> norm_num [design, pair, single, equispaced, powers]

/-- **`design`, test that fails.** The rows belong to the nodes, not to the powers. -/
theorem design_two_ne : design powers pair 2 ≠ !![1, 1; -1, 1] := fun h => by
  have := congrFun (congrFun h 0) 1
  norm_num [design, pair, single, equispaced, powers] at this

/-- **`pinv`, tests that hold**, for a column and for a row. -/
theorem pinv_column_row :
    pinv !![(1 : ℝ); 1] = !![1 / 2, 1 / 2] ∧ pinv !![(1 : ℝ), 1] = !![1 / 2; 1 / 2] := by
  constructor
  · rw [pinv, ite_eq_left (by norm_num), Matrix.inv_subsingleton]
    ext i j
    fin_cases i
    fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.diagonal]
  · rw [pinv, ite_eq_right (by norm_num), Matrix.inv_subsingleton]
    ext i j
    fin_cases j
    fin_cases i <;> norm_num [Matrix.mul_apply, Matrix.diagonal]

/-- **`pinv`, test that fails.** The pseudoinverse of the row `(1, 1)` is not its transpose. -/
theorem pinv_row_ne : pinv !![(1 : ℝ), 1] ≠ !![1; 1] := fun h => by
  rw [pinv_column_row.2] at h
  have := congrFun (congrFun h 0) 0
  norm_num at this

theorem design_powers_column : design powers pair 1 = !![1; 1] := by
  ext i k
  fin_cases k
  fin_cases i <;> norm_num [design, powers]

theorem design_powers_row : design powers single 2 = !![1, -1] := by
  ext i k
  fin_cases i
  fin_cases k <;> norm_num [design, pair, single, equispaced, powers]

theorem pinv_design_powers_row : pinv (design powers single 2) = !![1 / 2; -1 / 2] := by
  rw [design_powers_row, pinv, ite_eq_right (by norm_num), Matrix.inv_subsingleton]
  ext i j
  fin_cases j
  fin_cases i <;> norm_num [Matrix.mul_apply, Matrix.diagonal]

/-- The matrices that satisfy the four identities inside `pinv_spec` exist: for the Legendre weight,
two nodes and one coefficient, `G = (c/2, c/2)` with the constant `c = φ_0` is one. -/
theorem pinv_spec_inner (φ : ℕ → ℝ[X]) (hφ : IsOrthonormal (jacobi 0 0) φ) :
    ∃ G : Matrix (Fin 1) (Fin 2) ℝ, design φ pair 1 * G * design φ pair 1 = design φ pair 1 ∧
      G * design φ pair 1 * G = G ∧ (design φ pair 1 * G)ᵀ = design φ pair 1 * G ∧
      (G * design φ pair 1)ᵀ = G * design φ pair 1 := by
  have key : ∀ c : ℝ, c * c = 1 → φ 0 = C c → design φ pair 1 = !![c; c] := fun c _ h => by
    ext i k
    fin_cases k
    fin_cases i <;> simp [design, h]
  have main : ∀ c : ℝ, c * c = 1 → φ 0 = C c →
      ∃ G : Matrix (Fin 1) (Fin 2) ℝ, design φ pair 1 * G * design φ pair 1 = design φ pair 1 ∧
      G * design φ pair 1 * G = G ∧ (design φ pair 1 * G)ᵀ = design φ pair 1 * G ∧
      (G * design φ pair 1)ᵀ = G * design φ pair 1 := fun c hc h => by
    rw [key c hc h]
    refine ⟨!![c / 2, c / 2], ?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination c * hc | linear_combination (c / 2) * hc
  rcases orthonormal_zero φ hφ with h | h
  · exact main 1 (by norm_num) h
  · exact main (-1) (by norm_num) h

/-- **`variance`, tests that hold**, for the powers: more data than coefficients, and fewer. -/
theorem variance_powers : variance powers pair 1 = 1 / 2 ∧ variance powers single 2 = 1 / 2 := by
  constructor
  · rw [variance, design_powers_column, pinv_column_row.1]
    norm_num [Fin.sum_univ_two]
  · rw [variance, pinv_design_powers_row]
    norm_num [Fin.sum_univ_two]

/-- **`variance`, test that fails.** It is not the squared norm of the design matrix itself. -/
theorem variance_powers_ne : variance powers pair 1 ≠ ∑ i, ∑ k, design powers pair 1 i k ^ 2 := by
  rw [variance_powers.1, design_powers_column]
  norm_num [Fin.sum_univ_two]

theorem fit_powers_mean (y : Fin 2 → ℝ) : fit powers pair 1 y = C ((y 0 + y 1) / 2) := by
  rw [fit, design_powers_column, pinv_column_row.1]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.val_zero, powers,
    pow_zero, mul_one]
  congr 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- **`fit`, tests that hold.** One coefficient gives the mean of the data. With two coefficients
and one node `x_0 = -1` the interpolant of the value `2` with the smallest coefficient norm is `1 -
X`. -/
theorem fit_powers :
    (∀ y : Fin 2 → ℝ, fit powers pair 1 y = C ((y 0 + y 1) / 2)) ∧
      fit powers single 2 (fun _ => 2) = 1 - X := by
  refine ⟨fit_powers_mean, ?_⟩
  rw [fit, pinv_design_powers_row]
  refine Polynomial.funext fun x => ?_
  simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct, powers]
  ring

/-- **`fit`, test that fails.** The constant `2` also takes the value `2` at the node, but its
coefficient norm is larger. -/
theorem fit_powers_ne : fit powers single 2 (fun _ => 2) ≠ C 2 := fun h => by
  rw [fit_powers.2] at h
  have := congrArg (fun q : ℝ[X] => q.eval 1) h
  norm_num at this

/-- The polynomials `q` inside `fit_spec` exist in both cases, for any sequence `φ`. For `p ≤ n`,
with `n = 2` and `p = 1`, take `0`, or `1` if the fit is `0`. For `n ≤ p`, with `n = 2`, `p = 3` and
the data `0`, the fit is `0` and `X² - 1` is another polynomial of degree less than `3` that
vanishes at both nodes. -/
theorem fit_spec_inner (φ : ℕ → ℝ[X]) :
    (∀ y : Fin 2 → ℝ, ∃ q : ℝ[X], q.degree < (1 : ℕ) ∧ q ≠ fit φ pair 1 y) ∧
      ∃ q : ℝ[X], q.degree < (3 : ℕ) ∧ (∀ i, q.eval (pair i) = (0 : Fin 2 → ℝ) i) ∧
        q ≠ fit φ pair 3 0 := by
  constructor
  · intro y
    by_cases h : fit φ pair 1 y = 0
    · refine ⟨1, ?_, by rw [h]; exact one_ne_zero⟩
      rw [degree_one]
      exact_mod_cast one_pos
    · exact ⟨0, by rw [degree_zero]; exact WithBot.bot_lt_coe _, fun h' => h h'.symm⟩
  · have hd : (X ^ 2 - 1 : ℝ[X]).degree = 2 := by
      have := degree_X_pow_sub_C (R := ℝ) two_pos 1
      simpa using this
    refine ⟨X ^ 2 - 1, by rw [hd]; exact_mod_cast (by norm_num : 2 < 3), fun i => ?_, fun h => ?_⟩
    · fin_cases i <;> norm_num [pair, equispaced]
    · have h0 : fit φ pair 3 0 = 0 := by simp [fit]
      rw [h0] at h
      rw [h, degree_zero] at hd
      exact absurd hd (by decide)

/-- **`squaredError`, test that holds.** For `f = X`, the nodes `-1, 1` and the noise values `1, 1`,
one coefficient gives the fit `1`, and the mean of `(x - 1)²` is `4/3`. -/
theorem squaredError_powers :
    squaredError (jacobi 0 0) powers pair 1 X (fun _ => 1) = 4 / 3 := by
  rw [squaredError, fit_powers_mean]
  simp only [jacobi_zero]
  have h : ∀ x : ℝ, ((X : ℝ[X]).eval x - (C (((X : ℝ[X]).eval (pair 0) + 1 +
      ((X : ℝ[X]).eval (pair 1) + 1)) / 2)).eval x) ^ 2 * (1 / 2) =
      (x - 1) ^ 2 * (1 / 2) := by
    intro x
    norm_num [pair, equispaced]
  simp only [h, intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ 2) 1, integral_pow]
  norm_num

/-- **`bias`, test that holds.** Without noise the fit is `0`, and the mean of `x²` is `1/3`. -/
theorem bias_powers : bias (jacobi 0 0) powers pair 1 X = 1 / 3 := by
  rw [bias, squaredError, fit_powers_mean]
  simp only [jacobi_zero]
  have h : ∀ x : ℝ, ((X : ℝ[X]).eval x -
      (C (((X : ℝ[X]).eval (pair 0) + (0 : Fin 2 → ℝ) 0 +
      ((X : ℝ[X]).eval (pair 1) + (0 : Fin 2 → ℝ) 1)) / 2)).eval x) ^ 2 * (1 / 2) =
      x ^ 2 * (1 / 2) := by
    intro x
    norm_num [pair, equispaced]
  simp only [h, intervalIntegral.integral_mul_const, integral_pow]
  norm_num

/-- **`squaredError`, test that fails.** The noise values change the squared error. -/
theorem squaredError_powers_ne :
    squaredError (jacobi 0 0) powers pair 1 X (fun _ => 1) ≠
      squaredError (jacobi 0 0) powers pair 1 X 0 := by
  have h := bias_powers
  rw [bias] at h
  rw [squaredError_powers, h]
  norm_num

/-- **`bias`, test that fails.** One coefficient cannot fit `X`. -/
theorem bias_powers_ne : bias (jacobi 0 0) powers pair 1 X ≠ 0 := by
  rw [bias_powers]
  norm_num

/-- **`IsNoise`, test that holds.** Every `n` and `σ` admit noise. -/
theorem isNoise_exists.{u} (n : ℕ) (σ : ℝ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ε : Fin n → Ω → ℝ), IsNoise P σ ε :=
  exists_noise n σ

/-- **`IsNoise`, test that fails.** The same nonzero noise at both nodes is correlated. -/
theorem not_isNoise_equal {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (Z : Ω → ℝ) :
    ¬ IsNoise P 1 (fun _ : Fin 2 => Z) := fun h => by
  have h0 := h.covariance_eq 0 0
  have h1 := h.covariance_eq 0 1
  rw [h0] at h1
  norm_num at h1

/-! ## 5. Potentials, extremal densities and the rate -/

/-- **`potential`, tests that hold.** The potential of the constant density `1/2` is `-1` at `0` and
`log 2 - 1` at `1`. That of the arcsine density is `-log 2` on `[-1, 1]`. -/
theorem potential_values :
    potential (fun _ => 1 / 2) 0 = -1 ∧ potential (fun _ => 1 / 2) 1 = Real.log 2 - 1 ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, potential arcsine x = -Real.log 2 :=
  ⟨potential_half_zero, potential_half_one, fun _ hx => potential_arcsine hx⟩

/-- **`potential`, test that fails.** The potential of the constant density is not constant. -/
theorem potential_ne : potential (fun _ => 1 / 2) 1 ≠ potential (fun _ => 1 / 2) 0 := by
  rw [potential_half_zero, potential_half_one]
  linarith [Real.log_pos one_lt_two]

/-- **`IsExtremal`, tests that hold.** For `γ = 1` the density `ρ` itself, and for `ρ = η` the
density `γ η`, here with `γ = 2` and `γ = 1/2`. -/
theorem isExtremal_tests :
    IsExtremal equiRatio 1 (rho equiRatio) ∧
      IsExtremal (fun _ => 1) 2 (fun x => 2 * arcsine x) ∧
      IsExtremal (fun _ => 1) (1 / 2) fun x => 1 / 2 * arcsine x :=
  ⟨isExtremal_one isDesign_equiRatio, isExtremal_arcsine two_pos, isExtremal_arcsine (by norm_num)⟩

/-- **`IsExtremal`, test that fails.** The constant density `1` has the mass `2` and lies above
`1/2`, but its potential is not maximal at the points where it does. -/
theorem not_isExtremal_one : ¬ IsExtremal equiRatio 2 fun _ => 1 := not_isExtremal_const

/-- **`density`, test that holds.** `h_1 = ρ`. -/
theorem density_equiRatio_one :
    ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), density equiRatio 1 x = 1 / 2 := by
  filter_upwards [density_one isDesign_equiRatio, ae_rho_equiRatio] with x h1 h2
  rw [h1, h2]

/-- **`density`, test that fails.** `h_1` is not the arcsine density for equispaced nodes. -/
theorem density_equiRatio_one_ne :
    ¬ ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), density equiRatio 1 x = arcsine x := fun h => by
  have h1 : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 / 4 : ℝ) (1 / 4)), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ioo (by norm_num) (by norm_num)) h,
      ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ioo (by norm_num) (by norm_num)) density_equiRatio_one,
      ae_restrict_mem measurableSet_Ioo] with x h2 h3 hx
    have hs : 3 / 4 ≤ √(1 - x ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [hx.1, hx.2])
    have hp : 2 < Real.pi * √(1 - x ^ 2) := by nlinarith [Real.pi_gt_three]
    rw [h2, arcsine, div_eq_div_iff (by linarith) two_ne_zero] at h3
    linarith
  rw [ae_iff] at h1
  simp at h1
  linarith

/-- **`rate`, tests that hold.** For equispaced nodes `Λ(1) = 2 log 2`, and for the arcsine density
`Λ(1) = 0`. -/
theorem rate_values : rate equiRatio 1 = 2 * Real.log 2 ∧ rate (fun _ => 1) 1 = 0 :=
  ⟨rate_equiRatio_one, rate_arcsine_one⟩

/-- **`rate`, test that fails.** -/
theorem rate_ne : rate equiRatio 1 ≠ 0 := by
  rw [rate_equiRatio_one]
  exact (mul_pos two_pos (Real.log_pos one_lt_two)).ne'

/-- **`dualRatio`, test that holds.** -/
theorem dualRatio_values :
    dualRatio 2 equiRatio 0 = 2 - Real.pi / 2 ∧ dualRatio 3 (fun _ => 1) 0 = 1 := by
  constructor
  · rw [dualRatio, equiRatio_values.1]; norm_num
  · norm_num [dualRatio]

/-- **`dualRatio`, test that fails.** -/
theorem dualRatio_ne : dualRatio 2 equiRatio 0 ≠ equiRatio 0 := by
  rw [dualRatio_values.1, equiRatio_values.1]
  intro h
  linarith [Real.pi_gt_three]

/-! ## 6. The limits -/

/-- **`invInterp`, tests that hold.** -/
theorem invInterp_values :
    invInterp 1 = 1 ∧ invInterp 2 = 1 / 2 ∧ invInterp (3 / 2) = 3 / 4 := by
  have h1 : ⌊(1 : ℝ)⌋ = 1 := by norm_num
  have h2 : ⌊(2 : ℝ)⌋ = 2 := by norm_num
  have h3 : ⌊(3 / 2 : ℝ)⌋ = 1 := by norm_num [Int.floor_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [invInterp, h1]; norm_num
  · rw [invInterp, h2]; norm_num
  · rw [invInterp, h3]; norm_num

/-- **`invInterp`, test that fails.** Between integers it is not `1/m`. -/
theorem invInterp_ne : invInterp (3 / 2) ≠ 1 / (3 / 2) := by
  rw [invInterp_values.2.2]
  norm_num

/-- **`varLimit`, tests that hold.** For the arcsine density `r = 1`, so the limit is `v(γ)`. -/
theorem varLimit_values :
    varLimit (fun _ => 1) (jacobi 0 0) 1 = 1 ∧
      varLimit (fun _ => 1) (jacobi 0 0) (3 / 2) = 3 / 4 := by
  constructor <;> simp only [varLimit, div_one, jacobi_zero, invInterp_values.1,
    invInterp_values.2.2, intervalIntegral.integral_const, smul_eq_mul] <;> norm_num

/-- **`varLimit`, test that fails.** Above the window the limit is not `1`. -/
theorem varLimit_ne : varLimit (fun _ => 1) (jacobi 0 0) (3 / 2) ≠ 1 := by
  rw [varLimit_values.2]
  norm_num

/-- **`biasLimit`, tests that hold.** For `ρ = η` and `h = γ η` the integer part of `h/(2ρ)` is that
of `γ/2`. So for `f = 1` the value is `0` at `γ = 1` and `2/3` at `γ = 2`. -/
theorem biasLimit_values :
    biasLimit (fun _ => 1) (jacobi 0 0) (fun x => 1 * arcsine x) 1 = 0 ∧
      biasLimit (fun _ => 1) (jacobi 0 0) (fun x => 2 * arcsine x) 1 = 2 / 3 := by
  have key : ∀ (γ : ℝ) (k : ℤ), ⌊γ / 2⌋ = k →
      biasLimit (fun _ => 1) (jacobi 0 0) (fun x => γ * arcsine x) 1 =
        ∫ _x in (-1 : ℝ)..1, (1 - 1 / (1 + 2 * (k : ℝ))) * (1 / 2) := by
    intro γ k hk
    rw [biasLimit, intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have h0 := (arcsine_pos hx).ne'
    have h1 : γ * arcsine x / (2 * arcsine x) = γ / 2 := by field_simp
    simp only [rho_one, h1, hk, eval_one, jacobi_zero]
    ring
  constructor
  · rw [key 1 0 (by norm_num [Int.floor_eq_iff])]
    simp
  · rw [key 2 1 (by norm_num), intervalIntegral.integral_const]
    norm_num

/-- **`biasLimit`, test that fails.** -/
theorem biasLimit_ne :
    biasLimit (fun _ => 1) (jacobi 0 0) (fun x => 2 * arcsine x) 1 ≠ 0 := by
  rw [biasLimit_values.2]
  norm_num

/-- For `ρ = η` and the family `γ η` the quotient `h/(2ρ)` is `γ/2` at every point. -/
theorem exceptional_arcsine_iff (γ : ℝ) :
    γ ∈ exceptional (fun _ => 1) (fun γ x => γ * arcsine x) ↔ 1 < γ ∧ ∃ k : ℤ, γ / 2 = k := by
  have h : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      γ * arcsine x / (2 * rho (fun _ => 1) x) = γ / 2 := fun x hx => by
    have h0 := (arcsine_pos hx).ne'
    rw [rho_one]
    field_simp
  refine and_congr_right fun _ => ⟨fun h1 => ?_, fun h1 => ?_⟩
  · obtain ⟨x, hx, k, hk⟩ := nonempty_of_measure_ne_zero h1.ne'
    exact ⟨k, by rw [← h x hx]; exact hk⟩
  · obtain ⟨k, hk⟩ := h1
    refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioo (-1 : ℝ) 1) fun x hx =>
      ⟨hx, k, by rw [h x hx]; exact hk⟩)
    rw [Real.volume_Ioo]
    norm_num

/-- **`exceptional`, test that holds.** For `ρ = η` and `h_γ = γ η` the ratio `2` is exceptional. -/
theorem two_mem_exceptional : 2 ∈ exceptional (fun _ => 1) fun γ x => γ * arcsine x :=
  (exceptional_arcsine_iff 2).2 ⟨one_lt_two, 1, by norm_num⟩

/-- **`exceptional`, test that fails.** The ratio `3` is not. -/
theorem three_notMem_exceptional :
    ¬ 3 ∈ exceptional (fun _ => 1) fun γ x => γ * arcsine x := fun h => by
  obtain ⟨-, k, hk⟩ := (exceptional_arcsine_iff 3).1 h
  have h1 : (3 : ℝ) = 2 * k := by linarith
  have h2 : (3 : ℤ) = 2 * k := by exact_mod_cast h1
  omega

/-- The ratio `1` satisfies the hypotheses of the first two items of `bias_limit`. -/
theorem one_notMem_exceptional (r : ℝ → ℝ) : ¬ 1 ∈ exceptional r (density r) :=
  fun h => lt_irrefl _ h.1

/-- **`IsLocallyHolder`, test that holds.** -/
theorem isLocallyHolder_equi : IsLocallyHolder equiRatio := isLocallyHolder_equiRatio

/-- **`IsLocallyHolder`, test that fails.** A function with a jump at `0`. -/
theorem not_isLocallyHolder_jump : ¬ IsLocallyHolder fun x => if x < 0 then 0 else 1 :=
  not_isLocallyHolder_step

/-! ## 7. Densities with one peak, and the constants of the cliff -/

/-- **`IsPeaked`, tests that hold.** -/
theorem isPeaked_tests : IsPeaked equiRatio ∧ IsPeaked fun x => 2 * (1 - x ^ 2) :=
  ⟨isPeaked_equiRatio, isPeaked_semicircle⟩

/-- **`IsPeaked`, test that fails.** A constant ratio is excluded. -/
theorem not_isPeaked_one : ¬ IsPeaked fun _ => 1 := fun h => by
  obtain ⟨x, -, hx⟩ := h.not_constant
  exact hx rfl

/-- **`HasPowerPeak`, test that holds.** -/
theorem hasPowerPeak_equi : HasPowerPeak equiRatio 2 (Real.pi / 4) := hasPowerPeak_equiRatio

/-- **`HasPowerPeak`, test that fails.** The constant has no such peak with `κ = 1`. -/
theorem not_hasPowerPeak_one : ¬ HasPowerPeak (fun _ => 1) 2 1 := fun h => by
  have h1 : Tendsto (fun x : ℝ => ((1 : ℝ) - 1) / x ^ (2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simp only [sub_self, zero_div]
    exact tendsto_const_nhds
  exact zero_ne_one (tendsto_nhds_unique h1 h)

/-- **`innerMean`, tests that hold.** For the semicircle density `G(a) = 2 - a²`. -/
theorem innerMean_values :
    innerMean (fun x => 2 * (1 - x ^ 2)) 0 = 2 ∧ innerMean (fun x => 2 * (1 - x ^ 2)) 1 = 1 := by
  constructor <;> rw [innerMean_semicircle] <;> norm_num

/-- **`innerMean`, test that fails.** -/
theorem innerMean_ne :
    innerMean (fun x => 2 * (1 - x ^ 2)) 1 ≠ innerMean (fun x => 2 * (1 - x ^ 2)) 0 := by
  rw [innerMean_values.1, innerMean_values.2]
  norm_num

/-- **`outerMean`, tests that hold.** For the semicircle density `H(b) = 1 - b²`. -/
theorem outerMean_values :
    outerMean (fun x => 2 * (1 - x ^ 2)) 0 = 1 ∧ outerMean (fun x => 2 * (1 - x ^ 2)) 1 = 0 := by
  constructor <;> rw [outerMean_semicircle (by norm_num)] <;> norm_num

/-- **`outerMean`, test that fails.** `G` and `H` differ. -/
theorem outerMean_ne :
    outerMean (fun x => 2 * (1 - x ^ 2)) 0 ≠ innerMean (fun x => 2 * (1 - x ^ 2)) 0 := by
  rw [outerMean_values.1, innerMean_values.1]
  norm_num

/-- **`sinMoment`, test that holds.** `m_2 = 1/2`. -/
theorem sinMoment_value : sinMoment 2 = 1 / 2 := sinMoment_two

/-- **`sinMoment`, test that fails.** -/
theorem sinMoment_ne : sinMoment 2 ≠ 1 := by
  rw [sinMoment_two]
  norm_num

/-- **`cliffScale`, test that holds.** For `q = 2` it is `n^{1/3} (log n)^{2/3}`. -/
theorem cliffScale_values : ∀ n : ℕ, cliffScale 2 n = equiScale n := cliffScale_two

/-- **`cliffScale`, test that fails.** At `n = 1` the logarithm makes it `0`. -/
theorem cliffScale_ne : cliffScale 2 1 ≠ 1 := by
  norm_num [cliffScale]

/-- **`cliffConst`, test that holds.** For `q = 2` and `κ = π/4` it is `(9π/128)^{1/3}`. -/
theorem cliffConst_value : cliffConst 2 (Real.pi / 4) = equiConst := cliffConst_two

/-- **`cliffConst`, test that fails.** -/
theorem cliffConst_ne : cliffConst 2 (Real.pi / 4) ≠ 1 := fun h => by
  have h1 := equiConst_pow
  rw [← cliffConst_two, h] at h1
  linarith [Real.pi_lt_four]

/-- **`equiScale`, test that holds.** -/
theorem equiScale_one : equiScale 1 = 0 := by
  norm_num [equiScale]

/-- **`equiScale`, test that fails.** It is not bounded. -/
theorem equiScale_not_bounded : ¬ ∃ K : ℝ, ∀ n : ℕ, equiScale n ≤ K := fun ⟨K, hK⟩ => by
  obtain ⟨n, hn⟩ := (tendsto_equiScale.eventually_gt_atTop K).exists
  exact absurd (hK n) (not_le.2 hn)

/-- **`equiConst`, test that holds.** -/
theorem equiConst_cube : equiConst ^ 3 = 9 * Real.pi / 128 := equiConst_pow

/-- **`equiConst`, test that fails.** -/
theorem equiConst_ne : equiConst ≠ 1 := fun h => by
  have h1 := equiConst_pow
  rw [h] at h1
  linarith [Real.pi_lt_four]

end ExponentialWindow.Sanity
