/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.ArcsinePotential
public import ExponentialWindowDoubleDescentPolynomialRegression.Weights

/-!
# The Jacobi weights, the pseudoinverse, the fit and the noise

The theorems that say that the definitions of the weight, the orthonormal polynomials, the
pseudoinverse and the fit describe the intended objects, and the decomposition of the mean squared
error into bias and variance.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-! ## The Jacobi weights -/

/-- The factor `(1-x)^α (1+x)^β` without the normalization. -/
def jac (α β x : ℝ) : ℝ := (1 - x) ^ α * (1 + x) ^ β

theorem jacobi_eq (α β x : ℝ) : jacobi α β x = jac α β x / ∫ t in (-1 : ℝ)..1, jac α β t := rfl

theorem jac_pos {α β x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : 0 < jac α β x :=
  mul_pos (Real.rpow_pos_of_pos (by linarith [hx.2]) _)
    (Real.rpow_pos_of_pos (by linarith [hx.1]) _)

theorem continuousOn_jac (α β : ℝ) : ContinuousOn (jac α β) (Set.Ioo (-1) 1) := by
  refine ContinuousOn.mul ?_ ?_
  · exact ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl (by linarith [hx.2])
  · exact ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl (by linarith [hx.1])

/-- For exponents at least `-1/2` the Jacobi factor is at most a constant times `η`. -/
theorem jac_le {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    jac α β x ≤ 2 ^ (α + 1 / 2) * 2 ^ (β + 1 / 2) * Real.pi * arcsine x := by
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have h2 : 0 < 1 + x := by linarith [hx.1]
  have e : √(1 - x ^ 2) = (1 - x) ^ (1 / 2 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow h1.le h2.le, ← Real.sqrt_eq_rpow]
    congr 1; ring
  have e1 : (1 - x) ^ α = (1 - x) ^ (α + 1 / 2) / (1 - x) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_sub h1]; congr 1; ring
  have e2 : (1 + x) ^ β = (1 + x) ^ (β + 1 / 2) / (1 + x) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_sub h2]; congr 1; ring
  have p1 := Real.rpow_pos_of_pos h1 (1 / 2 : ℝ)
  have p2 := Real.rpow_pos_of_pos h2 (1 / 2 : ℝ)
  have b1 : (1 - x) ^ (α + 1 / 2) ≤ 2 ^ (α + 1 / 2) :=
    Real.rpow_le_rpow h1.le (by linarith [hx.1]) (by linarith)
  have b2 : (1 + x) ^ (β + 1 / 2) ≤ 2 ^ (β + 1 / 2) :=
    Real.rpow_le_rpow h2.le (by linarith [hx.2]) (by linarith)
  rw [jac, e1, e2, arcsine, e, div_mul_div_comm]
  rw [show 2 ^ (α + 1 / 2) * 2 ^ (β + 1 / 2) * Real.pi *
      (1 / (Real.pi * ((1 - x) ^ (1 / 2 : ℝ) * (1 + x) ^ (1 / 2 : ℝ)))) =
      2 ^ (α + 1 / 2) * 2 ^ (β + 1 / 2) / ((1 - x) ^ (1 / 2 : ℝ) * (1 + x) ^ (1 / 2 : ℝ)) by
    have := Real.pi_pos
    field_simp]
  gcongr

theorem intervalIntegrable_jac {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) :
    IntervalIntegrable (jac α β) volume (-1) 1 := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have h := (intervalIntegrable_arcsine.const_mul
    (2 ^ (α + 1 / 2) * 2 ^ (β + 1 / 2) * Real.pi))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle] at h ⊢
  refine h.mono' ((continuousOn_jac α β).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_of_nonneg (jac_pos hx).le]
  exact jac_le hα hβ hx

theorem integral_jac_pos {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) :
    0 < ∫ t in (-1 : ℝ)..1, jac α β t :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_jac hα hβ)
    (fun _ hx => jac_pos hx) (by norm_num)

theorem isWeight_jacobi {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) :
    IsWeight (jacobi α β) := by
  refine ⟨(intervalIntegrable_jac hα hβ).div_const _, ?_⟩
  simp only [jacobi_eq]
  rw [intervalIntegral.integral_div, div_self (integral_jac_pos hα hβ).ne']

theorem jacobi_pos {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : 0 < jacobi α β x :=
  div_pos (jac_pos hx) (integral_jac_pos hα hβ)

theorem isPositive_jacobi {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) :
    IsPositive (jacobi α β) :=
  (ae_restrict_mem measurableSet_Ioo).mono fun _ hx => jacobi_pos hα hβ hx

theorem jacobi_neg_half {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    jacobi (-1 / 2) (-1 / 2) x = arcsine x := by
  have h : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, jac (-1 / 2) (-1 / 2) t = Real.pi * arcsine t := by
    intro t ht
    have h1 : 0 < 1 - t := by linarith [ht.2]
    have h2 : 0 < 1 + t := by linarith [ht.1]
    rw [jac, ← Real.mul_rpow h1.le h2.le, neg_div, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, arcsine, show (1 - t) * (1 + t) = 1 - t ^ 2 by ring]
    have := Real.pi_pos
    have := sqrt_pos_of_mem ht
    field_simp
  have hi : ∫ t in (-1 : ℝ)..1, jac (-1 / 2) (-1 / 2) t = Real.pi := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo h, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const_mul,
      integral_arcsine, mul_one]
  rw [jacobi_eq, hi, h x hx]
  have := Real.pi_pos
  field_simp

theorem jacobi_zero_zero (x : ℝ) : jacobi 0 0 x = 1 / 2 := by
  simp [jacobi]
  norm_num

/-- **The Jacobi weights.** For `α, β ≥ -1/2` the weight `w` is a positive constant times
`(1-x)^α (1+x)^β`, it is integrable on `(-1, 1)`, and its integral is `1`. On `(-1, 1)` it is the
Chebyshev weight `η` for `α = β = -1/2` and the Legendre weight `1/2` for `α = β = 0`. -/
theorem jacobi_spec :
    (∀ α β : ℝ, -1 / 2 ≤ α → -1 / 2 ≤ β →
      (∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, jacobi α β x = c * (1 - x) ^ α * (1 + x) ^ β) ∧
        IntervalIntegrable (jacobi α β) volume (-1) 1 ∧
        ∫ x in (-1 : ℝ)..1, jacobi α β x = 1) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, jacobi (-1 / 2) (-1 / 2) x = arcsine x) ∧
      ∀ x : ℝ, jacobi 0 0 x = 1 / 2 := by
  refine ⟨fun α β hα hβ => ⟨⟨1 / ∫ t in (-1 : ℝ)..1, jac α β t,
    one_div_pos.2 (integral_jac_pos hα hβ), fun x => ?_⟩, (isWeight_jacobi hα hβ).integrable,
    (isWeight_jacobi hα hβ).integral_eq_one⟩, fun x hx => jacobi_neg_half hx, jacobi_zero_zero⟩
  rw [jacobi_eq, jac]
  ring

/-- **The orthonormal polynomials.** For a Jacobi weight with exponents at least `-1/2` there is
exactly one sequence of orthonormal polynomials with positive leading coefficients. Any other
sequence with `IsOrthonormal` differs from it in signs only, and it gives the same variance and the
same fit at all nodes, and so the same squared error and the same bias. -/
theorem orthonormal_polynomials (α β : ℝ) (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) :
    (∃! φ : ℕ → ℝ[X], IsOrthonormal (jacobi α β) φ ∧ ∀ k, 0 < (φ k).leadingCoeff) ∧
      ∀ φ ψ : ℕ → ℝ[X], IsOrthonormal (jacobi α β) φ → IsOrthonormal (jacobi α β) ψ →
        (∀ k, ψ k = φ k ∨ ψ k = -φ k) ∧
          ∀ (n p : ℕ) (x : Fin n → ℝ), variance ψ x p = variance φ x p ∧
            ∀ y : Fin n → ℝ, fit ψ x p y = fit φ x p y := by
  have hw := isWeight_jacobi hα hβ
  obtain ⟨φ₀, h₀⟩ := exists_isOrthonormal hw (isPositive_jacobi hα hβ)
  refine ⟨?_, fun φ ψ hφ hψ => ⟨phi_eq_or_neg hw hφ hψ, variance_fit_congr hw hφ hψ⟩⟩
  have hne : ∀ k, φ₀ k ≠ 0 := fun k h => by
    have := h₀.1 k
    rw [h, degree_zero] at this
    exact absurd this (by simp)
  have hs : ∀ k, ∃ s : ℝ, s * s = 1 ∧ 0 < s * (φ₀ k).leadingCoeff := fun k => by
    rcases (leadingCoeff_ne_zero.2 (hne k)).lt_or_gt with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  choose s hs1 hs2 using hs
  have hs0 : ∀ k, s k ≠ 0 := fun k h => by simpa [h] using hs1 k
  refine ⟨fun k => C (s k) * φ₀ k, ⟨⟨fun k => ?_, fun j k => ?_⟩, fun k => ?_⟩, ?_⟩
  · rw [degree_C_mul (hs0 k), h₀.1]
  · have h := h₀.2 j k
    have : ∫ x in (-1 : ℝ)..1, (C (s j) * φ₀ j).eval x * (C (s k) * φ₀ k).eval x *
        jacobi α β x = s j * s k * ∫ x in (-1 : ℝ)..1, (φ₀ j).eval x * (φ₀ k).eval x *
          jacobi α β x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [eval_mul, eval_C]
      ring
    rw [this, h]
    split_ifs with hjk
    · subst hjk
      rw [hs1, one_mul]
    · rw [mul_zero]
  · rw [leadingCoeff_mul, leadingCoeff_C]
    exact hs2 k
  · rintro ψ ⟨hψ, hψ1⟩
    have hφ1 : IsOrthonormal (jacobi α β) ψ := hψ
    ext1 k
    rcases phi_eq_or_neg hw h₀ hφ1 k with h | h
    · have h1 := hψ1 k
      have h2 := hs2 k
      rw [h] at h1
      have : s k = 1 := by
        rcases mul_self_eq_one_iff.1 (hs1 k) with h3 | h3
        · exact h3
        · rw [h3] at h2; linarith
      rw [h, this, C_1, one_mul]
    · have h1 := hψ1 k
      have h2 := hs2 k
      rw [h, leadingCoeff_neg] at h1
      have : s k = -1 := by
        rcases mul_self_eq_one_iff.1 (hs1 k) with h3 | h3
        · rw [h3] at h2; linarith
        · exact h3
      rw [h, this, C_neg, C_1, neg_one_mul]

/-- **The pseudoinverse.** Let `φ` be orthonormal for a Jacobi weight with exponents at least
`-1/2`, and let `x_0, ..., x_{n-1}` be distinct. The matrix `pinv A` of the design matrix `A`
satisfies the four Penrose identities, and it is the only matrix that does. So it is the
Moore-Penrose pseudoinverse of `A`. -/
theorem pinv_spec (α β : ℝ) (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) (φ : ℕ → ℝ[X])
    (hφ : IsOrthonormal (jacobi α β) φ) (n p : ℕ) (x : Fin n → ℝ) (hx : Function.Injective x) :
    (design φ x p * pinv (design φ x p) * design φ x p = design φ x p ∧
        pinv (design φ x p) * design φ x p * pinv (design φ x p) = pinv (design φ x p) ∧
        (design φ x p * pinv (design φ x p))ᵀ = design φ x p * pinv (design φ x p) ∧
        (pinv (design φ x p) * design φ x p)ᵀ = pinv (design φ x p) * design φ x p) ∧
      ∀ G : Matrix (Fin p) (Fin n) ℝ, design φ x p * G * design φ x p = design φ x p →
        G * design φ x p * G = G → (design φ x p * G)ᵀ = design φ x p * G →
        (G * design φ x p)ᵀ = G * design φ x p → G = pinv (design φ x p) := by
  exact pinv_penrose (isWeight_jacobi hα hβ) hφ n p x hx

/-- **The fit.** Let `φ` be orthonormal for a Jacobi weight `w` with exponents at least `-1/2`, let
`x_0, ..., x_{n-1}` be distinct and let `y` be real data. For a polynomial `∑_{k<p} c_k φ_k` the
squared norm in `L²(w)` is `∑ c_k²`. The fit has degree less than `p`. If `p ≤ n`, it is the only
polynomial of degree less than `p` with the least sum of squared residuals. If `p ≥ n`, it takes the
value `y_i` at each node `x_i`, and it is the only such polynomial of degree less than `p` with the
least `L²(w)` norm, that is with the smallest coefficient norm. -/
theorem fit_spec (α β : ℝ) (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) (φ : ℕ → ℝ[X])
    (hφ : IsOrthonormal (jacobi α β) φ) (n p : ℕ) (x : Fin n → ℝ) (hx : Function.Injective x)
    (y : Fin n → ℝ) :
    (∀ c : Fin p → ℝ,
        ∫ t in (-1 : ℝ)..1, (∑ k : Fin p, C (c k) * φ k).eval t ^ 2 * jacobi α β t =
          ∑ k, c k ^ 2) ∧
      (fit φ x p y).degree < p ∧
      (p ≤ n → ∀ g : ℝ[X], g.degree < p → g ≠ fit φ x p y →
        ∑ i, ((fit φ x p y).eval (x i) - y i) ^ 2 < ∑ i, (g.eval (x i) - y i) ^ 2) ∧
      (n ≤ p → (∀ i, (fit φ x p y).eval (x i) = y i) ∧
        ∀ g : ℝ[X], g.degree < p → (∀ i, g.eval (x i) = y i) → g ≠ fit φ x p y →
          ∫ t in (-1 : ℝ)..1, (fit φ x p y).eval t ^ 2 * jacobi α β t <
            ∫ t in (-1 : ℝ)..1, g.eval t ^ 2 * jacobi α β t) := by
  exact fit_properties (isWeight_jacobi hα hβ) hφ n p x hx y

/-- **Bias and variance.** Let `φ` be orthonormal for a Jacobi weight with exponents at least
`-1/2`, let `x_0, ..., x_{n-1}` be distinct, let `f` be a real polynomial, and let the noise `ε`
have mean `0` and covariance `σ² I`. The mean of the fit at every real `t` is the value at `t` of
the fit to the data `f(x_i)`. The squared error is integrable, and its mean is
`B(n,p;f) + σ² V(n,p)`. -/
theorem risk_decomposition.{u} (α β : ℝ) (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) (φ : ℕ → ℝ[X])
    (hφ : IsOrthonormal (jacobi α β) φ) (n p : ℕ) (x : Fin n → ℝ) (hx : Function.Injective x)
    (f : ℝ[X]) (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (hP : IsProbabilityMeasure P)
    (σ : ℝ) (ε : Fin n → Ω → ℝ) (hε : IsNoise P σ ε) :
    (∀ t : ℝ, ∫ ω, (fit φ x p fun i => f.eval (x i) + ε i ω).eval t ∂P =
        (fit φ x p fun i => f.eval (x i)).eval t) ∧
      Integrable (fun ω => squaredError (jacobi α β) φ x p f fun i => ε i ω) P ∧
      ∫ ω, squaredError (jacobi α β) φ x p f (fun i => ε i ω) ∂P =
        bias (jacobi α β) φ x p f + σ ^ 2 * variance φ x p := by
  exact risk_decomposition_of _ (isWeight_jacobi hα hβ) φ hφ n p x hx f Ω mΩ P hP σ ε hε

end ExponentialWindow
