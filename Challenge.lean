/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Covariance

/-!
# The exponential window of double descent in polynomial regression, and the place of its cliff

A polynomial with `p` coefficients is fitted to noisy values of a polynomial `f` at `n` nodes in
`[-1, 1]`. The nodes are the exact quantiles of a density `ρ = r η`, where `η` is the arcsine
density and `r` is continuous on `[-1, 1]` and positive on `(-1, 1)`. The basis is orthonormal in
`L²(w)` for a Jacobi weight `w` with exponents at least `-1/2`, and the coefficient vector is
`A⁺ y`.

`exponential_window_and_cliff` is the main theorem: for `p = ⌊γ n⌋` with a fixed `γ > 0` the variance
grows exponentially exactly if `min r < γ < max r`, and for equispaced nodes its cliff near `p = π n/2`
lies below `π n/2` at the distance `((9π/128)^{1/3} + o(1)) n^{1/3} (log n)^{2/3}`. That is, along
`p = ⌊π n/2 - C n^{1/3} (log n)^{2/3}⌋` with a fixed real `C` the variance stays bounded if
`C < (9π/128)^{1/3}` and tends to infinity if `C > (9π/128)^{1/3}`. The theorems of Section 8 are
the parts (0) to (6) in full. Those of Section 9 say that the definitions describe the intended
objects.

The proofs in this file are placeholders.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-! ## 1. Node densities and nodes -/

/-- The arcsine density `η(x) = 1/(π √(1-x²))` on `(-1, 1)`. -/
def arcsine (x : ℝ) : ℝ := 1 / (Real.pi * √(1 - x ^ 2))

/-- The node density `ρ = r η` with the ratio `r` to the arcsine density. -/
def rho (r : ℝ → ℝ) (x : ℝ) : ℝ := r x * arcsine x

/-- `ρ = r η` is a design density: `r` is continuous on `[-1, 1]` and positive on `(-1, 1)`, and
`∫_{-1}^{1} ρ dx = 1`. The ratio `r` may vanish at `1` or `-1`. -/
structure IsDesign (r : ℝ → ℝ) : Prop where
  /-- `r` is continuous on `[-1, 1]`. -/
  continuousOn : ContinuousOn r (Set.Icc (-1) 1)
  /-- `r > 0` on the open interval. -/
  pos : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < r x
  /-- `ρ` has the mass `1`. -/
  mass : ∫ x in (-1 : ℝ)..1, rho r x = 1

/-- `γ₋`, the minimum of `r` on `[-1, 1]`. It is attained for a design density (`ratio_bounds`). -/
def ratioMin (r : ℝ → ℝ) : ℝ := sInf (r '' Set.Icc (-1) 1)

/-- `γ₊`, the maximum of `r` on `[-1, 1]`. It is attained for a design density (`ratio_bounds`). -/
def ratioMax (r : ℝ → ℝ) : ℝ := sSup (r '' Set.Icc (-1) 1)

/-- The level of the node `i` out of `n`: `i/(n-1)` under the closed rule (`closed = true`) and
`(i + 1/2)/n` under the open rule (`closed = false`). -/
def level (closed : Bool) (n i : ℕ) : ℝ :=
  if closed = true then (i : ℝ) / ((n : ℝ) - 1) else ((i : ℝ) + 1 / 2) / n

/-- `x_0, ..., x_{n-1}` are the exact quantile nodes of `ρ = r η` under one of the two rules: `x_i`
lies in `[-1, 1]` and `∫_{-1}^{x_i} ρ dt` is the level of `i`. For a design density and `n ≥ 2`
these nodes exist, are unique and increase with `i` (`nodes_spec`). -/
def IsNodes (r : ℝ → ℝ) (closed : Bool) (n : ℕ) (x : Fin n → ℝ) : Prop :=
  ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1 ∧ ∫ t in (-1 : ℝ)..x i, rho r t = level closed n i

/-- The equispaced nodes `-1 + 2 i/(n-1)`, for `n ≥ 2`. -/
def equispaced (n : ℕ) (i : Fin n) : ℝ := -1 + 2 * (i : ℝ) / ((n : ℝ) - 1)

/-- The ratio `r(x) = (π/2) √(1-x²)` of the constant density `1/2` to the arcsine density. -/
def equiRatio (x : ℝ) : ℝ := Real.pi / 2 * √(1 - x ^ 2)

/-! ## 2. Error weights and orthonormal polynomials -/

/-- The Jacobi weight `w(x) = c (1-x)^α (1+x)^β` with `c = 1/∫_{-1}^{1} (1-t)^α (1+t)^β dt`, so that
`∫_{-1}^{1} w dx = 1`. It is used for `α, β ≥ -1/2` and on `(-1, 1)` only. -/
def jacobi (α β x : ℝ) : ℝ :=
  (1 - x) ^ α * (1 + x) ^ β / ∫ t in (-1 : ℝ)..1, (1 - t) ^ α * (1 + t) ^ β

/-- `φ 0, φ 1, ...` are orthonormal polynomials for `w`: `φ k` has degree `k`, and
`∫_{-1}^{1} φ_j φ_k w dx` is `1` if `j = k` and `0` if `j ≠ k`. The leading coefficients may have
any signs. The text takes the only choice with positive ones (`orthonormal_polynomials`). -/
def IsOrthonormal (w : ℝ → ℝ) (φ : ℕ → ℝ[X]) : Prop :=
  (∀ k, (φ k).degree = k) ∧
    ∀ j k, ∫ x in (-1 : ℝ)..1, (φ j).eval x * (φ k).eval x * w x = if j = k then 1 else 0

/-! ## 3. The regression -/

/-- The `n × p` matrix `A` with the entries `φ_k(x_i)`, `0 ≤ i ≤ n - 1`, `0 ≤ k ≤ p - 1`. -/
def design (φ : ℕ → ℝ[X]) {n : ℕ} (x : Fin n → ℝ) (p : ℕ) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i k => (φ k).eval (x i)

/-- The Moore-Penrose pseudoinverse of a real `n × p` matrix of full rank: `(Aᵀ A)⁻¹ Aᵀ` if `p ≤ n`
and `Aᵀ (A Aᵀ)⁻¹` if `p > n`. It is used for `design φ x p`, which has full rank if each
`φ_k` has degree `k` and the nodes are distinct. If `φ` is also orthonormal for a Jacobi weight with
exponents at least `-1/2`, it is the only matrix with the four Penrose identities (`pinv_spec`). -/
def pinv {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin p) (Fin n) ℝ :=
  if p ≤ n then (Aᵀ * A)⁻¹ * Aᵀ else Aᵀ * (A * Aᵀ)⁻¹

/-- The variance `V(n,p) = ‖A⁺‖_F²` at the nodes `x`: the sum of the squares of all entries of
`A⁺`. -/
def variance (φ : ℕ → ℝ[X]) {n : ℕ} (x : Fin n → ℝ) (p : ℕ) : ℝ :=
  ∑ k : Fin p, ∑ i : Fin n, pinv (design φ x p) k i ^ 2

/-- The fit `∑_{k<p} c_k φ_k` with `c = A⁺ y` to the data `y`: least squares for `p ≤ n` and the
interpolant with the smallest coefficient norm for `p ≥ n` (`fit_spec`). -/
def fit (φ : ℕ → ℝ[X]) {n : ℕ} (x : Fin n → ℝ) (p : ℕ) (y : Fin n → ℝ) : ℝ[X] :=
  ∑ k : Fin p, C ((pinv (design φ x p) *ᵥ y) k) * φ k

/-- The squared error `‖f - f̂‖²` in `L²(w)` of the fit `f̂` to the data `y_i = f(x_i) + e_i`. -/
def squaredError (w : ℝ → ℝ) (φ : ℕ → ℝ[X]) {n : ℕ} (x : Fin n → ℝ) (p : ℕ) (f : ℝ[X])
    (e : Fin n → ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, (f.eval t - (fit φ x p fun i => f.eval (x i) + e i).eval t) ^ 2 * w t

/-- The bias `B(n,p;f) = ‖f - E f̂‖²` in `L²(w)`. The mean fit `E f̂` is the fit to the values
`f(x_i)` without noise (`risk_decomposition`), so this is the squared error for the noise values
`0`. -/
def bias (w : ℝ → ℝ) (φ : ℕ → ℝ[X]) {n : ℕ} (x : Fin n → ℝ) (p : ℕ) (f : ℝ[X]) : ℝ :=
  squaredError w φ x p f 0

/-- The noise `ε_0, ..., ε_{n-1}` for a measure `P` on `Ω`: square integrable real functions with
mean `0` and covariance matrix `σ² I`. That `P` is a probability measure is not part of this
structure. It is a separate hypothesis in `exponential_window_and_cliff` and in
`risk_decomposition`. -/
structure IsNoise.{u} {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (σ : ℝ) {n : ℕ}
    (ε : Fin n → Ω → ℝ) : Prop where
  /-- Each `ε_i` is square integrable. -/
  memLp : ∀ i, MemLp (ε i) 2 P
  /-- `E ε_i = 0`. -/
  mean_zero : ∀ i, ∫ ω, ε i ω ∂P = 0
  /-- `Cov(ε_i, ε_j)` is `σ²` if `i = j` and `0` if `i ≠ j`. -/
  covariance_eq : ∀ i j, cov[ε i, ε j; P] = if i = j then σ ^ 2 else 0

/-! ## 4. Extremal densities and the rate -/

/-- The logarithmic potential `U^h(x) = ∫_{-1}^{1} log|x-t| h(t) dt`. -/
def potential (h : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (-1 : ℝ)..1, Real.log |x - t| * h t

/-- `h` is an extremal density for the ratio `γ`: it is integrable on `(-1, 1)`, bounded there by a
constant times `η`, has mass `γ`, and

* if `γ > 1`, then `h ≥ ρ`, and `U^h` takes its maximum over `[-1, 1]` at almost every point where
  `h > ρ`;
* if `γ < 1`, then `0 ≤ h ≤ ρ`, and `U^h` takes its minimum over `[-1, 1]` at almost every point
  where `h < ρ`;
* if `γ = 1`, then `h = ρ`.

All relations between densities hold almost everywhere on `(-1, 1)`. -/
structure IsExtremal (r : ℝ → ℝ) (γ : ℝ) (h : ℝ → ℝ) : Prop where
  /-- `h` is integrable on `(-1, 1)`. -/
  integrable : IntervalIntegrable h volume (-1) 1
  /-- `|h| ≤ C η` for some real `C`. -/
  bounded : ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), |h x| ≤ C * arcsine x
  /-- `∫ h = γ`. -/
  mass : ∫ x in (-1 : ℝ)..1, h x = γ
  /-- The two conditions for `γ > 1`. -/
  above : 1 < γ → (∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), rho r x ≤ h x) ∧
    ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), rho r x < h x →
      ∀ y ∈ Set.Icc (-1 : ℝ) 1, potential h y ≤ potential h x
  /-- The two conditions for `γ < 1`. -/
  below : γ < 1 → (∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), 0 ≤ h x ∧ h x ≤ rho r x) ∧
    ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), h x < rho r x →
      ∀ y ∈ Set.Icc (-1 : ℝ) 1, potential h x ≤ potential h y
  /-- The condition for `γ = 1`. -/
  at_one : γ = 1 → ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), h x = rho r x

/-- The extremal density `h_γ`, chosen among the functions with `IsExtremal r γ`. For a design
density and `γ > 0` such a function exists and is unique up to null sets (`extremal_densities`). -/
def density (r : ℝ → ℝ) (γ : ℝ) : ℝ → ℝ := Classical.epsilon (IsExtremal r γ)

/-- The rate `Λ(γ) = 2 (max U^{h_γ} - min U^{h_γ})`, with the maximum and the minimum over
`[-1, 1]`. -/
def rate (r : ℝ → ℝ) (γ : ℝ) : ℝ :=
  2 * (sSup (potential (density r γ) '' Set.Icc (-1) 1) -
    sInf (potential (density r γ) '' Set.Icc (-1) 1))

/-- The ratio `r* = (c₀ - r)/(c₀ - 1)` of the dual density `ρ* = (c₀ η - ρ)/(c₀ - 1)`. -/
def dualRatio (c₀ : ℝ) (r : ℝ → ℝ) (x : ℝ) : ℝ := (c₀ - r x) / (c₀ - 1)

/-! ## 5. The limits of variance and bias -/

/-- The function `v(m) = 1/k + (m - k) (1/(k+1) - 1/k)` with `k = ⌊m⌋`, for real `m ≥ 1`. It is
`1/m` at the integers `m ≥ 1` and linear between consecutive integers (`invInterp_spec`). -/
def invInterp (m : ℝ) : ℝ :=
  1 / (⌊m⌋ : ℝ) + (m - ⌊m⌋) * (1 / ((⌊m⌋ : ℝ) + 1) - 1 / (⌊m⌋ : ℝ))

/-- The integral `∫_{-1}^{1} v(γ/r(x)) w(x) dx`, for `γ ≥ γ₊`. -/
def varLimit (r w : ℝ → ℝ) (γ : ℝ) : ℝ := ∫ x in (-1 : ℝ)..1, invInterp (γ / r x) * w x

/-- The integral `∫_{-1}^{1} f(x)² (1 - 1/(1 + 2 ⌊h(x)/(2 ρ(x))⌋)) w(x) dx`. With `h = h_γ` it is
`B_γ(f)`. -/
def biasLimit (r w h : ℝ → ℝ) (f : ℝ[X]) : ℝ :=
  ∫ x in (-1 : ℝ)..1, f.eval x ^ 2 * (1 - 1 / (1 + 2 * (⌊h x / (2 * rho r x)⌋ : ℝ))) * w x

/-- For a family `h` of densities, the set of the real `γ > 1` for which `h_γ(x)/(2 ρ(x))` is an
integer on a set of `x ∈ (-1, 1)` of positive measure. With `h = density r` it is the set `𝓔` of
exceptional ratios. -/
def exceptional (r : ℝ → ℝ) (h : ℝ → ℝ → ℝ) : Set ℝ :=
  {γ | 1 < γ ∧
    0 < volume {x : ℝ | x ∈ Set.Ioo (-1 : ℝ) 1 ∧ ∃ k : ℤ, h γ x / (2 * rho r x) = k}}

/-- `r` is locally Hölder continuous on `(-1, 1)`: on every compact interval `[a, b]` in `(-1, 1)`
there are real `C` and `s > 0` with `|r(x) - r(y)| ≤ C |x-y|^s`. -/
def IsLocallyHolder (r : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, -1 < a → a ≤ b → b < 1 → ∃ C s : ℝ, 0 < s ∧
    ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |r x - r y| ≤ C * |x - y| ^ s

/-! ## 6. Densities with one peak at the centre -/

/-- `r` is even on `[-1, 1]`, nonincreasing on `[0, 1]` and not constant on `[-1, 1]`. -/
structure IsPeaked (r : ℝ → ℝ) : Prop where
  /-- `r(-x) = r(x)`. -/
  even : ∀ x ∈ Set.Icc (-1 : ℝ) 1, r (-x) = r x
  /-- `r` is nonincreasing on `[0, 1]`. -/
  antitoneOn : AntitoneOn r (Set.Icc 0 1)
  /-- `r` is not constant. -/
  not_constant : ∃ x ∈ Set.Icc (-1 : ℝ) 1, r x ≠ r 0

/-- `(r(0) - r(x))/x^q → κ` as `x` decreases to `0`. -/
def HasPowerPeak (r : ℝ → ℝ) (q κ : ℝ) : Prop :=
  Tendsto (fun x : ℝ => (r 0 - r x) / x ^ q) (𝓝[>] 0) (𝓝 κ)

/-- `G(a) = (2/π) ∫_0^{π/2} r(a sin s) ds`, for `0 ≤ a ≤ 1`. -/
def innerMean (r : ℝ → ℝ) (a : ℝ) : ℝ :=
  2 / Real.pi * ∫ s in (0 : ℝ)..(Real.pi / 2), r (a * Real.sin s)

/-- `H(b) = (2/π) ∫_0^{π/2} r(√(b² + (1-b²) sin² s)) ds`, for `0 ≤ b ≤ 1`. -/
def outerMean (r : ℝ → ℝ) (b : ℝ) : ℝ :=
  2 / Real.pi * ∫ s in (0 : ℝ)..(Real.pi / 2), r √(b ^ 2 + (1 - b ^ 2) * Real.sin s ^ 2)

/-- `m_q = (2/π) ∫_0^{π/2} sin^q s ds`, for `q > 0`. -/
def sinMoment (q : ℝ) : ℝ := 2 / Real.pi * ∫ s in (0 : ℝ)..(Real.pi / 2), Real.sin s ^ q

/-- The scale `W_n = n^{1/(q+1)} (log n)^{q/(q+1)}` of the cliff. -/
def cliffScale (q : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (1 / (q + 1)) * Real.log n ^ (q / (q + 1))

/-- The constant `C_* = ((q+1)/(2q))^{q/(q+1)} (κ m_q)^{1/(q+1)}` of the cliff. -/
def cliffConst (q κ : ℝ) : ℝ :=
  ((q + 1) / (2 * q)) ^ (q / (q + 1)) * (κ * sinMoment q) ^ (1 / (q + 1))

/-- The scale `W_n = n^{1/3} (log n)^{2/3}` of the cliff for equispaced nodes. -/
def equiScale (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 3 : ℝ) * Real.log n ^ (2 / 3 : ℝ)

/-- The constant `C_* = (9π/128)^{1/3}` of the cliff for equispaced nodes. -/
def equiConst : ℝ := (9 * Real.pi / 128) ^ (1 / 3 : ℝ)

/-! ## 7. The window and the cliff -/

/-- **The exponential window of double descent and the sharp place of its cliff.**

A polynomial with `p` coefficients is fitted to `n` noisy values. For `p > n` the fit is the
interpolant with the smallest coefficient norm. The basis is orthonormal for a Jacobi weight with
both exponents at least `-1/2`, and the error is measured in the same weight.

1. At distinct nodes, for data that are the values of a real polynomial `f` plus noise with mean `0`
   and covariance `σ² I`, the mean squared error is `B(n,p;f) + σ² V(n,p)`. So the noise error is
   `σ² V(n,p)`. The items below are about `V(n,p)`, the noise error for `σ² = 1`.
2. For every design density `ρ = r η`, at its exact quantile nodes under either rule, and for every
   fixed `γ > 0`, `(1/n) log V(n, ⌊γ n⌋) → Λ(γ)`. Here `Λ(γ) ≥ 0`, and `Λ(γ) > 0` exactly if
   `min r < γ < max r`.
3. At equispaced nodes the same limit is positive exactly for `0 < γ < π/2`, among all `γ > 0`.
4. The cliff at equispaced nodes. Let `p_n ≥ n` for all large `n`, `p_n/n → π/2` and
   `(π n/2 - p_n)/W_n → T` with a real `T`, where `W_n = n^{1/3} (log n)^{2/3}`, and let
   `C_* = (9π/128)^{1/3}`. If `T < C_*`, then `V(n, p_n)` has a limit less than `1`. If `T > C_*`,
   then `V(n, p_n) → ∞`.
5. If `C > C_*` and `n ≤ p_n ≤ π n/2 - C W_n` for all large `n`, then `V(n, p_n) → ∞`.
6. If `C < C_*`, there is a `b < 1` such that `V(n, p_n) ≤ b` for all large `n`, whenever
   `p_n ≥ π n/2 - C W_n` for all large `n`.
7. If `C < C_*`, then along `p_n = ⌊π n/2 - C W_n⌋` the variance `V(n, p_n)` has a limit less than
   `1`, so it stays bounded. -/
theorem exponential_window_and_cliff.{u} (α β : ℝ) (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β)
    (φ : ℕ → ℝ[X]) (hφ : IsOrthonormal (jacobi α β) φ) :
    (∀ (Ω : Type u) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (n p : ℕ) (x : Fin n → ℝ) (σ : ℝ) (ε : Fin n → Ω → ℝ) (f : ℝ[X]),
        Function.Injective x → IsNoise P σ ε →
        ∫ ω, squaredError (jacobi α β) φ x p f (fun i => ε i ω) ∂P =
          bias (jacobi α β) φ x p f + σ ^ 2 * variance φ x p) ∧
      (∀ (r : ℝ → ℝ) (closed : Bool) (x : ∀ n : ℕ, Fin n → ℝ), IsDesign r →
        (∀ n, 2 ≤ n → IsNodes r closed n (x n)) → ∀ γ : ℝ, 0 < γ →
          Tendsto (fun n : ℕ => Real.log (variance φ (x n) ⌊γ * n⌋₊) / n) atTop (𝓝 (rate r γ)) ∧
            0 ≤ rate r γ ∧ (0 < rate r γ ↔ ratioMin r < γ ∧ γ < ratioMax r)) ∧
      (∀ γ : ℝ, 0 < γ →
        Tendsto (fun n : ℕ => Real.log (variance φ (equispaced n) ⌊γ * n⌋₊) / n) atTop
            (𝓝 (rate equiRatio γ)) ∧
          0 ≤ rate equiRatio γ ∧ (0 < rate equiRatio γ ↔ γ < Real.pi / 2)) ∧
      (∀ (p : ℕ → ℕ) (T : ℝ), (∀ᶠ n in atTop, n ≤ p n) →
        Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 (Real.pi / 2)) →
        Tendsto (fun n : ℕ => (Real.pi / 2 * n - p n) / equiScale n) atTop (𝓝 T) →
          (T < equiConst → ∃ V₀ : ℝ, V₀ < 1 ∧
            Tendsto (fun n : ℕ => variance φ (equispaced n) (p n)) atTop (𝓝 V₀)) ∧
          (equiConst < T →
            Tendsto (fun n : ℕ => variance φ (equispaced n) (p n)) atTop atTop)) ∧
      (∀ C : ℝ, equiConst < C → ∀ p : ℕ → ℕ,
        (∀ᶠ n in atTop, n ≤ p n ∧ (p n : ℝ) ≤ Real.pi / 2 * n - C * equiScale n) →
          Tendsto (fun n : ℕ => variance φ (equispaced n) (p n)) atTop atTop) ∧
      (∀ C : ℝ, C < equiConst → ∃ b : ℝ, b < 1 ∧ ∀ p : ℕ → ℕ,
        (∀ᶠ n in atTop, Real.pi / 2 * n - C * equiScale n ≤ (p n : ℝ)) →
          ∀ᶠ n in atTop, variance φ (equispaced n) (p n) ≤ b) ∧
      ∀ C : ℝ, C < equiConst → ∃ V₀ : ℝ, V₀ < 1 ∧
        Tendsto (fun n : ℕ =>
            variance φ (equispaced n) ⌊Real.pi / 2 * n - C * equiScale n⌋₊) atTop (𝓝 V₀) := by
  sorry

/-! ## 8. The parts of the theorem -/

/-- **Part (0), the extremal densities.** Let `ρ = r η` be a design density. For every `γ > 0` there
is an extremal density, any two agree almost everywhere on `(-1, 1)`, and `h_γ = density r γ` is
one. If `0 < γ < γ'`, then `h_γ ≤ h_{γ'}` almost everywhere. If `0 < γ ≤ γ₋` or `γ ≥ γ₊`, then
`h_γ = γ η` almost everywhere. -/
theorem extremal_densities (r : ℝ → ℝ) (hr : IsDesign r) :
    (∀ γ : ℝ, 0 < γ → IsExtremal r γ (density r γ) ∧
      ∀ h h' : ℝ → ℝ, IsExtremal r γ h → IsExtremal r γ h' →
        ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), h x = h' x) ∧
      (∀ γ γ' : ℝ, 0 < γ → γ < γ' →
        ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), density r γ x ≤ density r γ' x) ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ ratioMin r ∨ ratioMax r ≤ γ →
        ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), density r γ x = γ * arcsine x := by
  sorry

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
  sorry

/-- **Part (1), the window and the shape of the peak.** Let `ρ = r η` be a design density. The rate
`Λ` is continuous on `(0, ∞)`. For `γ > 0` it is nonnegative, and it is positive exactly if
`γ₋ < γ < γ₊`. It is strictly increasing on `[γ₋, 1] ∩ (0, 1]` and strictly decreasing on
`[1, γ₊]`. Its maximum over `(0, ∞)` is `Λ(1) = 2 (max U^ρ - min U^ρ)`, with the maximum and the
minimum over `[-1, 1]`. It is `0` for every `γ > 0` if and only if `r = 1` on `[-1, 1]`, that is
`ρ = η`. -/
theorem rate_shape (r : ℝ → ℝ) (hr : IsDesign r) :
    ContinuousOn (rate r) (Set.Ioi 0) ∧
      (∀ γ : ℝ, 0 < γ → 0 ≤ rate r γ ∧ (0 < rate r γ ↔ ratioMin r < γ ∧ γ < ratioMax r)) ∧
      StrictMonoOn (rate r) (Set.Icc (ratioMin r) 1 ∩ Set.Ioc 0 1) ∧
      StrictAntiOn (rate r) (Set.Icc 1 (ratioMax r)) ∧
      (∀ γ : ℝ, 0 < γ → rate r γ ≤ rate r 1) ∧
      rate r 1 = 2 * (sSup (potential (rho r) '' Set.Icc (-1) 1) -
        sInf (potential (rho r) '' Set.Icc (-1) 1)) ∧
      ((∀ γ : ℝ, 0 < γ → rate r γ = 0) ↔ ∀ x ∈ Set.Icc (-1 : ℝ) 1, r x = 1) := by
  sorry

/-- **Part (2), the duality of the two sides of the peak.** Let `ρ = r η` be a design density and
`c₀ > γ₊`. Then `ρ* = (c₀ η - ρ)/(c₀ - 1)` is a design density, with the ratio `dualRatio c₀ r`. For
`0 < γ < c₀` put `γ* = (c₀ - γ)/(c₀ - 1)`. Then `Λ_ρ(γ) = (c₀ - 1) Λ_{ρ*}(γ*)`, and `γ > 1`
exactly if `γ* < 1`. -/
theorem rate_duality (r : ℝ → ℝ) (hr : IsDesign r) (c₀ : ℝ) (hc : ratioMax r < c₀) :
    IsDesign (dualRatio c₀ r) ∧
      (∀ x : ℝ, rho (dualRatio c₀ r) x = (c₀ * arcsine x - rho r x) / (c₀ - 1)) ∧
      ∀ γ : ℝ, 0 < γ → γ < c₀ →
        rate r γ = (c₀ - 1) * rate (dualRatio c₀ r) ((c₀ - γ) / (c₀ - 1)) ∧
          (1 < γ ↔ (c₀ - γ) / (c₀ - 1) < 1) := by
  sorry

/-- **Part (3), the explicit rate.** Let `ρ = r η` be a design density with `r` even, nonincreasing
on `[0, 1]` and not constant. Then `γ₊ = r(0)` and `γ₋ = r(1)`. For `1 < γ < γ₊` there is exactly
one `a ∈ (0, 1)` with `G(a) = γ`, and for `γ₋ < γ < 1` exactly one `b ∈ (0, 1)` with `H(b) = γ`. If
`a(s)` and `b(s)` denote these solutions for the value `s`, then

* `Λ(γ) = 2 ∫_γ^{γ₊} artanh(a(s)) ds` for `1 < γ < γ₊`,
* `Λ(γ) = 2 ∫_{γ₋}^γ arcosh(1/b(s)) ds` for `γ₋ < γ < 1`,

and both integrands are integrable. -/
theorem explicit_rate (r : ℝ → ℝ) (hr : IsDesign r) (hp : IsPeaked r) :
    ratioMax r = r 0 ∧ ratioMin r = r 1 ∧
      (∀ γ ∈ Set.Ioo 1 (ratioMax r), ∃! a : ℝ, a ∈ Set.Ioo (0 : ℝ) 1 ∧ innerMean r a = γ) ∧
      (∀ γ ∈ Set.Ioo (ratioMin r) 1, ∃! b : ℝ, b ∈ Set.Ioo (0 : ℝ) 1 ∧ outerMean r b = γ) ∧
      (∀ a : ℝ → ℝ,
        (∀ s ∈ Set.Ioo 1 (ratioMax r), a s ∈ Set.Ioo (0 : ℝ) 1 ∧ innerMean r (a s) = s) →
        ∀ γ ∈ Set.Ioo 1 (ratioMax r),
          IntervalIntegrable (fun s => Real.artanh (a s)) volume γ (ratioMax r) ∧
            rate r γ = 2 * ∫ s in γ..ratioMax r, Real.artanh (a s)) ∧
      ∀ b : ℝ → ℝ,
        (∀ s ∈ Set.Ioo (ratioMin r) 1, b s ∈ Set.Ioo (0 : ℝ) 1 ∧ outerMean r (b s) = s) →
        ∀ γ ∈ Set.Ioo (ratioMin r) 1,
          IntervalIntegrable (fun s => Real.arcosh (1 / b s)) volume (ratioMin r) γ ∧
            rate r γ = 2 * ∫ s in ratioMin r..γ, Real.arcosh (1 / b s) := by
  sorry

/-- **Part (3), the rate near the upper end.** Let `ρ = r η` be a design density with `r` even,
nonincreasing on `[0, 1]` and not constant, and let `(r(0) - r(x))/x^q → κ` as `x` decreases to `0`,
with `q, κ > 0`. Then `Λ(γ) / [(2q/(q+1)) (κ m_q)^{-1/q} (γ₊ - γ)^{1+1/q}] → 1` as `γ` increases to
`γ₊`. -/
theorem rate_at_upper_end (r : ℝ → ℝ) (hr : IsDesign r) (hp : IsPeaked r) (q κ : ℝ) (hq : 0 < q)
    (hκ : 0 < κ) (hk : HasPowerPeak r q κ) :
    Tendsto (fun γ : ℝ => rate r γ /
        (2 * q / (q + 1) * (κ * sinMoment q) ^ (-(1 / q)) * (ratioMax r - γ) ^ (1 + 1 / q)))
      (𝓝[<] ratioMax r) (𝓝 1) := by
  sorry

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
  sorry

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
  sorry

/-- **Part (4), the variance above the window.** Let `ρ = r η` be a design density with nodes `x`
under one of the two rules, and let `φ` be orthonormal for a Jacobi weight `w` with exponents at
least `-1/2`. For every fixed `γ > γ₊` the variance `V(n, ⌊γ n⌋)` tends to
`∫_{-1}^{1} v(γ/r(x)) w(x) dx`, which is less than `1`. As `γ` decreases to `γ₊`, this limit tends
to its value at `γ₊`, which is less than `1` if `r` is not `1` everywhere on `[-1, 1]`, and equal to
`1` if it is. -/
theorem variance_above_window (r : ℝ → ℝ) (hr : IsDesign r) (α β : ℝ) (hα : -1 / 2 ≤ α)
    (hβ : -1 / 2 ≤ β) (φ : ℕ → ℝ[X]) (hφ : IsOrthonormal (jacobi α β) φ) (closed : Bool)
    (x : ∀ n : ℕ, Fin n → ℝ) (hx : ∀ n, 2 ≤ n → IsNodes r closed n (x n)) :
    (∀ γ : ℝ, ratioMax r < γ →
        Tendsto (fun n : ℕ => variance φ (x n) ⌊γ * n⌋₊) atTop (𝓝 (varLimit r (jacobi α β) γ)) ∧
          varLimit r (jacobi α β) γ < 1) ∧
      Tendsto (varLimit r (jacobi α β)) (𝓝[>] ratioMax r)
        (𝓝 (varLimit r (jacobi α β) (ratioMax r))) ∧
      ((∃ t ∈ Set.Icc (-1 : ℝ) 1, r t ≠ 1) → varLimit r (jacobi α β) (ratioMax r) < 1) ∧
      ((∀ t ∈ Set.Icc (-1 : ℝ) 1, r t = 1) → varLimit r (jacobi α β) (ratioMax r) = 1) := by
  sorry

/-- **Part (5), the bias.** Let `ρ = r η` be a design density with `r` locally Hölder continuous on
`(-1, 1)` and with nodes `x` under one of the two rules, let `φ` be orthonormal for a Jacobi weight
`w` with exponents at least `-1/2`, and let `𝓔` be the set of exceptional ratios. Put `B_γ(f) =
∫_{-1}^{1} f² (1 - 1/(1 + 2 ⌊h_γ/(2ρ)⌋)) w dx`.

* For every fixed `γ ≥ 1` outside `𝓔` and every real polynomial `f`, `B(n, ⌊γ n⌋; f) → B_γ(f)`.
* For every `f`, `B_γ(f)` is nondecreasing in `γ` on `[1, ∞)` and continuous on `[1, ∞)` at every
  `γ ≥ 1` outside `𝓔`, and `B_1(f) = 0`.
* If `γ > γ₊` is not in `𝓔`, then `B_γ(f) = 0` for every real polynomial `f` if and only if
  `γ ≤ 2 γ₋`. -/
theorem bias_limit (r : ℝ → ℝ) (hr : IsDesign r) (hs : IsLocallyHolder r) (α β : ℝ)
    (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) (φ : ℕ → ℝ[X]) (hφ : IsOrthonormal (jacobi α β) φ)
    (closed : Bool) (x : ∀ n : ℕ, Fin n → ℝ) (hx : ∀ n, 2 ≤ n → IsNodes r closed n (x n)) :
    (∀ γ : ℝ, 1 ≤ γ → γ ∉ exceptional r (density r) → ∀ f : ℝ[X],
        Tendsto (fun n : ℕ => bias (jacobi α β) φ (x n) ⌊γ * n⌋₊ f) atTop
          (𝓝 (biasLimit r (jacobi α β) (density r γ) f))) ∧
      (∀ f : ℝ[X],
        MonotoneOn (fun γ => biasLimit r (jacobi α β) (density r γ) f) (Set.Ici 1) ∧
          (∀ γ : ℝ, 1 ≤ γ → γ ∉ exceptional r (density r) →
            ContinuousWithinAt (fun γ => biasLimit r (jacobi α β) (density r γ) f)
              (Set.Ici 1) γ) ∧
          biasLimit r (jacobi α β) (density r 1) f = 0) ∧
      ∀ γ : ℝ, ratioMax r < γ → γ ∉ exceptional r (density r) →
        ((∀ f : ℝ[X], biasLimit r (jacobi α β) (density r γ) f = 0) ↔ γ ≤ 2 * ratioMin r) := by
  sorry

/-- **Part (5), the exceptional ratios.** For every design density the set `𝓔` is at most countable.
It is empty if `ρ` is real analytic on `(-1, 1)` and `r` is even, nonincreasing on `[0, 1]` and not
constant. In particular it is empty for the constant density `1/2`. -/
theorem exceptional_ratios :
    (∀ r : ℝ → ℝ, IsDesign r → (exceptional r (density r)).Countable) ∧
      (∀ r : ℝ → ℝ, IsDesign r → IsPeaked r → AnalyticOnNhd ℝ (rho r) (Set.Ioo (-1) 1) →
        exceptional r (density r) = ∅) ∧
      exceptional equiRatio (density equiRatio) = ∅ := by
  sorry

/-- **Part (5), the exceptional ratios cannot be left out.** Let `ρ = w = η`, that is `r = 1` and
`α = β = -1/2`, and let `γ = 2` and `f = 1`. Then `2` is in `𝓔`, and `B_2(1) = 2/3`. For every
`n ≥ 2`, `B(n, 2n; 1)` is `2/3` at the nodes of the closed rule and `0` at those of the open rule.
-/
theorem exceptional_example :
    IsDesign (fun _ => 1) ∧ IsLocallyHolder (fun _ => 1) ∧
      (∀ t ∈ Set.Ioo (-1 : ℝ) 1, jacobi (-1 / 2) (-1 / 2) t = arcsine t) ∧
      2 ∈ exceptional (fun _ => 1) (density fun _ => 1) ∧
      biasLimit (fun _ => 1) (jacobi (-1 / 2) (-1 / 2)) (density (fun _ => 1) 2) 1 = 2 / 3 ∧
      ∀ φ : ℕ → ℝ[X], IsOrthonormal (jacobi (-1 / 2) (-1 / 2)) φ → ∀ n : ℕ, 2 ≤ n →
        (∀ x : Fin n → ℝ, IsNodes (fun _ => 1) true n x →
          bias (jacobi (-1 / 2) (-1 / 2)) φ x (2 * n) 1 = 2 / 3) ∧
        ∀ x : Fin n → ℝ, IsNodes (fun _ => 1) false n x →
          bias (jacobi (-1 / 2) (-1 / 2)) φ x (2 * n) 1 = 0 := by
  sorry

/-- **Part (6a), the variance up to powers of `n`.** Let `ρ = r η` be a design density with `r`
even, nonincreasing on `[0, 1]` and not constant. For exponents `α, β ≥ -1/2` and one of the two
rules there is a real `C` with `|log V(n,p) - n Λ(p/n)| ≤ C log n` for all `n ≥ 2` and all `p` with
`n ≤ p ≤ γ₊ n`. The same `C` serves all orthonormal polynomials of the weight. -/
theorem variance_near_upper_end (r : ℝ → ℝ) (hr : IsDesign r) (hp : IsPeaked r) (α β : ℝ)
    (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) (closed : Bool) :
    ∃ C : ℝ, ∀ φ : ℕ → ℝ[X], IsOrthonormal (jacobi α β) φ →
      ∀ (n : ℕ) (x : Fin n → ℝ), 2 ≤ n → IsNodes r closed n x →
        ∀ p : ℕ, n ≤ p → (p : ℝ) ≤ ratioMax r * n →
          |Real.log (variance φ x p) - n * rate r ((p : ℝ) / n)| ≤ C * Real.log n := by
  sorry

/-- **Part (6b), the sharp place of the cliff.** Let `ρ = r η` be a design density with `r` even,
nonincreasing on `[0, 1]` and not constant, and let `(r(0) - r(x))/x^q → κ` as `x` decreases to `0`,
with `q, κ > 0`. Let `x` be the nodes under one of the two rules and `φ` orthonormal for a Jacobi
weight `w` with exponents at least `-1/2`. Put `V₊ = ∫_{-1}^{1} v(γ₊/r(x)) w(x) dx`. Then `V₊ < 1`.
Let `p_n ≥ n` for all large `n` and `p_n/n → γ₊`, and put `T_n = (γ₊ n - p_n)/W_n`.

* If `T_n → T < C_*` or `T_n → -∞`, then `V(n, p_n) → V₊`.
* If `T_n → T ≥ C_*`, then `(log V(n, p_n))/log n → (T/C_*)^{1+1/q} - 1`.
* If `T_n → ∞`, then `(log V(n, p_n))/log n → ∞`. -/
theorem sharp_cliff (r : ℝ → ℝ) (hr : IsDesign r) (hp : IsPeaked r) (q κ : ℝ) (hq : 0 < q)
    (hκ : 0 < κ) (hk : HasPowerPeak r q κ) (α β : ℝ) (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β)
    (φ : ℕ → ℝ[X]) (hφ : IsOrthonormal (jacobi α β) φ) (closed : Bool) (x : ∀ n : ℕ, Fin n → ℝ)
    (hx : ∀ n, 2 ≤ n → IsNodes r closed n (x n)) :
    varLimit r (jacobi α β) (ratioMax r) < 1 ∧
      ∀ p : ℕ → ℕ, (∀ᶠ n in atTop, n ≤ p n) →
        Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 (ratioMax r)) →
        (∀ T : ℝ,
          Tendsto (fun n : ℕ => (ratioMax r * n - p n) / cliffScale q n) atTop (𝓝 T) →
            (T < cliffConst q κ →
              Tendsto (fun n : ℕ => variance φ (x n) (p n)) atTop
                (𝓝 (varLimit r (jacobi α β) (ratioMax r)))) ∧
            (cliffConst q κ ≤ T →
              Tendsto (fun n : ℕ => Real.log (variance φ (x n) (p n)) / Real.log n) atTop
                (𝓝 ((T / cliffConst q κ) ^ (1 + 1 / q) - 1)))) ∧
        (Tendsto (fun n : ℕ => (ratioMax r * n - p n) / cliffScale q n) atTop atBot →
          Tendsto (fun n : ℕ => variance φ (x n) (p n)) atTop
            (𝓝 (varLimit r (jacobi α β) (ratioMax r)))) ∧
        (Tendsto (fun n : ℕ => (ratioMax r * n - p n) / cliffScale q n) atTop atTop →
          Tendsto (fun n : ℕ => Real.log (variance φ (x n) (p n)) / Real.log n) atTop atTop) := by
  sorry

/-- **Part (6b) for equispaced nodes.** For `r(x) = (π/2) √(1-x²)` the hypotheses of `sharp_cliff`
hold with `q = 2` and `κ = π/4`, so `W_n = n^{1/3} (log n)^{2/3}` and `C_* = (9π/128)^{1/3}`, which
lies between `0.6044` and `0.6045`. Let `φ` be orthonormal for a Jacobi weight `w` with exponents at
least `-1/2`, let `C` be real and `p_n = ⌊π n/2 - C W_n⌋`. If `C < C_*`, then `V(n, p_n) → V₊`. If
`C > C_*`, then `V(n, p_n) → ∞`. If `C ≥ C_*`, then
`(log V(n, p_n))/log n → (C/C_*)^{3/2} - 1`. -/
theorem equispaced_cliff :
    HasPowerPeak equiRatio 2 (Real.pi / 4) ∧ (∀ n : ℕ, cliffScale 2 n = equiScale n) ∧
      cliffConst 2 (Real.pi / 4) = equiConst ∧ 0.6044 < equiConst ∧ equiConst < 0.6045 ∧
      ∀ α β : ℝ, -1 / 2 ≤ α → -1 / 2 ≤ β → ∀ φ : ℕ → ℝ[X], IsOrthonormal (jacobi α β) φ →
        varLimit equiRatio (jacobi α β) (Real.pi / 2) < 1 ∧
        ∀ C : ℝ,
          (C < equiConst →
            Tendsto (fun n : ℕ =>
                variance φ (equispaced n) ⌊Real.pi / 2 * n - C * equiScale n⌋₊) atTop
              (𝓝 (varLimit equiRatio (jacobi α β) (Real.pi / 2)))) ∧
          (equiConst < C →
            Tendsto (fun n : ℕ =>
                variance φ (equispaced n) ⌊Real.pi / 2 * n - C * equiScale n⌋₊) atTop atTop) ∧
          (equiConst ≤ C →
            Tendsto (fun n : ℕ =>
                Real.log (variance φ (equispaced n) ⌊Real.pi / 2 * n - C * equiScale n⌋₊) /
                  Real.log n) atTop
              (𝓝 ((C / equiConst) ^ (3 / 2 : ℝ) - 1))) := by
  sorry

/-! ## 9. The definitions describe the intended objects -/

/-- **The ends of the window.** For a design density `ρ = r η` the numbers `γ₋` and `γ₊` are the
least and the greatest value of `r` on `[-1, 1]`, and `0 ≤ γ₋ ≤ 1 ≤ γ₊`. If `r` is not `1`
everywhere on `[-1, 1]`, that is `ρ ≠ η`, then `γ₋ < 1 < γ₊`. -/
theorem ratio_bounds (r : ℝ → ℝ) (hr : IsDesign r) :
    IsLeast (r '' Set.Icc (-1) 1) (ratioMin r) ∧ IsGreatest (r '' Set.Icc (-1) 1) (ratioMax r) ∧
      0 ≤ ratioMin r ∧ ratioMin r ≤ 1 ∧ 1 ≤ ratioMax r ∧
      ((∃ x ∈ Set.Icc (-1 : ℝ) 1, r x ≠ 1) → ratioMin r < 1 ∧ 1 < ratioMax r) := by
  sorry

/-- **The nodes.** For a design density, either rule and `n ≥ 2` there is exactly one family of
nodes, and `x_0 < x_1 < ... < x_{n-1}`. -/
theorem nodes_spec (r : ℝ → ℝ) (hr : IsDesign r) (closed : Bool) (n : ℕ) (hn : 2 ≤ n) :
    (∃! x : Fin n → ℝ, IsNodes r closed n x) ∧
      ∀ x : Fin n → ℝ, IsNodes r closed n x → StrictMono x := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- **The potential.** If `h` is integrable on `(-1, 1)` and `|h| ≤ C η` almost everywhere there for
some real `C`, then for every `x ∈ [-1, 1]` the function `log|x-t| h(t)` is integrable on `(-1, 1)`,
and `U^h` is continuous on `[-1, 1]`. -/
theorem potential_spec (h : ℝ → ℝ) (hi : IntervalIntegrable h volume (-1) 1) (c : ℝ)
    (hb : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), |h x| ≤ c * arcsine x) :
    (∀ x ∈ Set.Icc (-1 : ℝ) 1,
      IntervalIntegrable (fun t => Real.log |x - t| * h t) volume (-1) 1) ∧
      ContinuousOn (potential h) (Set.Icc (-1) 1) := by
  sorry

/-- **The function `v`.** It is continuous on `[1, ∞)`, it is `1/k` at every integer `k ≥ 1`, and it
is linear on `[k, k+1]`. -/
theorem invInterp_spec :
    ContinuousOn invInterp (Set.Ici 1) ∧
      ∀ k : ℕ, 1 ≤ k → invInterp k = 1 / k ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, invInterp (k + t) = (1 - t) * (1 / k) + t * (1 / (k + 1)) := by
  sorry

/-- **The integrals of the two limits converge.** For a design density and a Jacobi weight with
exponents at least `-1/2`, the integrands of `varLimit` for `γ ≥ γ₊` and of `biasLimit` for
`h = h_γ` with `γ ≥ 1` are integrable on `(-1, 1)`. -/
theorem integrals_converge (r : ℝ → ℝ) (hr : IsDesign r) (α β : ℝ) (hα : -1 / 2 ≤ α)
    (hβ : -1 / 2 ≤ β) :
    (∀ γ : ℝ, ratioMax r ≤ γ →
        IntervalIntegrable (fun x => invInterp (γ / r x) * jacobi α β x) volume (-1) 1) ∧
      ∀ (f : ℝ[X]) (γ : ℝ), 1 ≤ γ →
        IntervalIntegrable
          (fun x => f.eval x ^ 2 *
            (1 - 1 / (1 + 2 * (⌊density r γ x / (2 * rho r x)⌋ : ℝ))) * jacobi α β x)
          volume (-1) 1 := by
  sorry

end ExponentialWindow
