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
# Definitions

The node densities, the nodes, the Jacobi weights, the regression, the extremal densities with the
rate, and the limits of variance and bias. `Challenge.lean` has the same definitions.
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

end ExponentialWindow
