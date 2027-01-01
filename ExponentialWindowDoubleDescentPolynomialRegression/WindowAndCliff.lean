/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.EquiCliff
public import ExponentialWindowDoubleDescentPolynomialRegression.VarianceRate
public import ExponentialWindowDoubleDescentPolynomialRegression.Converge

/-!
# The main theorem

The summary of the result, put together from the parts: the split of the error, the exponential rate, the window for equispaced
nodes, and the sharp place of the cliff. Items 5 and 6 use that the variance does not grow with `p ≥ n`.
Item 7 is a part of `equispaced_cliff`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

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
  obtain ⟨hd, hp, -, hx, hmin, hmax, -, -, -⟩ := equispaced_rate
  obtain ⟨hk, -, -, hc1, hc2, H⟩ := equispaced_cliff
  obtain ⟨hV, hC⟩ := H α β hα hβ φ hφ
  have hpi := Real.pi_pos
  obtain ⟨-, h2⟩ := sharp_cliff equiRatio hd hp 2 (Real.pi / 4) two_pos (by positivity) hk α β hα hβ φ hφ true equispaced hx
  rw [hmax] at h2
  simp only [cliffScale_equi, cliffConst_equi] at h2
  have hmono : ∀ {n p P : ℕ}, 2 ≤ n → n ≤ p → p ≤ P → variance φ (equispaced n) P ≤ variance φ (equispaced n) p := fun hn hnp hpP =>
    variance_le_of_le (isWeight_jacobi hα hβ) hφ ((hx _ hn).strictMono hd hn).injective hnp hpP
  have hfl : ∀ C : ℝ, ∀ᶠ n : ℕ in atTop, n ≤ ⌊Real.pi / 2 * n - C * equiScale n⌋₊ := fun C => by
    have := (cliff_floor_facts (q := 2) two_pos one_lt_pi_div_two C).1
    simpa only [cliffScale_equi] using this
  refine ⟨fun Ω mΩ P hP n p x σ ε f hinj hε => (risk_decomposition α β hα hβ φ hφ n p x hinj f Ω mΩ P hP σ ε hε).2.2, fun r closed x hr hxr γ hγ => ?_, fun γ hγ => ?_,
    fun p T hnp hpl hT => ⟨fun h => ?_, fun h => ?_⟩, fun C hCC p hp1 => ?_, fun C hCC => ?_, fun C hCC => ⟨_, hV, (hC C).1 hCC⟩⟩
  · exact ⟨(variance_rate r hr α β hα hβ φ hφ closed x hxr).2 γ hγ, (rate_shape r hr).2.1 γ hγ⟩
  · obtain ⟨h3, h4⟩ := (rate_shape equiRatio hd).2.1 γ hγ
    refine ⟨(variance_rate equiRatio hd α β hα hβ φ hφ true equispaced hx).2 γ hγ, h3, ?_⟩
    rw [h4, hmin, hmax]
    exact and_iff_right hγ
  · exact ⟨_, hV, ((h2 p hnp hpl).1 T hT).1 h⟩
  · refine tendsto_atTop_of_exponent (sub_pos.2 (Real.one_lt_rpow ((one_lt_div (by linarith)).2 h) (by norm_num)))
      (Eventually.of_forall fun n => variance_nonneg _ _ _) (((h2 p hnp hpl).1 T hT).2 h.le)
  · refine tendsto_atTop_mono' atTop ?_ ((hC C).2.1 hCC)
    filter_upwards [hp1, eventually_ge_atTop 2] with n h3 hn
    exact hmono hn h3.1 (Nat.le_floor h3.2)
  · refine ⟨(varLimit equiRatio (jacobi α β) (Real.pi / 2) + 1) / 2, by linarith, fun p hp1 => ?_⟩
    filter_upwards [hp1, hfl C, ((hC C).1 hCC).eventually_le_const (show _ < (varLimit equiRatio (jacobi α β) (Real.pi / 2) + 1) / 2 by linarith), eventually_ge_atTop 2]
      with n h3 h4 h5 hn
    exact (hmono hn h4 ((Nat.floor_mono h3).trans (by rw [Nat.floor_natCast]))).trans h5

end ExponentialWindow
