/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.ShellBound
public import ExponentialWindowDoubleDescentPolynomialRegression.OuterMass

/-!
# Small eigenvectors live at the centre

Formula (6.8) of the written proof, in the setting of `sharp_cliff`: if `|Aᵀ c|² ≤ c₃ n |c|²`, then the nodes with `|x_i| < u` carry at least half of
`|c|²`. Here `u = 2^{-K} ε₁` with `n u^{q+1}` at least a constant times `K + 1`, `n ≤ p ≤ Γ n`,
`p ≥ (γ₊ - θ) n` and `p ≥ γ₊ n - c'' n u^q`, with a small `θ > 0`, and `n` is large.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

/-- The conclusion (6.8) of the written proof: data on which the quadratic form is small have at
least half of their squared length on the nodes near `0`. -/
theorem exists_central_mode {r : ℝ → ℝ} {q κ : ℝ} (hr : IsDesign r) (hp : IsPeaked r) (hq : 0 < q) (hκ : 0 < κ) (hk : HasPowerPeak r q κ)
    {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) (Γ : ℝ) :
    ∃ c'' : ℝ, 0 < c'' ∧ ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ 1 / 4 ∧ ∃ B : ℝ, 0 < B ∧ ∃ θ : ℝ, 0 < θ ∧ ∃ c₃ : ℝ, 0 < c₃ ∧ ∃ n₀ : ℕ,
      ∀ φ : ℕ → ℝ[X], IsOrthonormal (jacobi α β) φ → ∀ (closed : Bool) (n : ℕ), n₀ ≤ n → 2 ≤ n → ∀ x : Fin n → ℝ, IsNodes r closed n x →
        ∀ K : ℕ, B * (K + 1) ≤ n * (ε₁ / 2 ^ K) ^ (q + 1) → ∀ p : ℕ, n ≤ p → (p : ℝ) ≤ Γ * n → (r 0 - θ) * n ≤ p →
          r 0 * n - c'' * (n * (ε₁ / 2 ^ K) ^ q) ≤ p → ∀ c : Fin n → ℝ, qf φ x p c ≤ c₃ * n * ∑ i, c i ^ 2 →
            ∑ i, c i ^ 2 ≤ 2 * ∑ i ∈ Finset.univ.filter (fun i => |x i| < ε₁ / 2 ^ K), c i ^ 2 := by
  obtain ⟨c'', hc'', h1⟩ := exists_shell_mass hr hp hq hκ hk Γ
  obtain ⟨ε₁, hε₁, hε4, B₁, hB₁, h1⟩ := h1 (1 / 8) (by norm_num)
  obtain ⟨B₂, hB₂, θ, hθ, n₀, h2⟩ := exists_outer_mass hr hp hκ hk Γ hε₁ (by linarith) (δ := 1 / 8) (by norm_num)
  obtain ⟨C, hC, h3⟩ := exists_qf_cheb_le hα hβ
  refine ⟨c'', hc'', ε₁, hε₁, hε4, B₁, hB₁, θ, hθ, 1 / (4 * ((B₁ + B₂) * C)), by positivity, n₀, fun φ hφ closed n hn hn2 x hx K hK p hnp hpΓ hpθ hps c hc => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have a1 := h1 closed n hn2 x hx K hK p hnp hpΓ hps c
  have a2 := h2 closed n hn x hx p hnp hpΓ hpθ c
  have a3 := h3 φ hφ n x p c
  set S := ∑ i, c i ^ 2 with hS
  set Q := qf chebOrth x p c with hQ
  have hu : ε₁ / 2 ^ K ≤ ε₁ := div_le_self hε₁.le (one_le_pow₀ (by norm_num))
  have a4 : S ≤ ∑ i ∈ Finset.univ.filter (fun i => |x i| < ε₁ / 2 ^ K), c i ^ 2 +
      (∑ i ∈ Finset.univ.filter (fun i => ε₁ / 2 ^ K ≤ |x i| ∧ |x i| < ε₁), c i ^ 2 + ∑ i ∈ Finset.univ.filter (fun i => ε₁ ≤ |x i|), c i ^ 2) := by
    simp only [Finset.sum_filter]
    rw [hS, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := sq_nonneg (c i)
    by_cases b1 : |x i| < ε₁ / 2 ^ K
    · rw [ite_eq_left b1]
      split_ifs <;> linarith
    · by_cases b2 : |x i| < ε₁
      · rw [ite_eq_right b1, ite_eq_left ⟨not_lt.1 b1, b2⟩]
        split_ifs <;> linarith
      · rw [ite_eq_left (c := ε₁ ≤ |x i|) (not_lt.1 b2)]
        split_ifs <;> linarith
  have a5 : (B₁ + B₂) / n * Q ≤ S / 4 := by
    calc (B₁ + B₂) / n * Q ≤ (B₁ + B₂) / n * (C * (1 / (4 * ((B₁ + B₂) * C)) * n * S)) := by
          gcongr
          exact a3.trans (by gcongr)
      _ = S / 4 := by field_simp
  have a6 : B₁ / n * Q + B₂ / n * Q = (B₁ + B₂) / n * Q := by ring
  linarith

end

end ExponentialWindow
