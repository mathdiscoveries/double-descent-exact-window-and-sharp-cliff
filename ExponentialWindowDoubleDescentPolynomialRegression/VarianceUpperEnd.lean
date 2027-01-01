/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.VarianceAbove
public import ExponentialWindowDoubleDescentPolynomialRegression.LogModulus
public import ExponentialWindowDoubleDescentPolynomialRegression.CenterMinimum

/-!
# Part (6a): the variance between `n` and `γ₊ n` up to powers of `n`

The lower bound is used at the node nearest to the centre, where the potential is smallest up to
`O((log n)/n)`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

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
  obtain ⟨C, hC, H⟩ := exists_variance_bounds hr hα hβ (ratioMax r)
  obtain ⟨A, hA, hnode⟩ := exists_center_node hr hp
  have hr1 := hr.one_le_ratioMax
  obtain ⟨C', hC', hmod⟩ := exists_log_modulus (ratioMax r) (2 * A) (by positivity)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K := 4 * (2 * A) * (2 * ratioMax r * 2) / Real.log 2 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨C + (4 * C' + K), fun φ hφ n x hn hx p hnp hpn => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hln : 0 < Real.log n := hl2.trans_le (log_two_le hn)
  obtain ⟨h1, h2⟩ := H φ hφ closed n hn x hx p hnp hpn
  set γ := (p : ℝ) / n with hγ
  have hγ1 : 1 ≤ γ := (one_le_div hn0).2 (by exact_mod_cast hnp)
  have hγ2 : γ ≤ ratioMax r := (div_le_iff₀ hn0).2 hpn
  have hmc : IsCirc (dens r γ) (ratioMax r) := (isCirc_dens hr (by linarith)).mono (max_le le_rfl hγ2)
  obtain ⟨i, hi⟩ := hnode closed n hn x hx
  have h3 := h2 i
  have h4 : n * (cpot 0 (dens r γ) (Real.arccos (x i)) - pmin (dens r γ)) ≤
      (C' + K / 4) * Real.log n := by
    rw [← center_eq_pmin hr hp hγ1 hγ2]
    have h5 : |Real.arccos (x i) - Real.pi / 2| ≤ 2 * A / n := by
      have h6 : Real.arccos (x i) - Real.pi / 2 = -Real.arcsin (x i) := by
        rw [Real.arccos]
        ring
      rw [h6, abs_neg]
      refine (abs_arcsin_le (hx i).1).trans ?_
      rw [mul_div_assoc]
      gcongr
    rcases le_or_gt (2 * A) n with h7 | h7
    · have h8 := hmod _ hmc n hn h7 _ _ h5
      have h9 := mul_le_mul_of_nonneg_left (le_abs_self
        (cpot 0 (dens r γ) (Real.arccos (x i)) - cpot 0 (dens r γ) (Real.pi / 2))) hn0.le
      have h10 : 0 ≤ K / 4 * Real.log n := by positivity
      linarith
    · have h8 := abs_cpot_zero_sub_le hmc (Real.arccos (x i)) (Real.pi / 2)
      have h9 : √|Real.arccos (x i) - Real.pi / 2| ≤ 2 := by
        rw [Real.sqrt_le_left two_pos.le]
        have h10 := Real.arccos_nonneg (x i)
        have h11 := Real.arccos_le_pi (x i)
        have h12 := Real.pi_le_four
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have h10 : cpot 0 (dens r γ) (Real.arccos (x i)) - cpot 0 (dens r γ) (Real.pi / 2) ≤
          2 * ratioMax r * 2 := (le_abs_self _).trans (h8.trans (by gcongr))
      have h11 : K / 4 * Real.log 2 = 2 * A * (2 * ratioMax r * 2) := by
        rw [hK]
        field_simp
      have h12 : 0 ≤ C' * Real.log n := by positivity
      have h13 : K / 4 * Real.log 2 ≤ K / 4 * Real.log n := by
        have := log_two_le hn
        gcongr
      have h14 : (n : ℝ) * (cpot 0 (dens r γ) (Real.arccos (x i)) - cpot 0 (dens r γ) (Real.pi / 2)) ≤
          2 * A * (2 * ratioMax r * 2) := by
        calc _ ≤ (n : ℝ) * (2 * ratioMax r * 2) := by gcongr
          _ ≤ _ := by gcongr
      linarith
  rw [abs_le]
  have h5 : 0 ≤ (4 * C' + K) * Real.log n := by positivity
  constructor <;> linarith

end ExponentialWindow
