/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.GoodZeros
public import ExponentialWindowDoubleDescentPolynomialRegression.LowerInterp
public import ExponentialWindowDoubleDescentPolynomialRegression.NodeProd

/-!
# The two kinds of terms in the interpolation formula

A lower bound for the product over the nodes at a point of `[-1/4, 1/4]` with at least the distance `2/(M₀ n)` from all nodes, for
large `n`, a lower bound for the products at points with at least the distance `n^{-k}`, and the bounds for one summand of `lagrange_lower`, for a zero near the centre and for another zero.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

variable {r : ℝ → ℝ} (hr : IsDesign r)
include hr

/-- Lemma 13 of the written proof, the lower bound that Section 6.5 needs: the product over all
nodes at a point that is not too close to a node. -/
theorem exists_node_prod_lower {ζ : ℝ} (hζ : 0 < ζ) (A : ℝ) : ∃ M₀ : ℝ, 1 ≤ M₀ ∧ A ≤ M₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ (closed : Bool) (n : ℕ), n₀ ≤ n → 2 ≤ n → ∀ x : Fin n → ℝ,
    IsNodes r closed n x → ∀ y, |y| ≤ 1 / 4 → (∀ i, 2 / (M₀ * n) ≤ |y - x i|) → Real.exp (n * potential (rho r) y - (ζ * Real.log n + C)) ≤ ∏ i, |y - x i| := by
  obtain ⟨M₀, hM1, hMA, C, hC, n₀, h⟩ := exists_sum_flog hr hζ A
  refine ⟨M₀, hM1, hMA, C, hC, n₀, fun closed n hn hn2 x hx y hy hyx => ?_⟩
  obtain ⟨-, -, hsum⟩ := h closed n hn hn2 x hx
  obtain ⟨hN1, hN2⟩ := levN_bounds closed n
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hN : 0 < levN closed n := by linarith
  have hM : 0 < M₀ := by linarith
  have h1 : ∀ i, 1 / (M₀ * levN closed n) ≤ |y - x i| := fun i => by
    refine le_trans ?_ (hyx i)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : 0 < 1 / (M₀ * levN closed n) := by positivity
  have h3 : ∏ i, |y - x i| = Real.exp (∑ i, flog (1 / (M₀ * levN closed n)) y (x i)) := by
    rw [Real.exp_sum]; exact Finset.prod_congr rfl fun l _ => by rw [flog_of_le (h1 l), Real.exp_log (h2.trans_le (h1 l))]
  rw [h3, Real.exp_le_exp]
  linarith [(abs_le.1 (hsum y hy)).1]

/-- The crude bounds for the nodes and for the zeros. -/
theorem exists_crude_prods (Γ : ℝ) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (closed : Bool) (n : ℕ), 2 ≤ n → ∀ x : Fin n → ℝ, IsNodes r closed n x →
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, (∀ i, 1 / (n : ℝ) ^ k ≤ |y - x i|) → Real.exp (n * potential (rho r) y - C * Real.log n) ≤ ∏ i, |y - x i|) ∧
      ∀ P : ℕ, n ≤ P → (P : ℝ) ≤ Γ * n → ∀ y : Fin (P - n) → ℝ, (∀ j, y j ∈ Set.Icc (-1 : ℝ) 1) → Disc Finset.univ y n (excess r ((P : ℝ) / n)) 1 →
        ∀ j, (∀ z ∈ Set.Icc (-1 : ℝ) 1, ∏ l ∈ Finset.univ.erase j, |z - y l| ≤ Real.exp (n * potential (excess r ((P : ℝ) / n)) z + C * Real.log n)) ∧
          ((∀ l, l ≠ j → 1 / (n : ℝ) ^ k ≤ |y j - y l|) →
            Real.exp (n * potential (excess r ((P : ℝ) / n)) (y j) - C * Real.log n) ≤ ∏ l ∈ Finset.univ.erase j, |y j - y l|) := by
  have hr1 := hr.one_le_ratioMax
  set G := max (ratioMax r) Γ + ratioMax r with hG
  have hG1 : ratioMax r ≤ G := by have := le_max_left (ratioMax r) Γ; linarith
  obtain ⟨C, hC, H⟩ := exists_prod_bounds G 2 1 k
  refine ⟨C, hC, fun closed n hn x hx => ⟨fun y hy h => ?_, fun P hnP hP y hy hd j => ?_⟩⟩
  · exact (H n hn (Fin n) Finset.univ x n (rho r) (Nat.cast_nonneg _) (by linarith) hr.intervalIntegrable_rho ((isCirc_ang_rho hr).mono hG1)
      (by rw [hr.mass, abs_one]; linarith) (fun i _ => (hx i).1) (hx.disc hr hn) y hy).2 fun i _ => h i
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    set γ := (P : ℝ) / n with hγ
    have hγ1 : 1 ≤ γ := (one_le_div hn0).2 (by exact_mod_cast hnP)
    have hγ0 : 0 < γ := by linarith
    have hγΓ : γ ≤ Γ := (div_le_iff₀ hn0).2 hP
    have hmc : IsCirc (ang (excess r γ)) G := (isCirc_excess hr hγ0).mono (by rw [hG]; gcongr)
    have hmass : |∫ x in (-1 : ℝ)..1, excess r γ x| ≤ G := by
      rw [integral_excess hr hγ0, abs_of_nonneg (by linarith)]
      have := le_max_right (ratioMax r) Γ
      linarith
    have hd2 : Disc (Finset.univ.erase j) y n (excess r γ) 2 := fun z hz =>
      ⟨((hd.erase j) z hz).1.trans (by norm_num), ((hd.erase j) z hz).2.trans (by norm_num)⟩
    have K := fun z hz => H n hn (Fin (P - n)) (Finset.univ.erase j) y n (excess r γ) hn0.le (by linarith) (excess_integrable hr hγ0) hmc hmass
      (fun l _ => hy l) hd2 z hz
    exact ⟨fun z hz => (K z hz).1, fun h => (K _ (hy j)).2 fun l hl => h l (Finset.ne_of_mem_erase hl)⟩

omit hr

theorem near_term {V D a b d B₁ B₂ u u₀ s F τ n E₁ E₂ E₃ g : ℝ} (hV0 : 0 ≤ V) (hV : V ≤ F) (hD0 : 0 ≤ D) (hD : D ≤ 1) (hn : 0 < n) (ha : 0 ≤ a) (hb : 0 < b) (hB₁ : 0 ≤ B₁) (hB₂ : 0 < B₂)
    (h1 : a * (1 / n) ≤ Real.exp (u₀ + E₁)) (h2 : Real.exp (u - E₂) ≤ d * b) (hd : d ≤ τ) (h3 : B₁ ≤ B₂ * Real.exp (s + E₃)) (hg : u₀ - u + s ≤ g) :
    V * D * (a / b) * (B₁ / B₂) ≤ F * (τ * n) * Real.exp (g + (E₁ + E₂ + E₃)) := by
  have h4 : a ≤ n * Real.exp (u₀ + E₁) := by rw [mul_one_div, div_le_iff₀ hn] at h1; linarith
  have h5 : Real.exp (u - E₂) ≤ τ * b := h2.trans (mul_le_mul_of_nonneg_right hd hb.le)
  have hτ : 0 < τ := by
    by_contra h
    have := (Real.exp_pos (u - E₂)).trans_le h5
    nlinarith
  have h6 : a / b ≤ τ * n * Real.exp (u₀ - u + E₁ + E₂) := by
    rw [div_le_iff₀ hb]
    calc a ≤ n * Real.exp (u₀ + E₁) := h4
      _ = n * Real.exp (u₀ - u + E₁ + E₂) * Real.exp (u - E₂) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ n * Real.exp (u₀ - u + E₁ + E₂) * (τ * b) := by gcongr
      _ = _ := by ring
  have h7 : B₁ / B₂ ≤ Real.exp (s + E₃) := by rw [div_le_iff₀ hB₂]; linarith
  have hF : 0 ≤ F := hV0.trans hV
  calc _ ≤ F * 1 * (τ * n * Real.exp (u₀ - u + E₁ + E₂)) * Real.exp (s + E₃) := by gcongr
    _ = F * (τ * n) * Real.exp (u₀ - u + s + (E₁ + E₂ + E₃)) := by rw [show u₀ - u + s + (E₁ + E₂ + E₃) = (u₀ - u + E₁ + E₂) + (s + E₃) by ring, Real.exp_add (u₀ - u + E₁ + E₂)]; ring
    _ ≤ _ := by gcongr

theorem far_term {V D D₀ a b d B₁ B₂ u u₀ t t₀ F E g : ℝ} (hV0 : 0 ≤ V) (hV : V ≤ F) (hD0 : 0 ≤ D) (hD : D ≤ D₀) (ha : 0 ≤ a) (hb : 0 < b) (hB₁ : 0 ≤ B₁) (hB₂ : 0 < B₂)
    (h1 : a ≤ Real.exp (u₀ + E)) (h2 : Real.exp (u - E) ≤ d * b) (hd : d ≤ 2) (h3 : B₁ ≤ Real.exp (t₀ + E)) (h4 : Real.exp (t - E) ≤ B₂)
    (hg : u₀ - u + (t₀ - t) ≤ g) : V * D * (a / b) * (B₁ / B₂) ≤ F * D₀ * 2 * Real.exp (g + 4 * E) := by
  have h5 : Real.exp (u - E) ≤ 2 * b := h2.trans (mul_le_mul_of_nonneg_right hd hb.le)
  have h6 : a / b ≤ 2 * Real.exp (u₀ - u + 2 * E) := by
    rw [div_le_iff₀ hb]
    calc a ≤ Real.exp (u₀ + E) := h1
      _ = Real.exp (u₀ - u + 2 * E) * Real.exp (u - E) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (u₀ - u + 2 * E) * (2 * b) := by gcongr
      _ = _ := by ring
  have h7 : B₁ / B₂ ≤ Real.exp (t₀ - t + 2 * E) := by
    rw [div_le_iff₀ hB₂]
    calc B₁ ≤ Real.exp (t₀ + E) := h3
      _ = Real.exp (t₀ - t + 2 * E) * Real.exp (t - E) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by gcongr
  have hF : 0 ≤ F := hV0.trans hV
  have hD1 : 0 ≤ D₀ := hD0.trans hD
  calc _ ≤ F * D₀ * (2 * Real.exp (u₀ - u + 2 * E)) * Real.exp (t₀ - t + 2 * E) := by gcongr
    _ = F * D₀ * 2 * Real.exp (u₀ - u + (t₀ - t) + 4 * E) := by rw [show u₀ - u + (t₀ - t) + 4 * E = (u₀ - u + 2 * E) + (t₀ - t + 2 * E) by ring, Real.exp_add (u₀ - u + 2 * E)]; ring
    _ ≤ _ := by gcongr

end

end ExponentialWindow
