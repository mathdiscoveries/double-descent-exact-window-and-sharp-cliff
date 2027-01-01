/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.InterpPoly
public import ExponentialWindowDoubleDescentPolynomialRegression.NodeProd
public import ExponentialWindowDoubleDescentPolynomialRegression.RateModulus
public import ExponentialWindowDoubleDescentPolynomialRegression.VarianceAbove

/-!
# The norm of the interpolant of a central node

The bounds of the written section 6.4 put together for one `n`: near the centre the interpolant is at most
`n^{o(1)} min(1, 1/(n|z-x_i|)) e^{n (L(z) - L(x_i))}`, and away from it the cut-off makes it small.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

theorem near_alg {Q A₀ B₀ v D Az Bz M n u u₀ s E₁ E₂ : ℝ} (hQ : 0 ≤ Q) (h : Q * (A₀ * B₀) * v ≤ D * (Az * Bz)) (hD : D ≤ 1) (hAz : 0 ≤ Az) (hBz : 0 ≤ Bz)
    (hv : 0 < v) (hM : 0 < M) (hn : 0 < n) (hB₀ : 0 < B₀) (h1 : Az * M ≤ Real.exp (u + E₁)) (h2 : Real.exp (u₀ - E₁) * n ≤ A₀)
    (h3 : Bz ≤ B₀ * Real.exp (s + E₂)) : Q ≤ v⁻¹ * Real.exp (u - u₀ + s + 2 * E₁ + E₂) / (n * M) := by
  have h4 : Q * (Real.exp (u₀ - E₁) * n * B₀) * v ≤ Az * (B₀ * Real.exp (s + E₂)) := by
    calc Q * (Real.exp (u₀ - E₁) * n * B₀) * v ≤ Q * (A₀ * B₀) * v := by gcongr
      _ ≤ D * (Az * Bz) := h
      _ ≤ 1 * (Az * Bz) := by gcongr
      _ = Az * Bz := one_mul _
      _ ≤ _ := by gcongr
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (show 0 < Real.exp (u₀ - E₁) * B₀ * v by positivity)
  calc Q * (n * M) * (Real.exp (u₀ - E₁) * B₀ * v) = Q * (Real.exp (u₀ - E₁) * n * B₀) * v * M := by ring
    _ ≤ Az * (B₀ * Real.exp (s + E₂)) * M := by gcongr
    _ = Az * M * (B₀ * Real.exp (s + E₂)) := by ring
    _ ≤ Real.exp (u + E₁) * (B₀ * Real.exp (s + E₂)) := by gcongr
    _ = v⁻¹ * (Real.exp (u + E₁) * Real.exp (s + E₂)) * (B₀ * v) := by field_simp
    _ = v⁻¹ * (Real.exp (u - u₀ + s + 2 * E₁ + E₂) * Real.exp (u₀ - E₁)) * (B₀ * v) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 3; ring
    _ = _ := by ring

theorem far_alg {Q A₀ B₀ v D d Az Bz n u u₀ t t₀ E₁ E₃ : ℝ} (hQ : 0 ≤ Q) (h : Q * (A₀ * B₀) * v ≤ D * (Az * Bz)) (hD : D ≤ d) (hd : 0 ≤ d) (hAz : 0 ≤ Az) (hBz : 0 ≤ Bz)
    (hv : 0 < v) (hn : 1 ≤ n) (h1 : Az ≤ Real.exp (u + E₃)) (h2 : Real.exp (u₀ - E₁) * n ≤ A₀)
    (h3 : Bz ≤ Real.exp (t + E₃)) (h4 : Real.exp (t₀ - E₃) ≤ B₀) : Q ≤ v⁻¹ * d * Real.exp (u - u₀ + (t - t₀) + E₁ + 3 * E₃) := by
  have h5 : Real.exp (u₀ - E₁) ≤ A₀ := (le_mul_of_one_le_right (Real.exp_pos _).le hn).trans h2
  have hA₀ : 0 ≤ A₀ := (Real.exp_pos _).le.trans h5
  refine le_of_mul_le_mul_right ?_ (show 0 < Real.exp (u₀ - E₁) * Real.exp (t₀ - E₃) * v by positivity)
  calc Q * (Real.exp (u₀ - E₁) * Real.exp (t₀ - E₃) * v) = Q * (Real.exp (u₀ - E₁) * Real.exp (t₀ - E₃)) * v := by ring
    _ ≤ Q * (A₀ * B₀) * v := by gcongr
    _ ≤ D * (Az * Bz) := h
    _ ≤ d * (Real.exp (u + E₃) * Real.exp (t + E₃)) := by gcongr
    _ = v⁻¹ * d * (Real.exp (u + E₃) * Real.exp (t + E₃)) * v := by field_simp
    _ = v⁻¹ * d * (Real.exp (u - u₀ + (t - t₀) + E₁ + 3 * E₃) * (Real.exp (u₀ - E₁) * Real.exp (t₀ - E₃))) * v := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 3; ring
    _ = _ := by ring

variable {r : ℝ → ℝ} (hr : IsDesign r)

include hr in
theorem potential_split {γ : ℝ} (hγ : 0 < γ) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    potential (rho r) z + potential (excess r γ) z = potential (density r γ) z := by
  have h1 := (potential_spec (rho r) hr.intervalIntegrable_rho _ hr.rho_bound).1 z hz
  have h2 := (potential_spec (excess r γ) (excess_integrable hr hγ) _ (ang_bound (isCirc_excess hr hγ))).1 z hz
  rw [potential, potential, potential, ← intervalIntegral.integral_add h1 h2]
  exact intervalIntegral.integral_congr fun t _ => by rw [excess]; ring

/-- The norm of the fit to the unit vector of a node, from the bounds for one `n`. -/
theorem central_norm_core {w : ℝ → ℝ} (hw : IsWeight w) {φ : ℕ → ℝ[X]} (hφ : IsOrthonormal w φ) (hw1 : ∫ z in (-1 : ℝ)..1, w z = 1)
    (hw0 : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w z) {n p P m K : ℕ} (hn : 2 ≤ n) (hnP : n ≤ P) (hm : 1 ≤ m) (hdeg : P + 2 * (m - 1) * K ≤ p) {x : Fin n → ℝ}
    (hx : Function.Injective x) (i : Fin n) (y : Fin (P - n) → ℝ) (hy : ∀ j, y j ≠ x i) {Uρ Uν : ℝ → ℝ} {T W a₀ E₁ E₂ E₃ G : ℝ}
    (hW : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, |z| ≤ T → w z ≤ W) (hW0 : 0 ≤ W) (hT : 0 < T) (hT4 : T ≤ 1 / 4) (hxi : |x i| ≤ T / 2) (ha₀ : 0 < a₀)
    (ha1 : ∀ z, |z| ≤ 1 / 4 → (∏ l ∈ Finset.univ.erase i, |z - x l|) * max |z - x i| (1 / n) ≤ Real.exp (n * Uρ z + E₁))
    (ha2 : Real.exp (n * Uρ (x i) - E₁) * n ≤ ∏ l ∈ Finset.univ.erase i, |x i - x l|)
    (ha3 : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∏ l ∈ Finset.univ.erase i, |z - x l| ≤ Real.exp (n * Uρ z + E₃))
    (hb1 : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∏ j, |z - y j| ≤ Real.exp (n * Uν z + E₃)) (hb2 : Real.exp (n * Uν (x i) - E₃) ≤ ∏ j, |x i - y j|)
    (hb3 : ∀ z, |z| ≤ T → ∏ j, |z - y j| ≤ (∏ j, |x i - y j|) * Real.exp (n * (Uν z - Uν (x i)) + E₂))
    (hmod : ∀ z, |z| ≤ T → |z - x i| ≤ a₀ → n * (Uρ z + Uν z - (Uρ (x i) + Uν (x i))) ≤ 1)
    (hosc : ∀ z ∈ Set.Icc (-1 : ℝ) 1, n * (Uρ z + Uν z - (Uρ (x i) + Uν (x i))) ≤ G / 2) :
    normSq w (fit φ x p (Pi.single i 1)) ≤
      W * ((((4 / Real.pi ^ 2) ^ K)⁻¹ * Real.exp (2 * E₁ + E₂ + 1) / n) ^ 2 * (2 * Real.pi / (1 / n)) +
          (((4 / Real.pi ^ 2) ^ K)⁻¹ * Real.exp (2 * E₁ + E₂) / n) ^ 2 * Real.exp G * (2 * Real.pi / a₀)) +
        (((4 / Real.pi ^ 2) ^ K)⁻¹ * (16 / (m * T) ^ 2) ^ K * Real.exp (E₁ + 3 * E₃)) ^ 2 * Real.exp G := by
  obtain ⟨Q, hQd, hQe, hQ⟩ := exists_interp_poly hnP hm hdeg hx i y hy
  have hnp : n ≤ p := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hpi := Real.pi_pos
  set v := (4 / Real.pi ^ 2) ^ K with hv
  have hv0 : 0 < v := by positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hB0 : 0 < ∏ j, |x i - y j| := (Real.exp_pos _).trans_le hb2
  refine (normSq_fit_le hw hφ hx hnp _ hQd fun j => by rw [hQe, Pi.single_apply]).trans ?_
  have hnear : ∀ z, |z| ≤ T → |Q.eval z| ≤ v⁻¹ * Real.exp (n * (Uρ z + Uν z - (Uρ (x i) + Uν (x i))) + 2 * E₁ + E₂) / (n * max |z - x i| (1 / n)) := fun z hz => by
    have h1 : |z - x i| ≤ 2 := (abs_sub _ _).trans (by linarith)
    have h2 := near_alg (abs_nonneg _) (hQ z h1) (cutP_mem hm K h1).2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      hv0 (lt_max_of_lt_right (by positivity)) hn0 hB0 (ha1 z (hz.trans hT4)) ha2 (hb3 z hz)
    refine h2.trans (le_of_eq ?_)
    congr 3; ring
  refine normSq_le_of_bounds hw.integrable hw1 hw0 (x₀ := x i) hW hW0 (by positivity) (by positivity) (by positivity) ha₀ (by positivity) (fun z hz hzT => ?_) (fun z hz hzT => ?_)
  · have h1 := hnear z hzT
    have hM : 0 < max |z - x i| (1 / n) := lt_max_of_lt_right (by positivity)
    rw [← sq_abs]
    by_cases h : |z - x i| ≤ a₀
    · have h2 := hmod z hzT h
      refine le_trans (pow_le_pow_left₀ (abs_nonneg _) (h1.trans (?_ : _ ≤ v⁻¹ * Real.exp (2 * E₁ + E₂ + 1) / (n * max |z - x i| (1 / n)))) 2) ?_
      · have he := Real.exp_le_exp.2 (by linarith : n * (Uρ z + Uν z - (Uρ (x i) + Uν (x i))) + 2 * E₁ + E₂ ≤ 2 * E₁ + E₂ + 1)
        gcongr
      · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (by positivity))
        rw [div_pow, mul_pow (n : ℝ), div_pow]; field_simp
    · have h2 := hosc z (Set.Ioo_subset_Icc_self hz)
      rw [not_le] at h
      refine le_trans (pow_le_pow_left₀ (abs_nonneg _) (h1.trans (?_ : _ ≤ v⁻¹ * (Real.exp (2 * E₁ + E₂) * Real.exp (G / 2)) / (n * max |z - x i| a₀))) 2) ?_
      · rw [← Real.exp_add]
        have h3 : max |z - x i| a₀ ≤ max |z - x i| (1 / n) := by rw [max_eq_left h.le]; exact le_max_left _ _
        have h4 : 0 < max |z - x i| a₀ := lt_max_of_lt_right ha₀
        have he := Real.exp_le_exp.2 (by linarith : n * (Uρ z + Uν z - (Uρ (x i) + Uν (x i))) + 2 * E₁ + E₂ ≤ 2 * E₁ + E₂ + G / 2)
        gcongr
      · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (by positivity))
        have h4 : 0 < max |z - x i| a₀ := lt_max_of_lt_right ha₀
        have h5 : Real.exp G = Real.exp (G / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [h5]; field_simp
  · have hzI := Set.Ioo_subset_Icc_self hz
    have h0 : |z| ≤ 1 := abs_le.2 hzI
    have h1 : |z - x i| ≤ 2 := (abs_sub _ _).trans (by linarith)
    have h2 : T / 2 ≤ |z - x i| := by linarith [abs_sub_abs_le_abs_sub z (x i)]
    have h3 : z - x i ≠ 0 := abs_pos.1 (by linarith)
    have hcut : (cutP m K).eval (z - x i) ≤ (16 / (m * T) ^ 2) ^ K := by
      refine (cutP_le hm K h1 h3).trans (pow_le_pow_left₀ (by positivity) ?_ K)
      have h4 : (m * T / 2) ^ 2 ≤ (m * (z - x i)) ^ 2 := by
        rw [← sq_abs (m * (z - x i)), abs_mul, abs_of_pos hm0]
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [mul_div_assoc]; gcongr
      calc 4 / (m * (z - x i)) ^ 2 ≤ 4 / (m * T / 2) ^ 2 := by gcongr
        _ = _ := by field_simp; norm_num
    have h5 := far_alg (abs_nonneg _) (hQ z h1) hcut (by positivity) (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Finset.prod_nonneg fun _ _ => abs_nonneg _) hv0 hn1
      (ha3 z hzI) ha2 (hb1 z hzI) hb2
    have h6 := hosc z hzI
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (h5.trans (?_ : _ ≤ v⁻¹ * (16 / (m * T) ^ 2) ^ K * (Real.exp (E₁ + 3 * E₃) * Real.exp (G / 2)))) 2).trans (le_of_eq ?_)
    · rw [← Real.exp_add]
      have he := Real.exp_le_exp.2 (by linarith : n * Uρ z - n * Uρ (x i) + (n * Uν z - n * Uν (x i)) + E₁ + 3 * E₃ ≤ E₁ + 3 * E₃ + G / 2)
      gcongr
    · have h7 : Real.exp G = Real.exp (G / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [h7]; ring

end

end ExponentialWindow
