/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Localize
public import ExponentialWindowDoubleDescentPolynomialRegression.InnerWindow
public import ExponentialWindowDoubleDescentPolynomialRegression.CutPoly

/-!
# The mass of a vector in the shells near the centre

The windows of the written section 6.3 for the shells `u_k/2 ≤ |x| ≤ u_k`, `u_k = 2^{-k} ε₁`, `k < K`: centres on a grid with
the step `1/m_k`, where `m_k` is about `β n u_k^q`, and the cut-offs `cutP m_k 2`. If every `m_k u_k` is at least a constant
times `K + 1`, the sum of the squares of all cut-offs is bounded, and it is small over the cut-offs of the windows whose centre
is farther than `R/m_k` from a given node, if `R` is large.
In the setting of `sharp_cliff`, `exists_shell_mass` in `ShellBound.lean` uses these sums to bound the part of a vector `c` at the nodes with
`2^{-K} ε₁ ≤ |x_i| < ε₁` by a constant times `|Aᵀ c|²/n` and a small part of `|c|²`, where `A` is the design matrix in the Chebyshev basis, for `n ≤ p ≤ Γ n` with
`p ≥ γ₊ n - c'' n u^q`, where `u = 2^{-K} ε₁` and `n u^{q+1}` is at least a constant times `K + 1`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

/-- The cut-off about `j/m`. -/
def shellP (m : ℕ) (j : ℤ) : ℝ[X] := (cutP m 2).comp (X - C ((j : ℝ) / m))

theorem eval_shellP (m : ℕ) (j : ℤ) (y : ℝ) : (shellP m j).eval y = (cutP m 2).eval (y - (j : ℝ) / m) := by
  simp [shellP]

theorem natDegree_shellP {m : ℕ} (hm : 1 ≤ m) (j : ℤ) : (shellP m j).natDegree ≤ 4 * m := by
  refine natDegree_comp_le.trans ?_
  rw [natDegree_X_sub_C, mul_one]
  exact (natDegree_cutP hm).trans (by omega)

theorem shellP_mem {m : ℕ} (hm : 1 ≤ m) {j : ℤ} (hj : |(j : ℝ) / m| ≤ 1) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    (shellP m j).eval y ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : |y - (j : ℝ) / m| ≤ 2 := by
    have := abs_sub y ((j : ℝ) / m)
    linarith [abs_le.2 hy]
  obtain ⟨h2, h3⟩ := cutP_mem hm 2 h1
  rw [eval_shellP]
  exact ⟨sq_nonneg _, pow_le_one₀ h2 h3⟩

theorem shellP_le {m : ℕ} (hm : 1 ≤ m) {j : ℤ} (hj : |(j : ℝ) / m| ≤ 1) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) {R : ℝ} (hR : 1 ≤ R)
    (h : R ≤ |m * y - j|) : (shellP m j).eval y ^ 2 ≤ 256 / R * (1 / (m * y - j) ^ 2) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : |y - (j : ℝ) / m| ≤ 2 := by
    have := abs_sub y ((j : ℝ) / m)
    linarith [abs_le.2 hy]
  have h2 : (m : ℝ) * (y - (j : ℝ) / m) = m * y - j := by field_simp
  have hz : 0 < |m * y - j| := by linarith
  have h3 : y - (j : ℝ) / m ≠ 0 := fun h0 => by rw [← h2, h0, mul_zero, abs_zero] at hz; exact lt_irrefl _ hz
  have h4 := cutP_le hm 2 h1 h3
  have h5 := (cutP_mem hm 2 h1).1
  rw [eval_shellP]
  rw [h2] at h4
  set z := (m : ℝ) * y - j with hzd
  have hz2 : 0 < z ^ 2 := by rw [← sq_abs]; positivity
  have hzR : R ^ 2 ≤ z ^ 2 := by rw [← sq_abs z]; exact pow_le_pow_left₀ (by linarith) h 2
  calc (cutP m 2).eval (y - (j : ℝ) / m) ^ 2 ≤ ((4 / z ^ 2) ^ 2) ^ 2 := pow_le_pow_left₀ h5 h4 2
    _ = 256 / (z ^ 2) ^ 3 * (1 / z ^ 2) := by field_simp; norm_num
    _ ≤ 256 / R * (1 / z ^ 2) := by
        gcongr
        calc R ≤ R ^ 6 := le_self_pow₀ hR (by norm_num)
          _ = (R ^ 2) ^ 3 := by ring
          _ ≤ _ := by gcongr

theorem sum_shell_far {m : ℕ} (hm : 1 ≤ m) {F : Finset ℤ} (hF : ∀ j ∈ F, |(j : ℝ) / m| ≤ 1) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1)
    {R : ℝ} (hR : 1 ≤ R) (h : ∀ j ∈ F, R ≤ |m * y - j|) : ∑ j ∈ F, (shellP m j).eval y ^ 2 ≤ 1024 / R := by
  have hR0 : 0 < R := by linarith
  calc ∑ j ∈ F, (shellP m j).eval y ^ 2 ≤ ∑ j ∈ F, 256 / R * (1 / (m * y - j) ^ 2) :=
        Finset.sum_le_sum fun j hj => shellP_le hm (hF j hj) hy hR (h j hj)
    _ = 256 / R * ∑ j ∈ F, 1 / (m * y - j) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 256 / R * (4 / 1) := by
        gcongr
        exact sum_inv_sq_le le_rfl _ F fun j hj => hR.trans (h j hj)
    _ = 1024 / R := by ring

theorem sum_shell_all {m : ℕ} (hm : 1 ≤ m) {F : Finset ℤ} (hF : ∀ j ∈ F, |(j : ℝ) / m| ≤ 1) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ j ∈ F, (shellP m j).eval y ^ 2 ≤ 1027 := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not F fun j => (1 : ℝ) ≤ |m * y - j|]
  have h1 := sum_shell_far hm (F := F.filter fun j => (1 : ℝ) ≤ |m * y - j|) (fun j hj => hF j (Finset.mem_filter.1 hj).1) hy le_rfl
    fun j hj => (Finset.mem_filter.1 hj).2
  have h2 : ∑ j ∈ F.filter (fun j : ℤ => ¬(1 : ℝ) ≤ |m * y - j|), (shellP m j).eval y ^ 2 ≤ 3 := by
    have h3 : F.filter (fun j : ℤ => ¬(1 : ℝ) ≤ |m * y - j|) ⊆ Finset.Icc (⌊m * y⌋ - 1) (⌊m * y⌋ + 1) := by
      intro j hj
      have h4 := abs_lt.1 (not_le.1 (Finset.mem_filter.1 hj).2)
      have h5 := Int.floor_le (m * y)
      have h6 := Int.lt_floor_add_one (m * y)
      rw [Finset.mem_Icc]
      constructor
      · have : ((⌊m * y⌋ - 1 : ℤ) : ℝ) < j + 1 := by push_cast; linarith [h4.2]
        have : ⌊m * y⌋ - 1 < j + 1 := by exact_mod_cast this
        have : ((⌊m * y⌋ : ℤ) : ℝ) < j + 1 := by linarith [h4.2]
        have : ⌊m * y⌋ < j + 1 := by exact_mod_cast this
        omega
      · have : (j : ℝ) < ((⌊m * y⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith [h4.1]
        have : j < ⌊m * y⌋ + 2 := by exact_mod_cast this
        omega
    calc _ ≤ ∑ j ∈ F.filter (fun j : ℤ => ¬(1 : ℝ) ≤ |m * y - j|), (1 : ℝ) :=
          Finset.sum_le_sum fun j hj => (shellP_mem hm (hF j (Finset.mem_filter.1 hj).1) hy).2
      _ = (F.filter (fun j : ℤ => ¬(1 : ℝ) ≤ |m * y - j|)).card := by simp
      _ ≤ (Finset.Icc (⌊m * y⌋ - 1) (⌊m * y⌋ + 1)).card := by exact_mod_cast Finset.card_le_card h3
      _ = 3 := by rw [Int.card_Icc]; norm_num [show ⌊m * y⌋ + 1 + 1 - (⌊m * y⌋ - 1) = 3 by ring]
  linarith

/-- The grid points of the shell `u/2 ≤ |b| ≤ u`. -/
def shellJ (m : ℕ) (u : ℝ) : Finset ℤ := (Finset.Icc (-(m : ℤ)) m).filter fun j => u / 2 ≤ |(j : ℝ) / m| ∧ |(j : ℝ) / m| ≤ u

theorem mem_shellJ {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu : u ≤ 1) {j : ℤ} :
    j ∈ shellJ m u ↔ u / 2 ≤ |(j : ℝ) / m| ∧ |(j : ℝ) / m| ≤ u := by
  rw [shellJ, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := h.2.trans hu
  rw [abs_div, abs_of_pos hm0, div_le_one hm0, abs_le] at h1
  rw [Finset.mem_Icc]
  exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩

/-- Every point of the shell is near a grid point of the shell. -/
theorem exists_shellJ {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1) (hmu : 2 ≤ m * u) {y : ℝ} (h1 : u / 2 ≤ |y|) (h2 : |y| ≤ u) :
    ∃ j ∈ shellJ m u, |y - (j : ℝ) / m| ≤ 2 / m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  -- first for a positive point
  have key : ∀ y : ℝ, 0 < y → u / 2 ≤ y → y ≤ u → ∃ j : ℤ, u / 2 ≤ (j : ℝ) / m ∧ (j : ℝ) / m ≤ u ∧ |y - (j : ℝ) / m| ≤ 2 / m := by
    intro y hy h1 h2
    have h3 := Int.floor_le (m * y)
    have h4 := Int.lt_floor_add_one (m * y)
    by_cases h : u / 2 ≤ ((⌊m * y⌋ : ℤ) : ℝ) / m
    · refine ⟨⌊m * y⌋, h, ?_, ?_⟩
      · rw [div_le_iff₀ hm0]; nlinarith
      · rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, ← add_div, le_div_iff₀ hm0, neg_add_eq_sub, ← sub_div, div_le_iff₀ hm0]
        constructor <;> linarith
    · rw [not_le, div_lt_iff₀ hm0] at h
      refine ⟨⌊m * y⌋ + 1, ?_, ?_, ?_⟩
      · rw [le_div_iff₀ hm0]; push_cast; nlinarith
      · rw [div_le_iff₀ hm0]; push_cast; nlinarith
      · push_cast
        rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, ← add_div, le_div_iff₀ hm0, neg_add_eq_sub, ← sub_div, div_le_iff₀ hm0]
        constructor <;> linarith
  rcases le_total 0 y with h0 | h0
  · rw [abs_of_nonneg h0] at h1 h2
    obtain ⟨j, a, b, c⟩ := key y (by linarith) h1 h2
    have : 0 ≤ (j : ℝ) / m := by linarith
    exact ⟨j, (mem_shellJ hm hu).2 (by rw [abs_of_nonneg this]; exact ⟨a, b⟩), c⟩
  · rw [abs_of_nonpos h0] at h1 h2
    obtain ⟨j, a, b, c⟩ := key (-y) (by linarith) h1 h2
    have : 0 ≤ (j : ℝ) / m := by linarith
    refine ⟨-j, (mem_shellJ hm hu).2 ?_, ?_⟩
    · push_cast
      rw [neg_div, abs_neg, abs_of_nonneg this]
      exact ⟨a, b⟩
    · push_cast
      rw [neg_div, ← abs_neg]
      convert c using 2
      ring

/-- At most three dyadic shells are near a given point. -/
theorem card_near_shells {ε₁ : ℝ} (hε₁ : 0 < ε₁) (y : ℝ) (K : ℕ) :
    (((Finset.range K).filter fun k : ℕ => ε₁ / 2 ^ k / 4 < |y| ∧ |y| < 2 * (ε₁ / 2 ^ k)).card : ℝ) ≤ 3 := by
  set F := (Finset.range K).filter fun k : ℕ => ε₁ / 2 ^ k / 4 < |y| ∧ |y| < 2 * (ε₁ / 2 ^ k) with hF
  rcases F.eq_empty_or_nonempty with h | h
  · rw [h]; simp
  have h1 : F ⊆ Finset.Ico (F.min' h) (F.min' h + 3) := fun k hk => by
    rw [Finset.mem_Ico]
    refine ⟨Finset.min'_le _ _ hk, ?_⟩
    obtain ⟨-, a1, -⟩ := Finset.mem_filter.1 (Finset.min'_mem F h)
    obtain ⟨-, -, b2⟩ := Finset.mem_filter.1 hk
    by_contra hlt
    rw [not_lt] at hlt
    set k₀ := F.min' h
    have h2 : (2 : ℝ) ^ (k₀ + 3) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hlt
    have h3 : ε₁ / 2 ^ k ≤ ε₁ / 2 ^ (k₀ + 3) := by gcongr
    have h4 : ε₁ / 2 ^ (k₀ + 3) = ε₁ / 2 ^ k₀ / 8 := by rw [pow_add]; field_simp; norm_num
    linarith
  have h2 := Finset.card_le_card h1
  rw [Nat.card_Ico] at h2
  exact_mod_cast (by omega : F.card ≤ 3)

/-- The sums over all shells. `G k` is a set of windows of the shell `k`. If the sum over each `G k` is at most `B` at `y`, the
sum over all shells is at most `3 B + 4096 K/A'`. -/
theorem sum_shells_le {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ 1) (K : ℕ) (m : ℕ → ℕ) (hm : ∀ k < K, 1 ≤ m k) {A' : ℝ}
    (hA : ∀ k < K, A' ≤ m k * (ε₁ / 2 ^ k)) (hA4 : 4 ≤ A') {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1)
    (G : ∀ _ : ℕ, Finset ℤ) (hG : ∀ k, G k ⊆ shellJ (m k) (ε₁ / 2 ^ k)) {B : ℝ}
    (hB : ∀ k < K, ∑ j ∈ G k, (shellP (m k) j).eval y ^ 2 ≤ B) (hB0 : 0 ≤ B) :
    ∑ k ∈ Finset.range K, ∑ j ∈ G k, (shellP (m k) j).eval y ^ 2 ≤ 3 * B + K * (4096 / A') := by
  have hu : ∀ k : ℕ, 0 < ε₁ / 2 ^ k ∧ ε₁ / 2 ^ k ≤ 1 := fun k =>
    ⟨by positivity, (div_le_self hε₁.le (one_le_pow₀ (by norm_num))).trans hε⟩
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range K) fun k : ℕ => ε₁ / 2 ^ k / 4 < |y| ∧ |y| < 2 * (ε₁ / 2 ^ k)]
  refine add_le_add ?_ ?_
  · refine (Finset.sum_le_sum fun k hk => hB k (Finset.mem_range.1 (Finset.mem_filter.1 hk).1)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_near_shells hε₁ y K) hB0
  · refine (Finset.sum_le_sum (g := fun _ => 4096 / A') fun k hk => ?_).trans ?_
    · obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
      have hkK := Finset.mem_range.1 hk1
      have hm0 : (0 : ℝ) < m k := by exact_mod_cast hm k hkK
      set u := ε₁ / 2 ^ k with hud
      have hAu := hA k hkK
      have h1 : ∀ j ∈ G k, u / 2 ≤ |(j : ℝ) / m k| ∧ |(j : ℝ) / m k| ≤ u := fun j hj =>
        (mem_shellJ (hm k hkK) (hu k).2).1 (hG k hj)
      refine (sum_shell_far (hm k hkK) (fun j hj => (h1 j hj).2.trans (hu k).2) hy (R := A' / 4) (by linarith) fun j hj => ?_).trans
        (le_of_eq (by field_simp; norm_num))
      have h2 : u / 4 ≤ |y - (j : ℝ) / m k| := by
        by_cases h3 : u / 4 < |y|
        · have h4 : 2 * u ≤ |y| := not_lt.1 fun h => hk2 ⟨h3, h⟩
          have := abs_sub_abs_le_abs_sub y ((j : ℝ) / m k)
          linarith [(h1 j hj).2, (hu k).1]
        · have := abs_sub_abs_le_abs_sub ((j : ℝ) / m k) y
          rw [abs_sub_comm] at this
          linarith [(h1 j hj).1, not_lt.1 h3]
      have h5 : (m k : ℝ) * y - j = m k * (y - (j : ℝ) / m k) := by field_simp
      rw [h5, abs_mul, abs_of_pos hm0]
      calc A' / 4 ≤ m k * u / 4 := by linarith
        _ = m k * (u / 4) := by ring
        _ ≤ _ := by gcongr
    · rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])

end

end ExponentialWindow
