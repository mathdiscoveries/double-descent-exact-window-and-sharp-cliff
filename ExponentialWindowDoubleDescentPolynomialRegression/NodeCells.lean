/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.CellTaylor
public import ExponentialWindowDoubleDescentPolynomialRegression.NodeFacts

/-!
# The sum of a truncated logarithm over the nodes

The written proof's Lemma 13. The nodes halve the masses of the cells `[z_l, z_{l+1}]` of mass `1/N`; under the closed
rule the two end nodes are ends of cells of mass `1/(2N)`. In `NodeProd.lean` it follows for large `n` that the sum of
`log max(|x-x_l|, δ)` over the nodes, with `δ` a constant over `N`, differs from `N ∫ log max(|x-t|, δ) ρ dt` by at
most a small multiple of `log n` plus a constant, for `|x| ≤ 1/4`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

variable {r : ℝ → ℝ} (hr : IsDesign r)

theorem half_level_mem (closed : Bool) {n : ℕ} (l : ℕ) : min 1 (max 0 (level closed n l - 1 / (2 * levN closed n))) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

include hr

/-- The ends of the cells. -/
theorem exists_cell_points {closed : Bool} {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : IsNodes r closed n x) :
    ∃ z : ℕ → ℝ, (∀ l, z l ∈ Set.Icc (-1 : ℝ) 1) ∧ z 0 = -1 ∧ z n = 1 ∧ ∀ i : Fin n, z i ≤ x i ∧ x i ≤ z (i + 1) ∧
      (cdf r (x i) - cdf r (z i) ≤ 1 / (2 * levN closed n) ∧ (cdf r (x i) - cdf r (z i) = 1 / (2 * levN closed n) ∨ x i = -1)) ∧
      (cdf r (z (i + 1)) - cdf r (x i) ≤ 1 / (2 * levN closed n) ∧ (cdf r (z (i + 1)) - cdf r (x i) = 1 / (2 * levN closed n) ∨ x i = 1)) := by
  choose z hz1 hz2 using fun l => hr.surjOn_cdf (half_level_mem closed (n := n) l)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : 0 < levN closed n := by have := (levN_bounds closed n).1; linarith
  have hmono := hr.strictMonoOn_cdf
  have hm1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  refine ⟨z, hz1, ?_, ?_, fun i => ?_⟩
  · refine hmono.injOn (hz1 0) hm1 ?_
    rw [hz2, cdf_neg_one]
    have : level closed n 0 - 1 / (2 * levN closed n) ≤ 0 := by
      cases closed
      · simp only [level, levN]; norm_num [div_div, mul_comm]
      · simp only [level, levN, ite_true]
        have : (0 : ℝ) < n - 1 := by linarith
        have : 0 < 1 / (2 * ((n : ℝ) - 1)) := by positivity
        simp only [Nat.cast_zero, zero_div]
        linarith
    rw [max_eq_left this]; norm_num
  · refine hmono.injOn (hz1 n) h1 ?_
    rw [hz2, hr.cdf_one]
    have : 1 ≤ level closed n n - 1 / (2 * levN closed n) := by
      cases closed
      · simp only [level, levN, Bool.false_eq_true, ite_false]
        have : ((n : ℝ) + 1 / 2) / n - 1 / (2 * n) = 1 := by field_simp; ring
        linarith
      · simp only [level, levN, ite_true]
        have h3 : (0 : ℝ) < n - 1 := by linarith
        have : (n : ℝ) / (n - 1) - 1 / (2 * (n - 1)) = 1 + 1 / (2 * (n - 1)) := by field_simp; ring
        have : 0 < 1 / (2 * ((n : ℝ) - 1)) := by positivity
        linarith
    rw [max_eq_right (by linarith), min_eq_left this]
  · obtain ⟨hxi, hxl⟩ := isNodes_iff.1 hx i
    have hl := level_mem_Icc closed hn i.2
    have hstep : level closed n (i + 1 : ℕ) - 1 / (2 * levN closed n) = level closed n i + 1 / (2 * levN closed n) := by
      have := level_sub (closed := closed) (n := n) i (i + 1)
      push_cast at this
      have h2 : ((i : ℝ) + 1 - i) / levN closed n = 2 * (1 / (2 * levN closed n)) := by field_simp; ring
      linarith
    set e := 1 / (2 * levN closed n) with he
    have he0 : 0 < e := by positivity
    have a1 : cdf r (z i) = max 0 (level closed n i - e) := by
      rw [hz2, min_eq_right (max_le (by norm_num) (by linarith [hl.2]))]
    have a2 : cdf r (z (i + 1)) = min 1 (level closed n i + e) := by
      rw [hz2, hstep, max_eq_right (by linarith [hl.1])]
    refine ⟨(hmono.le_iff_le (hz1 _) hxi).1 ?_, (hmono.le_iff_le hxi (hz1 _)).1 ?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [a1, hxl]; exact max_le hl.1 (by linarith)
    · rw [a2, hxl]; exact le_min hl.2 (by linarith)
    · rw [a1, hxl]; linarith [le_max_right 0 (level closed n i - e)]
    · rw [a1, hxl]
      by_cases h : 0 ≤ level closed n i - e
      · left; rw [max_eq_right h]; ring
      · right
        -- a node below half a cell is the left end
        refine hmono.injOn hxi hm1 ?_
        rw [hxl, cdf_neg_one]
        cases closed
        · exfalso; apply h
          have : level false n i - e = (i : ℝ) / n := by
            rw [he]; simp only [level, levN, Bool.false_eq_true, ite_false]; field_simp; ring
          rw [this]; positivity
        · have h3 : (0 : ℝ) < n - 1 := by linarith
          have h4 : level true n i - e = ((i : ℝ) - 1 / 2) / (n - 1) := by
            rw [he]; simp only [level, levN, ite_true]; field_simp
          rw [h4, not_le, div_lt_iff₀ h3, zero_mul] at h
          have h5 : (i : ℕ) = 0 := by
            by_contra h6
            have : (1 : ℝ) ≤ (i : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h6
            linarith
          rw [level, ite_eq_left rfl, h5, Nat.cast_zero, zero_div]
    · rw [a2, hxl]; linarith [min_le_right 1 (level closed n i + e)]
    · rw [a2, hxl]
      by_cases h : level closed n i + e ≤ 1
      · left; rw [min_eq_right h]; ring
      · right
        refine hmono.injOn hxi h1 ?_
        rw [hxl, hr.cdf_one]
        have hi1 : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.2
        cases closed
        · exfalso; apply h
          have : level false n i + e = ((i : ℝ) + 1) / n := by
            rw [he]; simp only [level, levN, Bool.false_eq_true, ite_false]; field_simp; ring
          rw [this, div_le_one (by linarith)]; exact hi1
        · have h3 : (0 : ℝ) < n - 1 := by linarith
          have h4 : level true n i + e = ((i : ℝ) + 1 / 2) / (n - 1) := by
            rw [he]; simp only [level, levN, ite_true]; field_simp
          rw [h4, not_le, lt_div_iff₀ h3, one_mul] at h
          have h5 : (i : ℕ) + 1 = n := by
            by_contra h6
            have h7 : (i : ℕ) + 2 ≤ n := by have := i.2; omega
            have : ((i : ℕ) : ℝ) + 2 ≤ n := by exact_mod_cast h7
            linarith
          have h6 : ((i : ℕ) : ℝ) = n - 1 := by
            have : (((i : ℕ) + 1 : ℕ) : ℝ) = n := congrArg Nat.cast h5
            push_cast at this; linarith
          rw [level, ite_eq_left rfl, h6, div_self h3.ne']

omit hr in
theorem flog_lipschitz {δ : ℝ} (hδ : 0 < δ) (x s t : ℝ) : |flog δ x s - flog δ x t| ≤ |s - t| / δ := by
  rcases le_total s t with h | h
  · rw [flog_eq hδ x h, sub_sub_cancel_left, abs_neg, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / δ) fun v _ => ?_).trans (le_of_eq ?_)
    · rw [Real.norm_eq_abs]; exact dflog_bound hδ x v
    · rw [abs_sub_comm]; ring
  · rw [flog_eq hδ x h, sub_sub_cancel, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / δ) fun v _ => ?_).trans (le_of_eq ?_)
    · rw [Real.norm_eq_abs]; exact dflog_bound hδ x v
    · ring

/-- The error of a cell from the variation of the function on it. -/
theorem cell_crude {a b c B : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) (hab : a ≤ b) {g : ℝ → ℝ}
    (h : ∀ t ∈ Set.Icc a b, |g c - g t| ≤ B) : |∫ t in a..b, (g c - g t) * rho r t| ≤ B * (cdf r b - cdf r a) := by
  rw [← Real.norm_eq_abs, hr.cdf_sub ha hb, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ ((hr.intervalIntegrable ha hb).const_mul B)
  have h1 : ∀ᵐ t : ℝ, t ≠ -1 := Measure.ae_ne volume _
  have h2 : ∀ᵐ t : ℝ, t ≠ 1 := Measure.ae_ne volume _
  filter_upwards [h1, h2] with t a1 a2 ht
  have h0 : 0 < rho r t := hr.rho_pos ⟨ha.1.trans_lt ht.1, lt_of_le_of_ne (ht.2.trans hb.2) a2⟩
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h0]
  exact mul_le_mul_of_nonneg_right (h t (Set.Ioc_subset_Icc_self ht)) h0.le

end

end ExponentialWindow
