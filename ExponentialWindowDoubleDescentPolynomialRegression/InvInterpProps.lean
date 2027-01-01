/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Weights

/-!
# Properties of the function `v`

The function `v` is the largest of its linear pieces. So it is nonincreasing on `[1, ∞)`, it has
Lipschitz constant `1`, and `0 ≤ v ≤ 1` with `v(m) < 1` for `m > 1`. Adapted from the Lean package of
our earlier result on equispaced nodes.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-- The linear piece of `v` on `[k, k + 1]`, continued to all real numbers. -/
def linePiece (k : ℕ) (m : ℝ) : ℝ := (2 * k + 1 - m) / (k * (k + 1))

theorem floor_facts_ge_one {m : ℝ} (hm : 1 ≤ m) :
    1 ≤ ⌊m⌋₊ ∧ (⌊m⌋₊ : ℝ) ≤ m ∧ m < ⌊m⌋₊ + 1 ∧ (1 : ℝ) ≤ ⌊m⌋₊ := by
  have h3 : 1 ≤ ⌊m⌋₊ := Nat.le_floor (by exact_mod_cast hm)
  exact ⟨h3, Nat.floor_le (zero_le_one.trans hm), Nat.lt_floor_add_one m, by exact_mod_cast h3⟩

theorem invInterp_eq_linePiece {m : ℝ} (hm : 1 ≤ m) : invInterp m = linePiece ⌊m⌋₊ m := by
  obtain ⟨-, -, -, h4⟩ := floor_facts_ge_one hm
  have h : (⌊m⌋ : ℝ) = ⌊m⌋₊ := by
    exact_mod_cast (Int.natCast_floor_eq_floor (zero_le_one.trans hm)).symm
  have h5 : (⌊m⌋₊ : ℝ) ≠ 0 := by linarith
  have h6 : (⌊m⌋₊ : ℝ) + 1 ≠ 0 := by linarith
  rw [invInterp, h, linePiece]
  field_simp
  ring

theorem linePiece_le {m : ℝ} (hm : 1 ≤ m) {j : ℕ} (hj : 1 ≤ j) : linePiece j m ≤ invInterp m := by
  obtain ⟨h1, h2, h3, h4⟩ := floor_facts_ge_one hm
  rw [invInterp_eq_linePiece hm, linePiece, linePiece]
  set k := ⌊m⌋₊
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  -- the inequality at the two end points of `[k, k + 1]`
  have h5 : (0 : ℝ) ≤ ((j : ℝ) - k) * (j - k + 1) := by
    rcases le_or_gt k j with h | h
    · have : (k : ℝ) ≤ j := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
    · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have h6 : (0 : ℝ) ≤ ((j : ℝ) - k) * (j - k - 1) := by
    rcases le_or_gt j k with h | h
    · have : (j : ℝ) ≤ k := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  have e : (2 * (k : ℝ) + 1 - m) * (j * (j + 1)) - (2 * j + 1 - m) * (k * (k + 1)) =
      (k + 1 - m) * ((k + 1) * (((j : ℝ) - k) * (j - k + 1))) +
        (m - k) * (k * (((j : ℝ) - k) * (j - k - 1))) := by ring
  have h7 : 0 ≤ (k + 1 - m) * ((k + 1) * (((j : ℝ) - k) * (j - k + 1))) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) h5)
  have h8 : 0 ≤ (m - k) * (k * (((j : ℝ) - k) * (j - k - 1))) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) h6)
  linarith

theorem invInterp_anti {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : invInterp b ≤ invInterp a := by
  obtain ⟨h1, -, -, h4⟩ := floor_facts_ge_one (ha.trans hab)
  rw [invInterp_eq_linePiece (ha.trans hab)]
  refine le_trans ?_ (linePiece_le ha h1)
  rw [linePiece, linePiece]
  gcongr

theorem invInterp_sub_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    invInterp a ≤ invInterp b + (b - a) := by
  obtain ⟨h1, -, -, h4⟩ := floor_facts_ge_one ha
  have h2 := linePiece_le (ha.trans hab) h1
  rw [invInterp_eq_linePiece ha]
  refine le_trans ?_ (add_le_add_left h2 _)
  rw [linePiece, linePiece, ← sub_le_iff_le_add', ← sub_div]
  have h5 : (0 : ℝ) < ⌊a⌋₊ * (⌊a⌋₊ + 1) := by positivity
  rw [div_le_iff₀ h5]
  have h6 : 0 ≤ (b - a) * ((⌊a⌋₊ : ℝ) * (⌊a⌋₊ + 1) - 1) :=
    mul_nonneg (by linarith) (by nlinarith)
  linarith

theorem invInterp_nonneg {m : ℝ} (hm : 1 ≤ m) : 0 ≤ invInterp m := by
  obtain ⟨-, h2, h3, h4⟩ := floor_facts_ge_one hm
  rw [invInterp_eq_linePiece hm, linePiece]
  exact div_nonneg (by linarith) (by positivity)

theorem invInterp_lt_one {m : ℝ} (hm : 1 < m) : invInterp m < 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := floor_facts_ge_one hm.le
  rw [invInterp_eq_linePiece hm.le, linePiece, div_lt_one (by positivity)]
  nlinarith

theorem invInterp_le_one {m : ℝ} (hm : 1 ≤ m) : invInterp m ≤ 1 := by
  rcases hm.eq_or_lt with rfl | h
  · simp [invInterp]
  · exact (invInterp_lt_one h).le

end ExponentialWindow
