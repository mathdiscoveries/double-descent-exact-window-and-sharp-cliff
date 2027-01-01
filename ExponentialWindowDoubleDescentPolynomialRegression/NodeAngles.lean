/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.NodeFacts
public import ExponentialWindowDoubleDescentPolynomialRegression.Examples

/-!
# The angles of the nodes

For `x = cos θ` the mass of `ρ = r η` between two points is the integral of `r(cos θ)/π` over the angles.
So the distance of two angles is at least their mass, multiplied by `π/γ₊`. This is the gap used in Lemma
4 of the written proof.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-- `N = n - 1` under the closed rule and `N = n` under the open rule. -/
def levN (closed : Bool) (n : ℕ) : ℝ := if closed = true then (n : ℝ) - 1 else n

theorem levN_bounds (closed : Bool) (n : ℕ) : (n : ℝ) - 1 ≤ levN closed n ∧ levN closed n ≤ n := by
  unfold levN
  split_ifs <;> constructor <;> linarith

theorem level_sub {closed : Bool} {n : ℕ} (i j : ℕ) :
    level closed n j - level closed n i = ((j : ℝ) - i) / levN closed n := by
  unfold level levN
  split_ifs <;> ring

theorem integral_arcsine_between {a b : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1)
    (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ t in a..b, arcsine t = (Real.arccos a - Real.arccos b) / Real.pi := by
  have h1 := integral_arcsine_to ha
  have h2 := integral_arcsine_to hb
  have hi : ∀ c ∈ Set.Icc (-1 : ℝ) 1, IntervalIntegrable arcsine volume (-1) c := fun c hc =>
    intervalIntegrable_arcsine.mono_set (by
      rw [Set.uIcc_of_le hc.1, Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc_right hc.2)
  rw [← intervalIntegral.integral_interval_sub_left (hi b hb) (hi a ha), h1, h2]
  have := Real.pi_pos
  rw [Real.arccos, Real.arccos]
  field_simp
  ring

section

variable {r : ℝ → ℝ} (hr : IsDesign r)

include hr

theorem cdf_sub_le {a b M : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hM : ∀ t ∈ Set.Icc a b, r t ≤ M) :
    cdf r b - cdf r a ≤ M * ((Real.arccos a - Real.arccos b) / Real.pi) := by
  have ha' : a ∈ Set.Icc (-1 : ℝ) 1 := ⟨ha, hab.trans hb⟩
  have hb' : b ∈ Set.Icc (-1 : ℝ) 1 := ⟨ha.trans hab, hb⟩
  rw [hr.cdf_sub ha' hb', ← integral_arcsine_between ha' hb', ← intervalIntegral.integral_const_mul]
  have hs : Set.uIcc a b ⊆ Set.uIcc (-1 : ℝ) 1 := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc ha hb
  refine intervalIntegral.integral_mono_on_of_le_Ioo hab (hr.intervalIntegrable ha' hb')
    ((intervalIntegrable_arcsine.mono_set hs).const_mul _) fun t ht => ?_
  exact mul_le_mul_of_nonneg_right (hM t ⟨ht.1.le, ht.2.le⟩)
    (arcsine_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩).le

theorem le_cdf_sub {a b M : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hM : ∀ t ∈ Set.Icc a b, M ≤ r t) :
    M * ((Real.arccos a - Real.arccos b) / Real.pi) ≤ cdf r b - cdf r a := by
  have ha' : a ∈ Set.Icc (-1 : ℝ) 1 := ⟨ha, hab.trans hb⟩
  have hb' : b ∈ Set.Icc (-1 : ℝ) 1 := ⟨ha.trans hab, hb⟩
  rw [hr.cdf_sub ha' hb', ← integral_arcsine_between ha' hb', ← intervalIntegral.integral_const_mul]
  have hs : Set.uIcc a b ⊆ Set.uIcc (-1 : ℝ) 1 := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc ha hb
  refine intervalIntegral.integral_mono_on_of_le_Ioo hab
    ((intervalIntegrable_arcsine.mono_set hs).const_mul _) (hr.intervalIntegrable ha' hb') fun t ht => ?_
  exact mul_le_mul_of_nonneg_right (hM t ⟨ht.1.le, ht.2.le⟩)
    (arcsine_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩).le

variable {closed : Bool} {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : IsNodes r closed n x)

include hn hx

/-- The angles of nodes at which `r ≤ M` in between. -/
theorem angle_gap {M : ℝ} (hM0 : 0 < M) {i j : Fin n} (hij : i < j)
    (hM : ∀ t ∈ Set.Icc (x i) (x j), r t ≤ M) :
    Real.pi * ((j : ℝ) - i) / (n * M) ≤ Real.arccos (x i) - Real.arccos (x j) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := cdf_sub_le hr (hx i).1.1 (hx.strictMono hr hn hij).le (hx j).1.2 hM
  have h2 : cdf r (x j) - cdf r (x i) = level closed n j - level closed n i := by
    rw [(isNodes_iff.1 hx i).2, (isNodes_iff.1 hx j).2]
  have h3 : ((j : ℝ) - i) / n ≤ level closed n j - level closed n i := by
    rw [level_sub]
    have h4 : (i : ℝ) < j := by exact_mod_cast hij
    obtain ⟨h5, h6⟩ := levN_bounds closed n
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) h6
  have h5 := (h3.trans (le_of_eq h2.symm)).trans h1
  have hpi := Real.pi_pos
  rw [div_le_iff₀ (by positivity)] at h5 ⊢
  calc Real.pi * ((j : ℝ) - i) ≤ Real.pi *
        (M * ((Real.arccos (x i) - Real.arccos (x j)) / Real.pi) * n) := by gcongr
    _ = _ := by field_simp

theorem abs_angle_gap (i j : Fin n) :
    Real.pi * |(j : ℝ) - i| / (n * ratioMax r) ≤ |Real.arccos (x i) - Real.arccos (x j)| := by
  have hM : 0 < ratioMax r := by linarith [hr.one_le_ratioMax]
  rcases lt_trichotomy i j with h | rfl | h
  · have h1 := angle_gap hr hn hx hM h fun t ht => hr.le_ratioMax
      ⟨(hx i).1.1.trans ht.1, ht.2.trans (hx j).1.2⟩
    have h2 : (i : ℝ) < j := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]
    exact h1.trans (le_abs_self _)
  · simp
  · have h1 := angle_gap hr hn hx hM h fun t ht => hr.le_ratioMax
      ⟨(hx j).1.1.trans ht.1, ht.2.trans (hx i).1.2⟩
    have h2 : (j : ℝ) < i := by exact_mod_cast h
    rw [abs_sub_comm, abs_of_pos (by linarith), abs_sub_comm (Real.arccos _)]
    exact h1.trans (le_abs_self _)

/-- The distance of an angle to `0` and to `π`, if `r ≤ M` in between. -/
theorem angle_end {M : ℝ} (hM0 : 0 < M) (i : Fin n) :
    ((∀ t ∈ Set.Icc (-1) (x i), r t ≤ M) → Real.arccos (x i) ≠ Real.pi →
        Real.pi / (n * M) ≤ 2 * (Real.pi - Real.arccos (x i))) ∧
      ((∀ t ∈ Set.Icc (x i) 1, r t ≤ M) → Real.arccos (x i) ≠ 0 →
        Real.pi / (n * M) ≤ 2 * Real.arccos (x i)) := by
  have hpi := Real.pi_pos
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl := (isNodes_iff.1 hx i).2
  have hi1 : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have key : ∀ {A m : ℝ}, 1 / (2 * (n : ℝ)) ≤ m → m ≤ M * (A / Real.pi) →
      Real.pi / (n * M) ≤ 2 * A := fun {A m} h1 h2 => by
    have h3 := h1.trans h2
    rw [div_le_iff₀ (by positivity)] at h3 ⊢
    calc Real.pi = Real.pi * 1 := (mul_one _).symm
      _ ≤ Real.pi * (M * (A / Real.pi) * (2 * n)) := by gcongr
      _ = _ := by field_simp
  constructor
  · intro hM hne
    have h1 := cdf_sub_le hr le_rfl (hx i).1.1 (hx i).1.2 hM
    rw [Real.arccos_neg_one, cdf_neg_one, sub_zero, hl] at h1
    refine key ?_ h1
    have h2 : level closed n i ≠ 0 := fun h => hne (by
      rw [← Real.arccos_neg_one]
      congr 1
      refine hr.strictMonoOn_cdf.injOn (hx i).1 (by norm_num) ?_
      rw [hl, h, cdf_neg_one])
    unfold level at h2 ⊢
    split_ifs at h2 ⊢ with hc
    · have h3 : (1 : ℝ) ≤ (i : ℕ) := by
        have : (i : ℕ) ≠ 0 := fun h => h2 (by rw [h]; simp)
        exact_mod_cast Nat.one_le_iff_ne_zero.2 this
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
    · rw [div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
  · intro hM hne
    have h1 := cdf_sub_le hr (hx i).1.1 (hx i).1.2 le_rfl hM
    rw [Real.arccos_one, sub_zero, hr.cdf_one, hl] at h1
    refine key ?_ h1
    have h2 : level closed n i ≠ 1 := fun h => hne (by
      rw [← Real.arccos_one]
      congr 1
      refine hr.strictMonoOn_cdf.injOn (hx i).1 (by norm_num) ?_
      rw [hl, h, hr.cdf_one])
    unfold level at h2 ⊢
    split_ifs at h2 ⊢ with hc
    · have h3 : ((i : ℕ) : ℝ) + 2 ≤ n := by
        have : (i : ℕ) + 1 ≠ n := fun h => h2 (by
          have h' : ((i : ℕ) : ℝ) + 1 = n := by exact_mod_cast h
          rw [div_eq_one_iff_eq (by linarith)]
          linarith)
        have h4 := i.2
        exact_mod_cast (by omega : (i : ℕ) + 2 ≤ n)
      rw [one_sub_div (by linarith), div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
    · rw [one_sub_div (by linarith), div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith

end

end ExponentialWindow
