/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Jackson

/-!
# Polynomial cut-offs at a point

`cutP m K` is the polynomial `(F_m(1 - y²/2)/m²)^K`, `m ≥ 1`, where `F_m` is the polynomial of the Fejér kernel. On
`[-2, 2]` it has values in `[0, 1]`, it is bounded below for `|y| ≤ 2/m`, and it is at most
`(4/(m² y²))^K`. Its degree is at most `2 (m - 1) K`. These are the cut-offs of section 6.3 of the written
proof (there on the circle), and the factor `D` of section 6.4 (there a Chebyshev polynomial).
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

def cutP (m K : ℕ) : ℝ[X] := (C (1 / (m : ℝ) ^ 2) * (fejP m).comp (1 - C (1 / 2) * X ^ 2)) ^ K

theorem eval_cutP (m K : ℕ) (y : ℝ) :
    (cutP m K).eval y = (1 / (m : ℝ) ^ 2 * (fejP m).eval (1 - 1 / 2 * y ^ 2)) ^ K := by
  simp [cutP]

theorem natDegree_cutP {m K : ℕ} (hm : 1 ≤ m) : (cutP m K).natDegree ≤ 2 * (m - 1) * K := by
  have h1 := natDegree_fejP m hm
  have h2 : (1 - C (1 / 2 : ℝ) * X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree
  have h3 : ((fejP m).comp (1 - C (1 / 2) * X ^ 2)).natDegree ≤ (m - 1) * 2 :=
    natDegree_comp_le.trans (Nat.mul_le_mul (by omega) h2)
  have h4 : (C (1 / (m : ℝ) ^ 2) * (fejP m).comp (1 - C (1 / 2) * X ^ 2)).natDegree ≤ (m - 1) * 2 :=
    (natDegree_C_mul_le _ _).trans h3
  refine natDegree_pow_le.trans ?_
  calc K * _ ≤ K * ((m - 1) * 2) := Nat.mul_le_mul_left _ h4
    _ = _ := by ring

theorem exists_cut_angle {y : ℝ} (hy : |y| ≤ 2) : ∃ u : ℝ, Real.cos u = 1 - 1 / 2 * y ^ 2 ∧ Real.sin (u / 2) = |y| / 2 ∧
    0 ≤ u ∧ u ≤ Real.pi / 2 * |y| := by
  have h0 := abs_nonneg y
  refine ⟨2 * Real.arcsin (|y| / 2), ?_, ?_, ?_, ?_⟩
  · rw [Real.cos_two_mul, Real.cos_arcsin, Real.sq_sqrt (by nlinarith), div_pow, sq_abs]
    ring
  · rw [mul_div_cancel_left₀ _ (two_ne_zero), Real.sin_arcsin (by linarith) (by linarith)]
  · have := Real.arcsin_nonneg.2 (show 0 ≤ |y| / 2 by positivity)
    linarith
  · have h1 : Real.arcsin (|y| / 2) ∈ Set.Icc 0 (Real.pi / 2) :=
      ⟨Real.arcsin_nonneg.2 (by positivity), Real.arcsin_le_pi_div_two _⟩
    have h2 := Real.mul_le_sin h1.1 h1.2
    rw [Real.sin_arcsin (by linarith) (by linarith)] at h2
    have hpi := Real.pi_pos
    have h3 : Real.arcsin (|y| / 2) = Real.pi / 2 * (2 / Real.pi * Real.arcsin (|y| / 2)) := by field_simp
    rw [h3]
    nlinarith

theorem cut_base {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : |y| ≤ 2) :
    0 ≤ (fejP m).eval (1 - 1 / 2 * y ^ 2) ∧ (fejP m).eval (1 - 1 / 2 * y ^ 2) ≤ (m : ℝ) ^ 2 ∧
      (y ≠ 0 → (fejP m).eval (1 - 1 / 2 * y ^ 2) ≤ 4 / y ^ 2) ∧
      (|y| ≤ 2 / m → (2 * m / Real.pi) ^ 2 ≤ (fejP m).eval (1 - 1 / 2 * y ^ 2)) := by
  have hpi := Real.pi_pos
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  -- first for `y ≠ 0`
  have h1 : ∀ y : ℝ, |y| ≤ 2 → y ≠ 0 → 0 ≤ (fejP m).eval (1 - 1 / 2 * y ^ 2) ∧
      (fejP m).eval (1 - 1 / 2 * y ^ 2) ≤ (m : ℝ) ^ 2 ∧ (fejP m).eval (1 - 1 / 2 * y ^ 2) ≤ 4 / y ^ 2 ∧
      (|y| ≤ 2 / m → (2 * m / Real.pi) ^ 2 ≤ (fejP m).eval (1 - 1 / 2 * y ^ 2)) := by
    intro y hy h0
    obtain ⟨u, hu1, hu2, hu3, hu4⟩ := exists_cut_angle hy
    have hy0 := abs_pos.2 h0
    have hs : Real.sin (u / 2) ≠ 0 := by rw [hu2]; positivity
    rw [← hu1]
    refine ⟨fejP_nonneg m hs, fejP_le_sq m hs, ?_, fun h => ?_⟩
    · refine (fejP_le_div m hs).trans (le_of_eq ?_)
      rw [hu2, div_pow, sq_abs]
      field_simp
      norm_num
    · refine fejP_ge m hm (lt_of_le_of_ne hu3 fun h2 => hs ?_) (hu4.trans ?_)
      · rw [← h2]; simp
      · calc Real.pi / 2 * |y| ≤ Real.pi / 2 * (2 / m) := by gcongr
          _ = Real.pi / m := by field_simp
  by_cases h0 : y = 0
  · have hc : Tendsto (fun y : ℝ => (fejP m).eval (1 - 1 / 2 * y ^ 2)) (𝓝[≠] 0) (𝓝 ((fejP m).eval (1 - 1 / 2 * y ^ 2))) := by
      have : Continuous fun y : ℝ => (fejP m).eval (1 - 1 / 2 * y ^ 2) := by fun_prop
      rw [h0]
      exact this.continuousAt.continuousWithinAt
    have hev : ∀ᶠ y : ℝ in 𝓝[≠] 0, |y| ≤ 2 / m ∧ |y| ≤ 2 ∧ y ≠ 0 := by
      have h2 : ∀ᶠ y : ℝ in 𝓝 0, |y| < 2 / m := by
        have := (continuous_abs.tendsto (0 : ℝ))
        rw [abs_zero] at this
        exact this.eventually (gt_mem_nhds (by positivity))
      have h3 : ∀ᶠ y : ℝ in 𝓝 0, |y| < 2 := by
        have := (continuous_abs.tendsto (0 : ℝ))
        rw [abs_zero] at this
        exact this.eventually (gt_mem_nhds (by norm_num))
      filter_upwards [h2.filter_mono nhdsWithin_le_nhds, h3.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y a b c
      exact ⟨a.le, b.le, c⟩
    refine ⟨ge_of_tendsto hc (hev.mono fun y h => (h1 y h.2.1 h.2.2).1),
      le_of_tendsto hc (hev.mono fun y h => (h1 y h.2.1 h.2.2).2.1), fun h => absurd h0 h,
      fun _ => ge_of_tendsto hc (hev.mono fun y h => (h1 y h.2.1 h.2.2).2.2.2 h.1)⟩
  · obtain ⟨a, b, c, d⟩ := h1 y hy h0
    exact ⟨a, b, fun _ => c, d⟩

theorem cutP_mem {m : ℕ} (hm : 1 ≤ m) (K : ℕ) {y : ℝ} (hy : |y| ≤ 2) : (cutP m K).eval y ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨a, b, -, -⟩ := cut_base hm hy
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [eval_cutP]
  have h1 : 1 / (m : ℝ) ^ 2 * (fejP m).eval (1 - 1 / 2 * y ^ 2) ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]; exact b
  exact ⟨by positivity, pow_le_one₀ (by positivity) h1⟩

/-- The decay of the cut-off, in the variable `y`. It replaces the upper bound in (6.5) of the
written proof. -/
theorem cutP_le {m : ℕ} (hm : 1 ≤ m) (K : ℕ) {y : ℝ} (hy : |y| ≤ 2) (h0 : y ≠ 0) :
    (cutP m K).eval y ≤ (4 / (m * y) ^ 2) ^ K := by
  obtain ⟨a, -, c, -⟩ := cut_base hm hy
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [eval_cutP]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  calc 1 / (m : ℝ) ^ 2 * (fejP m).eval (1 - 1 / 2 * y ^ 2) ≤ 1 / (m : ℝ) ^ 2 * (4 / y ^ 2) := by gcongr; exact c h0
    _ = _ := by rw [mul_pow]; field_simp

/-- The cut-off is bounded below near its centre. It replaces the lower bound in (6.5) of the
written proof. -/
theorem le_cutP {m : ℕ} (hm : 1 ≤ m) (K : ℕ) {y : ℝ} (hy : |y| ≤ 2 / m) : (4 / Real.pi ^ 2) ^ K ≤ (cutP m K).eval y := by
  have hpi := Real.pi_pos
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hy2 : |y| ≤ 2 := hy.trans (div_le_self (by norm_num) (by exact_mod_cast hm))
  obtain ⟨a, -, -, d⟩ := cut_base hm hy2
  rw [eval_cutP]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  calc 4 / Real.pi ^ 2 = 1 / (m : ℝ) ^ 2 * (2 * m / Real.pi) ^ 2 := by field_simp; norm_num
    _ ≤ _ := by gcongr; exact d hy

theorem sum_inv_sq_half {R : ℝ} (hR : 1 ≤ R) (z : ℝ) (F : Finset ℤ) (hF : ∀ j ∈ F, R ≤ z - j) :
    ∑ j ∈ F, 1 / (z - j) ^ 2 ≤ 2 / R := by
  classical
  set m := ⌊z - R⌋ with hm
  have hm1 : R ≤ z - m := by linarith [Int.floor_le (z - R)]
  have hjm : ∀ j ∈ F, j ≤ m := fun j hj => Int.le_floor.2 (by linarith [hF j hj])
  set f : ℤ → ℕ := fun j => (m - j).toNat with hf
  have hfj : ∀ j ∈ F, ((f j : ℕ) : ℝ) = m - j := fun j hj => by
    have h : ((f j : ℕ) : ℤ) = m - j := Int.toNat_of_nonneg (by linarith [hjm j hj])
    exact_mod_cast h
  have hinj : Set.InjOn f F := fun i hi j hj h => by
    have h1 := hfj i hi
    have h2 := hfj j hj
    rw [h] at h1
    have : (i : ℝ) = j := by linarith
    exact_mod_cast this
  set g : ℕ → ℝ := fun k => 1 / (z - m + k - 1 / 2) with hg
  have h1 : ∀ k : ℕ, 1 / (z - m + k) ^ 2 ≤ g k - g (k + 1) := fun k => by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have e : g k - g (k + 1) = 1 / ((z - m + k) ^ 2 - 1 / 4) := by
      rw [hg]
      push_cast
      rw [div_sub_div _ _ (by linarith) (by linarith)]
      congr 1 <;> ring
    rw [e]
    exact one_div_le_one_div_of_le (by nlinarith) (by linarith)
  obtain ⟨N, hN⟩ : ∃ N, F.image f ⊆ Finset.range N :=
    ⟨(F.image f).sup id + 1, fun k hk => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))⟩
  calc ∑ j ∈ F, 1 / (z - j) ^ 2 = ∑ j ∈ F, 1 / (z - m + (f j : ℕ)) ^ 2 :=
        Finset.sum_congr rfl fun j hj => by rw [hfj j hj]; congr 2; ring
    _ = ∑ k ∈ F.image f, 1 / (z - m + (k : ℕ)) ^ 2 := (Finset.sum_image (f := fun k : ℕ => 1 / (z - m + (k : ℕ)) ^ 2) hinj).symm
    _ ≤ ∑ k ∈ Finset.range N, 1 / (z - m + (k : ℕ)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hN fun k _ _ => by positivity
    _ ≤ ∑ k ∈ Finset.range N, (g k - g (k + 1)) := Finset.sum_le_sum fun k _ => h1 k
    _ = g 0 - g N := Finset.sum_range_sub' _ _
    _ ≤ g 0 := by
        have : 0 ≤ g N := by
          rw [hg]
          have hk : (0 : ℝ) ≤ N := Nat.cast_nonneg _
          exact one_div_nonneg.2 (by linarith)
        linarith
    _ ≤ 2 / R := by
        rw [hg]
        push_cast
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith

/-- The sum of the inverse squares of the distances from a real number to integers at a distance `≥ R`. -/
theorem sum_inv_sq_le {R : ℝ} (hR : 1 ≤ R) (z : ℝ) (F : Finset ℤ) (hF : ∀ j ∈ F, R ≤ |z - j|) :
    ∑ j ∈ F, 1 / (z - j) ^ 2 ≤ 4 / R := by
  classical
  have h1 := sum_inv_sq_half hR z (F.filter fun j => R ≤ z - j) fun j hj => (Finset.mem_filter.1 hj).2
  have h2 := sum_inv_sq_half hR (-z) ((F.filter fun j : ℤ => ¬R ≤ z - j).image Neg.neg) fun j hj => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
    rcases le_abs.1 (hF i hi1) with h | h
    · exact absurd h hi2
    · push_cast; linarith
  rw [Finset.sum_image fun a _ b _ h => neg_injective h] at h2
  have h3 : ∀ j : ℤ, 1 / (-z - ((-j : ℤ) : ℝ)) ^ 2 = 1 / (z - j) ^ 2 := fun j => by
    push_cast
    congr 1
    ring
  simp only [h3] at h2
  rw [← Finset.sum_filter_add_sum_filter_not F fun j => R ≤ z - j]
  calc _ ≤ 2 / R + 2 / R := add_le_add h1 h2
    _ = 4 / R := by ring

end

end ExponentialWindow
