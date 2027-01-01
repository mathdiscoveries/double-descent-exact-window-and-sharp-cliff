/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.KoksmaVar
public import ExponentialWindowDoubleDescentPolynomialRegression.NodeAngles
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# One cell of the density with its node at the mass median

The first part of the written proof's Lemma 13. A node `c` halves the mass of its cell `[a, b]`. The first moment of the
mass about `c` is small where the density is nearly constant, and so the integral of `log|x-t| - log|x-c|` over the
cell is small if `x` is far from the cell.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

theorem half_moment {ρ : ℝ → ℝ} {c b m M μ : ℝ} (hcb : c ≤ b) (hm : 0 < m) (hρ : IntervalIntegrable ρ volume c b)
    (h : ∀ t ∈ Set.Icc c b, m ≤ ρ t ∧ ρ t ≤ M) (hμ : ∫ t in c..b, ρ t = μ) :
    m * μ ^ 2 / (2 * M ^ 2) ≤ ∫ t in c..b, (t - c) * ρ t ∧ ∫ t in c..b, (t - c) * ρ t ≤ M * μ ^ 2 / (2 * m ^ 2) := by
  have hmM : m ≤ M := (h c ⟨le_rfl, hcb⟩).1.trans (h c ⟨le_rfl, hcb⟩).2
  have hM : 0 < M := hm.trans_le hmM
  have h1 : m * (b - c) ≤ μ := by
    rw [← hμ]
    have := intervalIntegral.integral_mono_on hcb intervalIntegrable_const hρ fun t ht => (h t ht).1
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
  have h2 : μ ≤ M * (b - c) := by
    rw [← hμ]
    have := intervalIntegral.integral_mono_on hcb hρ intervalIntegrable_const fun t ht => (h t ht).2
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
  have hμ0 : 0 ≤ μ := le_trans (mul_nonneg hm.le (by linarith)) h1
  have hbc : 0 ≤ b - c := by linarith
  have hlin : ∀ k : ℝ, ∫ t in c..b, (t - c) * k = k * (b - c) ^ 2 / 2 := fun k => by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_sub_right (fun u => u) c, integral_id]; ring
  have hci : ∀ k : ℝ, IntervalIntegrable (fun t => (t - c) * k) volume c b := fun k => by
    apply Continuous.intervalIntegrable; fun_prop
  have hri : IntervalIntegrable (fun t => (t - c) * ρ t) volume c b := hρ.continuousOn_mul (by fun_prop)
  constructor
  · refine le_trans ?_ (intervalIntegral.integral_mono_on hcb (hci m) hri fun t ht => mul_le_mul_of_nonneg_left (h t ht).1 (by linarith [ht.1]))
    rw [hlin]
    have h3 : μ ^ 2 ≤ (M * (b - c)) ^ 2 := pow_le_pow_left₀ hμ0 h2 2
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left h3 hm.le]
  · refine (intervalIntegral.integral_mono_on hcb hri (hci M) fun t ht => mul_le_mul_of_nonneg_left (h t ht).2 (by linarith [ht.1])).trans ?_
    rw [hlin]
    have h3 : (m * (b - c)) ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ (mul_nonneg hm.le hbc) h1 2
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h3 hM.le]

theorem moment_le {ρ : ℝ → ℝ} {a c b m M μ : ℝ} (hac : a ≤ c) (hcb : c ≤ b) (hm : 0 < m) (hρ : IntervalIntegrable ρ volume a b)
    (h : ∀ t ∈ Set.Icc a b, m ≤ ρ t ∧ ρ t ≤ M) (h1 : ∫ t in a..c, ρ t = μ) (h2 : ∫ t in c..b, ρ t = μ) :
    |∫ t in a..b, (t - c) * ρ t| ≤ 3 * (M - m) * μ ^ 2 / (2 * m ^ 2) := by
  have hmM : m ≤ M := (h c ⟨hac, hcb⟩).1.trans (h c ⟨hac, hcb⟩).2
  have hM : 0 < M := hm.trans_le hmM
  have i1 : IntervalIntegrable ρ volume a c := hρ.mono_set (by rw [Set.uIcc_of_le hac, Set.uIcc_of_le (hac.trans hcb)]; exact Set.Icc_subset_Icc_right hcb)
  have i2 : IntervalIntegrable ρ volume c b := hρ.mono_set (by rw [Set.uIcc_of_le hcb, Set.uIcc_of_le (hac.trans hcb)]; exact Set.Icc_subset_Icc_left hac)
  obtain ⟨r1, r2⟩ := half_moment hcb hm i2 (fun t ht => h t ⟨hac.trans ht.1, ht.2⟩) h2
  -- the left half by reflection
  have i1' : IntervalIntegrable (fun t => ρ (-t)) volume (-c) (-a) := by
    have := (IntervalIntegrable.iff_comp_neg (f := ρ) (a := c) (b := a)).1 i1.symm
    exact this
  obtain ⟨l1, l2⟩ := half_moment (ρ := fun t => ρ (-t)) (c := -c) (b := -a) (m := m) (M := M) (μ := μ) (by linarith) hm i1'
    (fun t ht => h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) (by rw [intervalIntegral.integral_comp_neg (fun t => ρ t), neg_neg, neg_neg, h1])
  have hl : ∫ t in (-c)..(-a), (t - -c) * ρ (-t) = -∫ t in a..c, (t - c) * ρ t := by
    have := intervalIntegral.integral_comp_neg (a := -c) (b := -a) (fun t => -((t - c) * ρ t))
    rw [neg_neg, neg_neg] at this
    rw [← intervalIntegral.integral_neg, ← this]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [hl] at l1 l2
  have j1 : IntervalIntegrable (fun t => (t - c) * ρ t) volume a c := i1.continuousOn_mul (by fun_prop)
  have j2 : IntervalIntegrable (fun t => (t - c) * ρ t) volume c b := i2.continuousOn_mul (by fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals j1 j2]
  have key : M * μ ^ 2 / (2 * m ^ 2) - m * μ ^ 2 / (2 * M ^ 2) ≤ 3 * (M - m) * μ ^ 2 / (2 * m ^ 2) := by
    have h3 : M / m ^ 2 - m / M ^ 2 ≤ 3 * (M - m) / m ^ 2 := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : M * M ^ 2 - m ^ 2 * m ≤ 3 * (M - m) * M ^ 2 := by
        have : 3 * (M - m) * M ^ 2 - (M * M ^ 2 - m ^ 2 * m) = (M - m) ^ 2 * (2 * M + m) := by ring
        have : 0 ≤ (M - m) ^ 2 * (2 * M + m) := by positivity
        linarith
      calc _ ≤ 3 * (M - m) * M ^ 2 * m ^ 2 := by gcongr
        _ = _ := by ring
    have h5 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ μ ^ 2 / 2 by positivity)
    calc _ = (M / m ^ 2 - m / M ^ 2) * (μ ^ 2 / 2) := by field_simp
      _ ≤ _ := h5
      _ = _ := by field_simp
  rw [abs_le]
  constructor <;> linarith

/-- The expansion of the logarithm at the node. -/
theorem log_expand {x a b c t d : ℝ} (hc : c ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hd : 0 < d) (hx : x + d ≤ a ∨ b + d ≤ x) :
    |Real.log |x - t| - Real.log |x - c| - (t - c) / (c - x)| ≤ (b - a) ^ 2 / d ^ 2 := by
  have hprod : 0 < (t - x) / (c - x) ∧ d ^ 2 ≤ (c - x) * (t - x) := by
    rcases hx with h | h
    · have h1 : d ≤ t - x := by linarith [ht.1]
      have h2 : d ≤ c - x := by linarith [hc.1]
      exact ⟨div_pos (by linarith) (by linarith), by nlinarith⟩
    · have h1 : d ≤ x - t := by linarith [ht.2]
      have h2 : d ≤ x - c := by linarith [hc.2]
      exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith), by nlinarith⟩
  obtain ⟨h1, h2⟩ := hprod
  have hcx : c - x ≠ 0 := fun h => by rw [h] at h2; nlinarith
  have htx : t - x ≠ 0 := fun h => by rw [h] at h2; nlinarith
  have h3 : Real.log |x - t| - Real.log |x - c| = Real.log ((t - x) / (c - x)) := by
    rw [abs_sub_comm x t, abs_sub_comm x c, Real.log_abs, Real.log_abs, Real.log_div htx hcx]
  have h4 : (t - c) / (c - x) = (t - x) / (c - x) - 1 := by field_simp; ring
  set z := (t - x) / (c - x) with hz
  have h5 := Real.log_le_sub_one_of_pos h1
  have h6 := Real.one_sub_inv_le_log_of_pos h1
  rw [h3, h4, abs_le]
  have h7 : z - 1 - (1 - z⁻¹) = (t - c) ^ 2 / ((c - x) * (t - x)) := by rw [hz]; field_simp; ring
  have h8 : (t - c) ^ 2 / ((c - x) * (t - x)) ≤ (b - a) ^ 2 / d ^ 2 := by
    have : (t - c) ^ 2 ≤ (b - a) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨by linarith [ht.1, hc.2], by linarith [ht.2, hc.1]⟩) 2
    gcongr
  have h9 : 0 ≤ (b - a) ^ 2 / d ^ 2 := by positivity
  constructor <;> linarith

/-- The error of one cell. -/
theorem cell_error {ρ : ℝ → ℝ} {a c b m M μ x d : ℝ} (hac : a ≤ c) (hcb : c ≤ b) (hm : 0 < m) (hρ : IntervalIntegrable ρ volume a b)
    (h : ∀ t ∈ Set.Icc a b, m ≤ ρ t ∧ ρ t ≤ M) (h1 : ∫ t in a..c, ρ t = μ) (h2 : ∫ t in c..b, ρ t = μ) (hd : 0 < d) (hx : x + d ≤ a ∨ b + d ≤ x) :
    |∫ t in a..b, (Real.log |x - t| - Real.log |x - c|) * ρ t| ≤ 3 * (M - m) * μ ^ 2 / (2 * m ^ 2) / d + 2 * μ * ((b - a) ^ 2 / d ^ 2) := by
  have hab := hac.trans hcb
  have hcI : c ∈ Set.Icc a b := ⟨hac, hcb⟩
  have hne : ∀ t ∈ Set.Icc a b, x - t ≠ 0 := fun t ht h0 => by rcases hx with h | h <;> linarith [ht.1, ht.2]
  have hlc : ContinuousOn (fun t => Real.log |x - t| - Real.log |x - c|) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.sub (ContinuousOn.log (by fun_prop) fun t ht => abs_ne_zero.2 (hne t ht)) continuousOn_const
  have i1 : IntervalIntegrable (fun t => (Real.log |x - t| - Real.log |x - c|) * ρ t) volume a b := hρ.continuousOn_mul hlc
  have i2 : IntervalIntegrable (fun t => (t - c) / (c - x) * ρ t) volume a b := hρ.continuousOn_mul (by fun_prop)
  have hmass : ∫ t in a..b, ρ t = 2 * μ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := c)
      (hρ.mono_set (by rw [Set.uIcc_of_le hac, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_right hcb))
      (hρ.mono_set (by rw [Set.uIcc_of_le hcb, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_left hac)), h1, h2]
    ring
  have e : ∫ t in a..b, (Real.log |x - t| - Real.log |x - c|) * ρ t =
      (∫ t in a..b, (t - c) / (c - x) * ρ t) + ∫ t in a..b, (Real.log |x - t| - Real.log |x - c| - (t - c) / (c - x)) * ρ t := by
    have i3 : IntervalIntegrable (fun t => (Real.log |x - t| - Real.log |x - c| - (t - c) / (c - x)) * ρ t) volume a b :=
      (i1.sub i2).congr fun t _ => by ring
    rw [← intervalIntegral.integral_add i2 i3]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have e2 : ∫ t in a..b, (t - c) / (c - x) * ρ t = (∫ t in a..b, (t - c) * ρ t) / (c - x) := by
      rw [← intervalIntegral.integral_div]
      exact intervalIntegral.integral_congr fun t _ => by ring
    rw [e2, abs_div]
    have h3 : d ≤ |c - x| := by
      rcases hx with h | h
      · exact le_trans (by linarith) (le_abs_self _)
      · exact le_trans (by linarith) (neg_le_abs _)
    have h4 := moment_le hac hcb hm hρ h h1 h2
    exact div_le_div₀ ((abs_nonneg _).trans h4) h4 hd h3
  · rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le hab (g := fun t => (b - a) ^ 2 / d ^ 2 * ρ t) ?_ (hρ.const_mul _)).trans (le_of_eq ?_)
    · refine Eventually.of_forall fun t ht => ?_
      have ht' := Set.Ioc_subset_Icc_self ht
      have h5 : 0 ≤ ρ t := hm.le.trans (h t ht').1
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h5]
      exact mul_le_mul_of_nonneg_right (log_expand hcI ht' hd hx) h5
    · rw [intervalIntegral.integral_const_mul, hmass]; ring

/-- A harmonic sum over the integers near a real number. -/
theorem sum_inv_le {n : ℕ} (hn : 1 ≤ n) {l : ℝ} (hl0 : -1 ≤ l) (hl : l ≤ n) (F : Finset ℕ) (hF : ∀ j ∈ F, j < n ∧ 1 ≤ |l - j|) :
    ∑ j ∈ F, 1 / |l - j| ≤ 2 * (1 + Real.log n) := by
  classical
  have key : ∀ (F : Finset ℕ) (g : ℕ → ℝ), (∀ j ∈ F, 1 ≤ g j ∧ g j < n + 1) → (∀ i ∈ F, ∀ j ∈ F, ⌊g i⌋₊ = ⌊g j⌋₊ → i = j) →
      ∑ j ∈ F, 1 / g j ≤ 1 + Real.log n := by
    intro F g h1 h2
    calc ∑ j ∈ F, 1 / g j ≤ ∑ j ∈ F, ((⌊g j⌋₊ : ℝ))⁻¹ := Finset.sum_le_sum fun j hj => by
          rw [one_div]
          have h3 := Nat.floor_le (zero_le_one.trans (h1 j hj).1)
          have h4 : (1 : ℝ) ≤ ⌊g j⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast (h1 j hj).1)
          gcongr
      _ = ∑ k ∈ F.image fun j => ⌊g j⌋₊, ((k : ℝ))⁻¹ := (Finset.sum_image (f := fun k : ℕ => ((k : ℝ))⁻¹) fun i hi j hj h => h2 i hi j hj h).symm
      _ ≤ ∑ k ∈ Finset.Icc 1 n, ((k : ℝ))⁻¹ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => by positivity
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
          rw [Finset.mem_Icc]
          refine ⟨Nat.le_floor (by exact_mod_cast (h1 j hj).1), ?_⟩
          have := (Nat.floor_lt (zero_le_one.trans (h1 j hj).1)).2 (by exact_mod_cast (h1 j hj).2 : g j < ((n + 1 : ℕ) : ℝ))
          omega
      _ ≤ 1 + Real.log n := by
          have := harmonic_le_one_add_log n
          rw [harmonic_eq_sum_Icc] at this
          push_cast at this
          exact this
  rw [← Finset.sum_filter_add_sum_filter_not F fun j => l ≤ j]
  have a1 := key (F.filter fun j => l ≤ j) (fun j => |l - j|) (fun j hj => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
      obtain ⟨h3, h4⟩ := hF j h1
      refine ⟨h4, ?_⟩
      have : (j : ℝ) + 1 ≤ n := by exact_mod_cast h3
      rw [abs_of_nonpos (by linarith)]
      linarith) fun i hi j hj h => by
    obtain ⟨-, h2⟩ := Finset.mem_filter.1 hi
    obtain ⟨-, h3⟩ := Finset.mem_filter.1 hj
    have e1 : |l - i| = (i : ℝ) - l := by rw [abs_of_nonpos (by linarith)]; ring
    have e2 : |l - j| = (j : ℝ) - l := by rw [abs_of_nonpos (by linarith)]; ring
    rw [e1, e2] at h
    have b1 := Nat.floor_le (sub_nonneg.2 h2)
    have b2 := Nat.lt_floor_add_one ((i : ℝ) - l)
    have b3 := Nat.floor_le (sub_nonneg.2 h3)
    have b4 := Nat.lt_floor_add_one ((j : ℝ) - l)
    rw [h] at b1 b2
    have c1 : (i : ℝ) < j + 1 := by linarith
    have c2 : (j : ℝ) < i + 1 := by linarith
    have c1' : i < j + 1 := by exact_mod_cast c1
    have c2' : j < i + 1 := by exact_mod_cast c2
    omega
  have a2 := key (F.filter fun j => ¬l ≤ j) (fun j => |l - j|) (fun j hj => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
      obtain ⟨h3, h4⟩ := hF j h1
      refine ⟨h4, ?_⟩
      rw [abs_of_nonneg (by linarith [not_le.1 h2])]
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith) fun i hi j hj h => by
    obtain ⟨-, h2⟩ := Finset.mem_filter.1 hi
    obtain ⟨-, h3⟩ := Finset.mem_filter.1 hj
    rw [not_le] at h2 h3
    simp only [abs_of_pos (sub_pos.2 h2), abs_of_pos (sub_pos.2 h3)] at h
    have b1 := Nat.floor_le (sub_pos.2 h2).le
    have b2 := Nat.lt_floor_add_one (l - (i : ℝ))
    have b3 := Nat.floor_le (sub_pos.2 h3).le
    have b4 := Nat.lt_floor_add_one (l - (j : ℝ))
    rw [h] at b1 b2
    have c1 : (i : ℝ) < j + 1 := by linarith
    have c2 : (j : ℝ) < i + 1 := by linarith
    have c1' : i < j + 1 := by exact_mod_cast c1
    have c2' : j < i + 1 := by exact_mod_cast c2
    omega
  linarith

end

end ExponentialWindow
