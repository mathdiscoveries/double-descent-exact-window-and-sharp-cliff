/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Koksma
public import ExponentialWindowDoubleDescentPolynomialRegression.Extremal
public import ExponentialWindowDoubleDescentPolynomialRegression.Examples

/-!
# The nodes and other quantile points

The nodes follow `n ρ` with an error at most `2` in the counting functions, distinct nodes have a distance
of at least a negative power of `n`, and points in consecutive intervals of mass `1` follow the
density. The angle `arccos x` is Hölder continuous in `x` on `[-1, 1]`, with the exponent `1/2`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-! ## Counting -/

theorem card_le_of_le {n : ℕ} {A : Finset (Fin n)} {v : ℝ} (h0 : 0 ≤ v + 1)
    (h : ∀ i ∈ A, ((i : ℕ) : ℝ) ≤ v) : (A.card : ℝ) ≤ v + 1 := by
  have h1 : A.map Fin.valEmbedding ⊆ Finset.range ⌊v + 1⌋₊ := fun k hk => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hk
    rw [Finset.mem_range, Fin.valEmbedding_apply, ← Nat.succ_le_iff]
    refine Nat.le_floor ?_
    push_cast
    linarith [h i hi]
  have h2 := Finset.card_le_card h1
  rw [Finset.card_map, Finset.card_range] at h2
  exact (Nat.cast_le.2 h2).trans (Nat.floor_le h0)

theorem le_card_of_lt {n : ℕ} {A : Finset (Fin n)} {v : ℝ} (hv : v ≤ n)
    (h : ∀ i : Fin n, ((i : ℕ) : ℝ) < v → i ∈ A) : v ≤ A.card := by
  have h1 : Finset.range ⌈v⌉₊ ⊆ A.map Fin.valEmbedding := fun k hk => by
    have hk' := Finset.mem_range.1 hk
    have hkn : k < n := hk'.trans_le (Nat.ceil_le.2 hv)
    exact Finset.mem_map.2 ⟨⟨k, hkn⟩, h ⟨k, hkn⟩ (Nat.lt_ceil.1 hk'), rfl⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_map, Finset.card_range] at h2
  exact (Nat.le_ceil v).trans (Nat.cast_le.2 h2)

theorem IsNodes.disc {r : ℝ → ℝ} (hr : IsDesign r) {closed : Bool} {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : IsNodes r closed n x) :
    Disc Finset.univ x n (rho r) 2 := by
  intro y hy
  have hmono := hr.strictMonoOn_cdf
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hu0 : 0 ≤ cdf r y := by
    rw [← cdf_neg_one r]
    exact hmono.monotoneOn ⟨le_rfl, by norm_num⟩ hy hy.1
  have hu1 : cdf r y ≤ 1 := by
    rw [← hr.cdf_one]
    exact hmono.monotoneOn hy ⟨by norm_num, le_rfl⟩ hy.2
  have hle : ∀ i, x i ≤ y ↔ level closed n i ≤ cdf r y := fun i => by
    rw [← (hx i).2]
    exact (hmono.le_iff_le (hx i).1 hy).symm
  have hlt : ∀ i, x i < y ↔ level closed n i < cdf r y := fun i => by
    rw [← (hx i).2]
    exact (hmono.lt_iff_lt (hx i).1 hy).symm
  -- the index at which the level passes the value of the distribution function
  obtain ⟨v, hv0, hvn, hv1, hv2, h1, h2⟩ : ∃ v : ℝ, 0 ≤ v + 1 ∧ v ≤ n ∧ v ≤ n * cdf r y ∧
      n * cdf r y - 1 ≤ v ∧ (∀ i : Fin n, level closed n i ≤ cdf r y → ((i : ℕ) : ℝ) ≤ v) ∧
        ∀ i : Fin n, ((i : ℕ) : ℝ) < v → level closed n i < cdf r y := by
    cases closed
    · refine ⟨n * cdf r y - 1 / 2, by nlinarith, by nlinarith, by linarith, by linarith,
        fun i hi => ?_, fun i hi => ?_⟩
      · simp only [level, Bool.false_eq_true, ite_false] at hi
        rw [div_le_iff₀ (by linarith)] at hi
        linarith
      · simp only [level, Bool.false_eq_true, ite_false]
        rw [div_lt_iff₀ (by linarith)]
        linarith
    · refine ⟨(n - 1) * cdf r y, by nlinarith, by nlinarith, by nlinarith, by nlinarith,
        fun i hi => ?_, fun i hi => ?_⟩
      · simp only [level, ite_true] at hi
        rw [div_le_iff₀ (by linarith)] at hi
        linarith
      · simp only [level, ite_true]
        rw [div_lt_iff₀ (by linarith)]
        linarith
  have key : ∀ A : Finset (Fin n), (∀ i ∈ A, level closed n i ≤ cdf r y) →
      (∀ i : Fin n, level closed n i < cdf r y → i ∈ A) →
        |(A.card : ℝ) - n * ∫ t in (-1 : ℝ)..y, rho r t| ≤ 2 := fun A hA hA' => by
    have h3 := card_le_of_le hv0 fun i hi => h1 i (hA i hi)
    have h4 := le_card_of_lt hvn fun i hi => hA' i (h2 i hi)
    change |(A.card : ℝ) - n * cdf r y| ≤ 2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  constructor
  · exact key _ (fun i hi => (hle i).1 (Finset.mem_filter.1 hi).2) fun i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (hle i).2 hi.le⟩
  · exact key _ (fun i hi => ((hlt i).1 (Finset.mem_filter.1 hi).2).le) fun i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (hlt i).2 hi⟩

/-! ## Mass of a short interval -/

theorem arcsin_sub_le {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Real.arcsin b - Real.arcsin a ≤ Real.pi * √(b - a) := by
  have hpi := Real.pi_pos
  have h1 := Real.neg_pi_div_two_le_arcsin a
  have h2 := Real.arcsin_le_pi_div_two b
  have h3 := Real.monotone_arcsin hab
  set β := Real.arcsin b with hβ
  set α := Real.arcsin a with hα
  have hsb : Real.sin β = b := Real.sin_arcsin (ha.trans hab) hb
  have hsa : Real.sin α = a := Real.sin_arcsin ha (hab.trans hb)
  set u := (β - α) / 2 with hu
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u ≤ Real.pi / 2 := by linarith
  have h4 : b - a = 2 * Real.sin u * Real.cos ((β + α) / 2) := by
    rw [← hsb, ← hsa, Real.sin_sub_sin]
  have h5 : Real.sin u ≤ Real.cos ((β + α) / 2) := by
    rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs ((β + α) / 2)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h6 := Real.mul_le_sin hu0 hu1
  have h7 : 0 ≤ 2 / Real.pi * u := by positivity
  have h8 : 2 * (2 / Real.pi * u) ^ 2 ≤ b - a := by
    rw [h4]
    nlinarith [h7.trans h6]
  have h9 : ((β - α) / Real.pi) ^ 2 ≤ b - a := by
    refine le_trans ?_ h8
    have : 2 / Real.pi * u = (β - α) / Real.pi := by rw [hu]; ring
    rw [this]
    nlinarith [sq_nonneg ((β - α) / Real.pi)]
  have h10 : (β - α) / Real.pi ≤ √(b - a) := Real.le_sqrt_of_sq_le h9
  rw [div_le_iff₀ hpi] at h10
  linarith

theorem abs_integral_le_sqrt {h : ℝ → ℝ} {B : ℝ}
    (hb : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), |h x| ≤ B * arcsine x) {a b : ℝ}
    (ha : -1 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hB : 0 ≤ B) : |∫ t in a..b, h t| ≤ B * √(b - a) := by
  have hae := (ae_restrict_iff' measurableSet_Ioo).1 hb
  have hii : IntervalIntegrable arcsine volume a b := by
    refine intervalIntegrable_arcsine.mono_set ?_
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc ha hb1
  have hne : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff, measure_singleton]
  have h1 : |∫ t in a..b, h t| ≤ ∫ t in a..b, B * arcsine t := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hab ?_ (hii.const_mul B)
    filter_upwards [hae, hne] with t ht h1 hm
    exact ht ⟨ha.trans_lt hm.1, lt_of_le_of_ne (hm.2.trans hb1) h1⟩
  refine h1.trans ?_
  rw [intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hB
  have h2 := integral_arcsine_to ⟨ha, hab.trans hb1⟩
  have h3 := integral_arcsine_to ⟨ha.trans hab, hb1⟩
  have h4 : (∫ t in (-1 : ℝ)..a, arcsine t) + ∫ t in a..b, arcsine t =
      ∫ t in (-1 : ℝ)..b, arcsine t := by
    refine intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_arcsine.mono_set ?_) hii
    rw [Set.uIcc_of_le ha, Set.uIcc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]
    exact Set.Icc_subset_Icc_right (hab.trans hb1)
  have h5 := arcsin_sub_le ha hab hb1
  have hpi := Real.pi_pos
  have h6 : ∫ t in a..b, arcsine t = (Real.arcsin b - Real.arcsin a) / Real.pi := by
    rw [h2, h3] at h4
    field_simp at h4 ⊢
    linarith
  rw [h6, div_le_iff₀ hpi]
  linarith

theorem ang_bound {h : ℝ → ℝ} {B : ℝ} (hm : IsCirc (ang h) B) :
    ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), |h x| ≤ B * arcsine x := by
  refine ae_cos_iff.2 ?_
  filter_upwards [hm.bdd, ae_sin_ne_zero] with θ h1 h2
  have h3 : 0 < Real.pi * |Real.sin θ| := mul_pos Real.pi_pos (abs_pos.2 h2)
  rw [ang, abs_mul, abs_of_pos h3] at h1
  rw [arcsine_cos, mul_one_div, le_div_iff₀ h3]
  linarith

theorem abs_arccos_sub_le {a b : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    |Real.arccos a - Real.arccos b| ≤ Real.pi * √|a - b| := by
  rw [Real.arccos, Real.arccos]
  rcases le_total a b with h | h
  · have h1 := arcsin_sub_le ha.1 h hb.2
    have h2 := Real.monotone_arcsin h
    rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (by linarith)]
    linarith
  · have h1 := arcsin_sub_le hb.1 h ha.2
    have h2 := Real.monotone_arcsin h
    rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonpos (by linarith)]
    linarith

/-! ## The distance between nodes -/

theorem exists_le_pow (A : ℝ) : ∃ k : ℕ, ∀ n : ℕ, 2 ≤ n → A ≤ (n : ℝ) ^ k := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt A one_lt_two
  refine ⟨k, fun n hn => hk.le.trans ?_⟩
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  gcongr

theorem level_sub_ge {closed : Bool} {n i j : ℕ} (hn : 2 ≤ n) (hij : i < j) :
    1 / (n : ℝ) ≤ level closed n j - level closed n i := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  unfold level
  split_ifs
  · rw [← sub_div, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · rw [← sub_div]
    gcongr
    linarith

theorem IsDesign.rho_bound {r : ℝ → ℝ} (hr : IsDesign r) :
    ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), |rho r x| ≤ ratioMax r * arcsine x := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [abs_of_pos (hr.rho_pos hx), rho]
  exact mul_le_mul_of_nonneg_right (hr.le_ratioMax (Set.Ioo_subset_Icc_self hx)) (arcsine_pos hx).le

theorem IsDesign.one_le_ratioMax {r : ℝ → ℝ} (hr : IsDesign r) : 1 ≤ ratioMax r :=
  (ratio_bounds r hr).2.2.2.2.1

/-- Distinct nodes have a distance of at least a fixed negative power of `n`. -/
theorem exists_node_sep {r : ℝ → ℝ} (hr : IsDesign r) : ∃ k : ℕ, ∀ (closed : Bool) (n : ℕ), 2 ≤ n →
    ∀ x : Fin n → ℝ, IsNodes r closed n x → ∀ i j, i ≠ j → 2 / (n : ℝ) ^ k ≤ |x i - x j| := by
  have hr1 := hr.one_le_ratioMax
  obtain ⟨k, hk⟩ := exists_le_pow (2 * ratioMax r ^ 2)
  refine ⟨k + 2, fun closed n hn x hx => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have key : ∀ i j : Fin n, i < j → 2 / (n : ℝ) ^ (k + 2) ≤ x j - x i := fun i j hij => by
    have h1 := hx.strictMono hr hn hij
    have h2 : 1 / (n : ℝ) ≤ cdf r (x j) - cdf r (x i) := by
      have h0 := level_sub_ge (closed := closed) hn hij
      rwa [← (hx i).2, ← (hx j).2] at h0
    rw [hr.cdf_sub (hx i).1 (hx j).1] at h2
    have h3 := (le_abs_self _).trans (abs_integral_le_sqrt hr.rho_bound (hx i).1.1 h1.le (hx j).1.2
      (by linarith))
    have h4 : 1 / (n : ℝ) / ratioMax r ≤ √(x j - x i) := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h5 := Real.le_sqrt' (by positivity) |>.1 h4
    refine le_trans ?_ h5
    have h6 := hk n hn
    rw [div_div, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), pow_add]
    nlinarith [show (0 : ℝ) < n ^ 2 by positivity]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · rw [abs_sub_comm]
    exact (key i j h).trans (le_abs_self _)
  · exact (key j i h).trans (le_abs_self _)

/-- After the nearest node is left out, a point has a distance of at least a negative power of `n` from
all nodes. -/
theorem exists_nearest {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} {δ : ℝ}
    (h : ∀ i j, i ≠ j → 2 * δ ≤ |x i - x j|) (y : ℝ) : ∃ i, ∀ j ≠ i, δ ≤ |y - x j| := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun i => |y - x i|) Finset.univ_nonempty
  refine ⟨i, fun j hj => ?_⟩
  have h1 := h j i hj
  have h2 := hi j (Finset.mem_univ _)
  have h3 : |x j - x i| ≤ |y - x i| + |y - x j| := by
    have : x j - x i = (y - x i) - (y - x j) := by ring
    rw [this]
    exact abs_sub _ _
  linarith

/-! ## Points in consecutive intervals of mass `1` -/

/-- Points `y_j` in consecutive intervals with the `M h`-mass `1`. -/
theorem disc_of_cells {h : ℝ → ℝ} (hi : IntervalIntegrable h volume (-1) 1)
    (h0 : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), 0 ≤ h x) {M : ℝ} (hM : 0 ≤ M) {m : ℕ}
    (hm : M * ∫ x in (-1 : ℝ)..1, h x = m) {b : ℕ → ℝ}
    (hb : ∀ j ≤ m, b j ∈ Set.Icc (-1 : ℝ) 1 ∧ M * ∫ x in (-1 : ℝ)..b j, h x = j)
    {y : Fin m → ℝ} (hy : ∀ j : Fin m, y j ∈ Set.Icc (b j) (b (j + 1))) :
    Disc Finset.univ y M h 1 := by
  have hii : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ v ∈ Set.Icc (-1 : ℝ) 1, IntervalIntegrable h volume u v :=
    fun u hu v hv => hi.mono_set (by
      rw [Set.uIcc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]
      exact Set.uIcc_subset_Icc hu hv)
  have hmono : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ v ∈ Set.Icc (-1 : ℝ) 1, u ≤ v →
      ∫ x in (-1 : ℝ)..u, h x ≤ ∫ x in (-1 : ℝ)..v, h x := fun u hu v hv huv => by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hii (-1) ⟨le_rfl, by norm_num⟩ u hu) (hii u hu v hv)
    have h2 : 0 ≤ ∫ x in u..v, h x := by
      rw [intervalIntegral.integral_of_le huv, integral_Ioc_eq_integral_Ioo]
      exact integral_nonneg_of_ae (ae_mono (Measure.restrict_mono
        (Set.Ioo_subset_Ioo hu.1 hv.2) le_rfl) h0)
    linarith
  intro z hz
  set v := M * ∫ x in (-1 : ℝ)..z, h x with hv
  have hv0 : 0 ≤ v := by
    have := hmono (-1) ⟨le_rfl, by norm_num⟩ z hz hz.1
    rw [intervalIntegral.integral_same] at this
    positivity
  have hvm : v ≤ m := by
    rw [← hm]
    exact mul_le_mul_of_nonneg_left (hmono z hz 1 ⟨by norm_num, le_rfl⟩ hz.2) hM
  have key : ∀ A : Finset (Fin m), (∀ i ∈ A, y i ≤ z) → (∀ i : Fin m, y i < z → i ∈ A) →
      |(A.card : ℝ) - v| ≤ 1 := fun A hA hA' => by
    have h3 := card_le_of_le (A := A) (v := v) (by linarith) fun i hi => by
      have h4 := hb i i.2.le
      rw [← h4.2]
      exact mul_le_mul_of_nonneg_left (hmono _ h4.1 z hz ((hy i).1.trans (hA i hi))) hM
    have h4 := le_card_of_lt (A := A) (v := v - 1) (by linarith) fun i hi => by
      refine hA' i (lt_of_not_ge fun h5 => ?_)
      have h6 := hb (i + 1) i.2
      have h7 := mul_le_mul_of_nonneg_left (hmono z hz _ h6.1 (h5.trans (hy i).2)) hM
      rw [h6.2] at h7
      push_cast at h7
      linarith
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact ⟨key _ (fun i hi => (Finset.mem_filter.1 hi).2) fun i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hi.le⟩,
    key _ (fun i hi => (Finset.mem_filter.1 hi).2.le) fun i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩

/-- The end points of the intervals exist. -/
theorem exists_cells {h : ℝ → ℝ} (hi : IntervalIntegrable h volume (-1) 1) {M : ℝ} {m : ℕ}
    (hm : M * ∫ x in (-1 : ℝ)..1, h x = m) :
    ∃ b : ℕ → ℝ, ∀ j ≤ m, b j ∈ Set.Icc (-1 : ℝ) 1 ∧ M * ∫ x in (-1 : ℝ)..b j, h x = j := by
  have h1 : ∀ j : ℕ, ∃ b : ℝ, j ≤ m → b ∈ Set.Icc (-1 : ℝ) 1 ∧ M * ∫ x in (-1 : ℝ)..b, h x = j :=
    fun j => by
      by_cases hj : j ≤ m
      · have hc : ContinuousOn (fun b => M * ∫ x in (-1 : ℝ)..b, h x) (Set.Icc (-1) 1) := by
          refine continuousOn_const.mul ?_
          have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := h)
            (a := -1) (b := 1) ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).1 hi |>
              fun h => by rwa [Set.uIcc_of_le (by norm_num)])
          rwa [Set.uIcc_of_le (by norm_num)] at this
        have h2 := intermediate_value_Icc (by norm_num) hc
        obtain ⟨b, hb, hb'⟩ := h2 (show (j : ℝ) ∈ _ from by
          rw [intervalIntegral.integral_same, mul_zero, hm]
          exact ⟨Nat.cast_nonneg _, by exact_mod_cast hj⟩)
        exact ⟨b, fun _ => ⟨hb, hb'⟩⟩
      · exact ⟨0, fun h => absurd h hj⟩
  choose b hb using h1
  exact ⟨b, fun j hj => hb j hj⟩

end ExponentialWindow
