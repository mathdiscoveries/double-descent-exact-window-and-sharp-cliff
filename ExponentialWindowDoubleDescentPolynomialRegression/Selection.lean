/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.NodeFacts

/-!
# The selected nodes of Section 3.3 of the written proof

Let `0 < γ < 1` and `k = h_γ ≤ ρ`. With `T_j = N ∫_{-1}^{x_j} k`, node `0` and every node `j` with
`⌊T_j⌋ > ⌊T_{j-1}⌋` is selected. The selected nodes follow the density `k`, and next to a node that is not
selected there is a point where the potential of `k` is smallest.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-- An initial segment of `0, ..., n - 1`. -/
theorem exists_initial {n : ℕ} {P : ℕ → Prop} (hP : ∀ i j, i ≤ j → j < n → P j → P i) :
    ∃ m ≤ n, ∀ j < n, (P j ↔ j < m) := by
  classical
  by_cases h : ∃ j, j < n ∧ ¬P j
  · refine ⟨Nat.find h, (Nat.find_spec h).1.le, fun j hj => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
    · by_contra h2
      exact (Nat.find_spec h).2 (hP _ _ (not_lt.1 h2) hj h1)
    · by_contra h2
      exact Nat.find_min h h1 ⟨hj, h2⟩
  · push Not at h
    exact ⟨n, le_rfl, fun j hj => ⟨fun _ => hj, fun _ => h j hj⟩⟩

/-- The selected indices for an integer sequence `c`: `0`, and every `j` with `c (j-1) < c j`. -/
def selIdx (c : ℕ → ℤ) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun j => j = 0 ∨ c (j - 1) < c j

theorem card_selIdx (c : ℕ → ℤ) {n : ℕ} (h : ∀ j, j + 1 < n → c (j + 1) - c j = 0 ∨ c (j + 1) - c j = 1)
    {m : ℕ} (hm : m + 1 ≤ n) :
    (((selIdx c n).filter fun j => j < m + 1).card : ℤ) = 1 + c m - c 0 := by
  induction m with
  | zero =>
    have : ((selIdx c n).filter fun j => j < 0 + 1) = {0} := by
      ext j
      simp only [selIdx, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h⟩
        omega
      · rintro rfl
        exact ⟨⟨by omega, Or.inl rfl⟩, by omega⟩
    rw [this]
    simp
  | succ m ih =>
    have ih' := ih (by omega)
    have h1 := h m (by omega)
    by_cases h2 : c m < c (m + 1)
    · have h3 : ((selIdx c n).filter fun j => j < m + 1 + 1) =
          insert (m + 1) ((selIdx c n).filter fun j => j < m + 1) := by
        ext j
        simp only [selIdx, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        constructor
        · rintro ⟨h3, h4⟩
          rcases eq_or_ne j (m + 1) with h5 | h5
          · exact Or.inl h5
          · exact Or.inr ⟨h3, by omega⟩
        · rintro (rfl | ⟨h3, h4⟩)
          · exact ⟨⟨by omega, Or.inr h2⟩, by omega⟩
          · exact ⟨h3, by omega⟩
      rw [h3, Finset.card_insert_of_notMem (by simp)]
      push_cast
      rw [ih']
      omega
    · have h3 : ((selIdx c n).filter fun j => j < m + 1 + 1) =
          (selIdx c n).filter fun j => j < m + 1 := by
        ext j
        simp only [selIdx, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨⟨h3, h4⟩, h5⟩
          refine ⟨⟨h3, h4⟩, ?_⟩
          rcases eq_or_ne j (m + 1) with rfl | h6
          · rcases h4 with h4 | h4
            · omega
            · exact absurd h4 h2
          · omega
        · rintro ⟨h3, h4⟩
          exact ⟨h3, by omega⟩
      rw [h3, ih']
      omega

section

variable {r : ℝ → ℝ} (hr : IsDesign r)

include hr in
/-- Section 3.3 of the written proof: a set of nodes that follows `h_γ`, for `γ < 1`. Next to every
other node there is a point where the potential of `h_γ` has its minimum. This takes the place of
(3.4). -/
theorem exists_selection {γ : ℝ} (h0 : 0 < γ) (hγ : γ < 1) {closed : Bool} {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : IsNodes r closed n x) : ∃ S : Finset (Fin n),
      Disc S x n (density r γ) 4 ∧ ∀ j ∉ S, ∃ i : Fin n, ∃ t : ℝ, (i : ℕ) + 1 = j ∧
        t ∈ Set.Ioo (x i) (x j) ∧ ∀ y ∈ Set.Icc (-1 : ℝ) 1,
          potential (density r γ) t ≤ potential (density r γ) y := by
  classical
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hE := density_isExtremal hr h0
  obtain ⟨hb, hmin⟩ := hE.below hγ
  have hii : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      IntervalIntegrable (density r γ) volume u v := fun u hu v hv => hE.integrable.mono_set (by
    rw [Set.uIcc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]
    exact Set.uIcc_subset_Icc hu hv)
  set K : ℝ → ℝ := fun y => ∫ v in (-1 : ℝ)..y, density r γ v with hK
  have hKs : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ v ∈ Set.Icc (-1 : ℝ) 1, K v - K u = ∫ t in u..v, density r γ t :=
    fun u hu v hv => by
      have := intervalIntegral.integral_add_adjacent_intervals
        (hii (-1) ⟨le_rfl, by norm_num⟩ u hu) (hii u hu v hv)
      rw [hK]
      simp only
      linarith
  -- increments of `K` lie between `0` and those of the distribution function
  have hinc : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ v ∈ Set.Icc (-1 : ℝ) 1, u ≤ v →
      0 ≤ K v - K u ∧ K v - K u ≤ cdf r v - cdf r u := fun u hu v hv huv => by
    rw [hKs u hu v hv, hr.cdf_sub hu hv]
    have h1 : ∀ᵐ t ∂volume.restrict (Set.Ioo u v), 0 ≤ density r γ t ∧ density r γ t ≤ rho r t :=
      ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo hu.1 hv.2) le_rfl) hb
    have h2 := (intervalIntegrable_iff_integrableOn_Ioo_of_le huv).1 (hii u hu v hv)
    have h3 := (intervalIntegrable_iff_integrableOn_Ioo_of_le huv).1 (hr.intervalIntegrable hu hv)
    rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact ⟨integral_nonneg_of_ae (h1.mono fun t h => h.1),
      integral_mono_ae h2 h3 (h1.mono fun t h => h.2)⟩
  have hK1 : K (-1) = 0 := intervalIntegral.integral_same
  have hK2 : K 1 = γ := hE.mass
  have hm1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hp1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  -- the scale at which neighbouring levels differ by `1`
  obtain ⟨N, hN0, hN1, hN2, hNs, hNe, hNl⟩ : ∃ N : ℝ, 0 < N ∧ N ≤ n ∧ (n : ℝ) - 1 ≤ N ∧
      (∀ i : ℕ, N * (level closed n (i + 1) - level closed n i) = 1) ∧
        N * level closed n 0 ≤ 1 ∧ N * (1 - level closed n (n - 1)) ≤ 1 := by
    have hc : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    cases closed
    · refine ⟨n, by linarith, le_rfl, by linarith, fun i => ?_, ?_, ?_⟩
      · simp only [level, Bool.false_eq_true, ite_false]
        push_cast
        field_simp
        ring
      · simp only [level, Bool.false_eq_true, ite_false]
        field_simp
        norm_num
      · simp only [level, Bool.false_eq_true, ite_false, hc]
        field_simp
        linarith
    · have h3 : (n : ℝ) - 1 ≠ 0 := by linarith
      refine ⟨n - 1, by linarith, by linarith, le_rfl, fun i => ?_, ?_, ?_⟩
      · simp only [level, ite_true]
        push_cast
        field_simp
        ring
      · simp [level]
      · simp only [level, ite_true, hc]
        rw [div_self h3]
        norm_num
  -- the nodes as a sequence
  set Y : ℕ → ℝ := fun j => if h : j < n then x ⟨j, h⟩ else 1 with hY
  have hYx : ∀ j : Fin n, Y j = x j := fun j => by simp [hY, j.2]
  have hYm : ∀ j < n, Y j ∈ Set.Icc (-1 : ℝ) 1 ∧ cdf r (Y j) = level closed n j := fun j hj => by
    have := hx ⟨j, hj⟩
    rw [← hYx] at this
    exact this
  have hYlt : ∀ i j, i < j → j < n → Y i < Y j := fun i j hij hj => by
    have := hx.strictMono hr hn (show (⟨i, hij.trans hj⟩ : Fin n) < ⟨j, hj⟩ from hij)
    rwa [← hYx, ← hYx] at this
  have hYle : ∀ i j, i ≤ j → j < n → Y i ≤ Y j := fun i j hij hj => by
    rcases hij.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (hYlt i j h hj).le
  set c : ℕ → ℤ := fun j => ⌊N * K (Y j)⌋ with hc
  have hstep : ∀ j, j + 1 < n → 0 ≤ N * K (Y (j + 1)) - N * K (Y j) ∧
      N * K (Y (j + 1)) - N * K (Y j) ≤ 1 := fun j hj => by
    have h1 := hYm j (by omega)
    have h2 := hYm (j + 1) hj
    have h3 := hinc _ h1.1 _ h2.1 (hYle j (j + 1) (by omega) hj)
    rw [h1.2, h2.2] at h3
    have h4 := hNs j
    have h5 := mul_le_mul_of_nonneg_left h3.2 hN0.le
    have h6 := mul_nonneg hN0.le h3.1
    constructor <;> linarith
  have hcs : ∀ j, j + 1 < n → c (j + 1) - c j = 0 ∨ c (j + 1) - c j = 1 := fun j hj => by
    obtain ⟨h1, h2⟩ := hstep j hj
    have h3 : c j ≤ c (j + 1) := Int.floor_mono (by linarith)
    have h4 : c (j + 1) ≤ c j + 1 := by
      rw [hc]
      simp only
      rw [← Int.floor_add_one]
      exact Int.floor_mono (by linarith)
    omega
  refine ⟨Finset.univ.filter fun j : Fin n => (j : ℕ) ∈ selIdx c n, ?_, ?_⟩
  · -- counting
    intro y hy
    have key : ∀ (P : ℝ → Prop) [DecidablePred P], (∀ u v, u ≤ v → P v → P u) →
        (∀ u, P u → u ≤ y) → (∀ u, ¬P u → y ≤ u) →
          |((((Finset.univ.filter fun j : Fin n => (j : ℕ) ∈ selIdx c n).filter
            fun j => P (x j)).card : ℕ) : ℝ) - n * K y| ≤ 4 := fun P _ hP hP1 hP2 => by
      obtain ⟨m, hmn, hm⟩ := exists_initial (n := n) (P := fun j => P (Y j)) fun i j hij hj h =>
        hP _ _ (hYle i j hij hj) h
      have h1 : ((Finset.univ.filter fun j : Fin n => (j : ℕ) ∈ selIdx c n).filter
          fun j => P (x j)).card = ((selIdx c n).filter fun j => j < m).card := by
        rw [← Finset.card_map Fin.valEmbedding]
        congr 1
        ext j
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply]
        constructor
        · rintro ⟨i, ⟨h2, h3⟩, rfl⟩
          refine ⟨h2, (hm i i.2).1 ?_⟩
          rwa [hYx]
        · rintro ⟨h2, h3⟩
          have h4 : j < n := h3.trans_le hmn
          refine ⟨⟨j, h4⟩, ⟨h2, ?_⟩, rfl⟩
          have := (hm j h4).2 h3
          rwa [show Y j = x ⟨j, h4⟩ from hYx ⟨j, h4⟩] at this
      rw [h1]
      have hKy0 := (hinc _ hm1 _ hy hy.1).1
      have hKy1 := (hinc _ hy _ hp1 hy.2).1
      rw [hK1, sub_zero] at hKy0
      rw [hK2] at hKy1
      have hNn : |(n : ℝ) * K y - N * K y| ≤ 1 := by
        rw [← sub_mul, abs_of_nonneg (mul_nonneg (by linarith) hKy0)]
        nlinarith
      obtain ⟨hNn1, hNn2⟩ := abs_le.1 hNn
      have h00 := hYm 0 (by omega)
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · have h2 : ((selIdx c n).filter fun j => j < 0) = ∅ := by simp
        rw [h2, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg]
        have h3 : y ≤ Y 0 := hP2 _ fun h => absurd ((hm 0 (by omega)).1 h) (by omega)
        have h4 := (hinc _ hy _ h00.1 h3).1
        have h5 := (hinc _ hm1 _ h00.1 h00.1.1).2
        rw [hK1, cdf_neg_one, h00.2] at h5
        have h6 : N * K y ≤ 1 := by nlinarith
        have h7 : 0 ≤ N * K y := by positivity
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have h2 := card_selIdx c hcs hmn
        have h2' : ((((selIdx c n).filter fun j => j < m' + 1).card : ℕ) : ℝ) = 1 + c m' - c 0 := by
          exact_mod_cast h2
        rw [h2']
        have h3 := hYm m' (by omega)
        have h4 : Y m' ≤ y := hP1 _ ((hm m' (by omega)).2 (by omega))
        have h5 := (hinc _ h3.1 _ hy h4).1
        have h6 : N * K y ≤ N * K (Y m') + 1 := by
          rcases hmn.eq_or_lt with h7 | h7
          · have h8 := (hinc _ h3.1 _ hy h4).2
            have h9 : cdf r y ≤ 1 := by
              rw [← hr.cdf_one]
              exact hr.strictMonoOn_cdf.monotoneOn hy hp1 hy.2
            rw [h3.2, show m' = n - 1 by omega] at h8
            rw [show m' = n - 1 by omega]
            nlinarith
          · have h8 : y ≤ Y (m' + 1) := hP2 _ fun h => absurd ((hm _ h7).1 h) (by omega)
            have h9 := (hinc _ hy _ (hYm _ h7).1 h8).1
            have h10 := (hstep m' h7).2
            nlinarith
        have h7 := (hinc _ hm1 _ h00.1 h00.1.1)
        rw [hK1, cdf_neg_one, h00.2] at h7
        have h8 : (c m' : ℝ) ≤ N * K (Y m') := Int.floor_le _
        have h9 : N * K (Y m') < c m' + 1 := Int.lt_floor_add_one _
        have h10 : (c 0 : ℝ) ≤ N * K (Y 0) := Int.floor_le _
        have h11 : N * K (Y 0) < c 0 + 1 := Int.lt_floor_add_one _
        have h12 : 0 ≤ N * K (Y 0) := by nlinarith [h7.1]
        have h13 : N * K (Y 0) ≤ 1 := by nlinarith [h7.2]
        have h14 : N * K (Y m') ≤ N * K y := by nlinarith
        exact abs_le.2 ⟨by linarith, by linarith⟩
    constructor
    · exact key (fun u => u ≤ y) (fun u v h h' => h.trans h') (fun u h => h) fun u h => (not_le.1 h).le
    · exact key (fun u => u < y) (fun u v h h' => h.trans_lt h') (fun u h => h.le) fun u h => not_lt.1 h
  · -- next to a node that is not selected
    intro j hj
    have hj1 : (j : ℕ) ∉ selIdx c n := fun h => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    simp only [selIdx, Finset.mem_filter, Finset.mem_range, j.2, true_and, not_or, not_lt] at hj1
    obtain ⟨j0, hj2⟩ := hj1
    obtain ⟨i, hi⟩ : ∃ i, i + 1 = (j : ℕ) := ⟨j - 1, by omega⟩
    have hin : i < n := by have := j.2; omega
    rw [← hi, Nat.add_sub_cancel] at hj2
    have hi1 : i + 1 < n := by have := j.2; omega
    have h1 : N * K (Y (i + 1)) - N * K (Y i) < 1 := by
      have h2 : N * K (Y (i + 1)) < c (i + 1) + 1 := Int.lt_floor_add_one _
      have h3 : (c i : ℝ) ≤ N * K (Y i) := Int.floor_le _
      have h4 : (c (i + 1) : ℝ) ≤ c i := by exact_mod_cast hj2
      linarith
    have hyi := hYm i hin
    have hyj := hYm (i + 1) hi1
    have hlt := hYlt i (i + 1) (by omega) hi1
    have h2 : K (Y (i + 1)) - K (Y i) < cdf r (Y (i + 1)) - cdf r (Y i) := by
      rw [hyi.2, hyj.2]
      have := hNs i
      nlinarith
    rw [hKs _ hyi.1 _ hyj.1, hr.cdf_sub hyi.1 hyj.1] at h2
    have hsub : Set.Ioo (Y i) (Y (i + 1)) ⊆ Set.Ioo (-1 : ℝ) 1 := Set.Ioo_subset_Ioo hyi.1.1 hyj.1.2
    have h3 : ∃ t ∈ Set.Ioo (Y i) (Y (i + 1)), density r γ t < rho r t ∧
        (density r γ t < rho r t → ∀ y ∈ Set.Icc (-1 : ℝ) 1,
          potential (density r γ) t ≤ potential (density r γ) y) := by
      by_contra hcon
      push Not at hcon
      refine h2.not_ge ?_
      refine intervalIntegral.integral_mono_ae_restrict hlt.le
        (hr.intervalIntegrable hyi.1 hyj.1) (hii _ hyi.1 _ hyj.1) ?_
      rw [Filter.EventuallyLE, ← restrict_Ioo_eq_restrict_Icc]
      filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hmin,
        ae_restrict_mem measurableSet_Ioo] with t h4 h5
      by_contra h6
      obtain ⟨y, hy, h7⟩ := (hcon t h5 (not_le.1 h6)).2
      exact h7.not_ge (h4 (not_le.1 h6) y hy)
    obtain ⟨t, ht, h4, h5⟩ := h3
    refine ⟨⟨i, hin⟩, t, hi, ?_, h5 h4⟩
    have e1 : Y i = x ⟨i, hin⟩ := hYx ⟨i, hin⟩
    have e2 : Y (i + 1) = x j := by rw [hi, hYx]
    rwa [e1, e2] at ht

end

end ExponentialWindow
