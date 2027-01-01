/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.NodeSum
public import ExponentialWindowDoubleDescentPolynomialRegression.ProdRatio

/-!
# The product of the distances to the nodes

The written proof's Lemma 13, for large `n`: for `|x| ≤ 1/4` and a node `x_i` with `|x_i| ≤ 1/4` the product of `|x - x_l|` over `l ≠ i` is at
most `min(n, 1/|x - x_i|)` times `e^{n U^ρ(x)}` up to a factor `n^{ζ}`, and at `x = x_i` it is at least `n e^{n U^ρ(x_i)}` up to
such a factor. Here `ζ > 0` is arbitrary.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

/-- The sum of the errors at the distances `|l - λ|`. -/
theorem sum_error_le {n : ℕ} (hn : 1 ≤ n) {l K A B E : ℝ} (hl0 : -1 ≤ l) (hl : l ≤ n) (hK : 1 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (g : ℕ → ℝ) (h1 : ∀ j < n, g j ≤ E) (h2 : ∀ j < n, K ≤ |l - j| → g j ≤ A / |l - j| + B / |l - j| ^ 2) :
    ∑ j ∈ Finset.range n, g j ≤ E * (2 * K + 3) + 2 * A * (1 + Real.log n) + 4 * B := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) fun j => K ≤ |l - j|]
  have a1 : ∑ j ∈ (Finset.range n).filter (fun j : ℕ => K ≤ |l - j|), g j ≤ 2 * A * (1 + Real.log n) + 4 * B := by
    calc _ ≤ ∑ j ∈ (Finset.range n).filter (fun j : ℕ => K ≤ |l - j|), (A * (1 / |l - j|) + B * (1 / (l - j) ^ 2)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hj
          refine (h2 j (Finset.mem_range.1 b1) b2).trans (le_of_eq ?_)
          rw [sq_abs]; ring
      _ = A * ∑ j ∈ (Finset.range n).filter (fun j : ℕ => K ≤ |l - j|), 1 / |l - j| +
          B * ∑ j ∈ (Finset.range n).filter (fun j : ℕ => K ≤ |l - j|), 1 / (l - j) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ A * (2 * (1 + Real.log n)) + B * (4 / 1) := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ hA) (mul_le_mul_of_nonneg_left ?_ hB)
          · refine sum_inv_le hn hl0 hl _ fun j hj => ?_
            obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hj
            exact ⟨Finset.mem_range.1 b1, hK.trans b2⟩
          · have := sum_inv_sq_le le_rfl l (((Finset.range n).filter fun j : ℕ => K ≤ |l - j|).map Nat.castEmbedding) fun j hj => by
              obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
              simpa using hK.trans (Finset.mem_filter.1 hi).2
            rw [Finset.sum_map] at this
            simpa using this
      _ = _ := by ring
  have a2 : ∑ j ∈ (Finset.range n).filter (fun j : ℕ => ¬K ≤ |l - j|), g j ≤ E * (2 * K + 3) := by
    have hcard : (((Finset.range n).filter fun j : ℕ => ¬K ≤ |l - j|).card : ℝ) ≤ 2 * K + 3 := by
      have hsub : ((Finset.range n).filter fun j : ℕ => ¬K ≤ |l - j|).map (Nat.castEmbedding (R := ℤ)) ⊆ Finset.Icc ⌊l - K⌋ ⌈l + K⌉ := by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
        have b := abs_lt.1 (not_le.1 (Finset.mem_filter.1 hi).2)
        rw [Finset.mem_Icc]
        constructor
        · have : ((⌊l - K⌋ : ℤ) : ℝ) ≤ ((i : ℤ) : ℝ) := (Int.floor_le _).trans (by push_cast; linarith [b.2])
          exact_mod_cast this
        · have : ((i : ℤ) : ℝ) ≤ ((⌈l + K⌉ : ℤ) : ℝ) := le_trans (by push_cast; linarith [b.1]) (Int.le_ceil _)
          exact_mod_cast this
      have h3 := Finset.card_le_card hsub
      rw [Finset.card_map, Int.card_Icc] at h3
      have b1 := Int.lt_floor_add_one (l - K)
      have b2 := Int.ceil_lt_add_one (l + K)
      have h4 : ((⌈l + K⌉ + 1 - ⌊l - K⌋).toNat : ℝ) ≤ 2 * K + 3 := by
        have h5 : (0 : ℤ) ≤ ⌈l + K⌉ + 1 - ⌊l - K⌋ := by
          have h6 : (⌊l - K⌋ : ℝ) ≤ ⌈l + K⌉ := (Int.floor_le _).trans (le_trans (by linarith) (Int.le_ceil _))
          have : ⌊l - K⌋ ≤ ⌈l + K⌉ := by exact_mod_cast h6
          omega
        have h7 : (((⌈l + K⌉ + 1 - ⌊l - K⌋).toNat : ℤ) : ℝ) = ((⌈l + K⌉ + 1 - ⌊l - K⌋ : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg h5]
        push_cast at h7
        rw [h7]; linarith
      exact le_trans (by exact_mod_cast h3) h4
    refine (Finset.sum_le_sum fun j hj => h1 j (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hcard hE
  linarith

variable {r : ℝ → ℝ} (hr : IsDesign r)
include hr

/-- The sum of the truncated logarithms over the nodes. -/
theorem CenterBounds.sum_nodes {m₀ M₀ ω δω : ℝ} (H : CenterBounds r m₀ M₀ ω δω) {closed : Bool} {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : IsNodes r closed n x)
    (hNm : 8 < levN closed n * m₀) (hNM : 1 / (M₀ * levN closed n) ≤ 1 / 8) (hNω : 1 / (levN closed n * m₀) ≤ δω) {y : ℝ} (hy : |y| ≤ 1 / 4) :
    |∑ i, flog (1 / (M₀ * levN closed n)) y (x i) - levN closed n * ∫ t in (-1 : ℝ)..1, flog (1 / (M₀ * levN closed n)) y t * rho r t| ≤
      18 + M₀ / m₀ * (2 * (2 * M₀ / m₀ + 2) + 3) + 2 * (3 * M₀ / (4 * (m₀ / 2) ^ 2) * ω) * (1 + Real.log n) + 4 * (4 * M₀ ^ 2 / m₀ ^ 2) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set N := levN closed n with hNd
  have hN : 0 < N := by have := (levN_bounds closed n).1; linarith
  have hNn : N ≤ n := (levN_bounds closed n).2
  have hm := H.pos
  have hM : 0 < M₀ := by linarith [H.one_le]
  have hω := H.omega_pos
  set δ := 1 / (M₀ * N) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨z, hz, hz0, hzn, hcell⟩ := exists_cell_points hr hn hx
  have hxI : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1 := fun i => (hx i).1
  have hinj : Function.Injective x := (hx.strictMono hr hn).injective
  -- the integral over the cells
  have hfi : ∀ a ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ Set.Icc (-1 : ℝ) 1, IntervalIntegrable (fun t => flog δ y t * rho r t) volume a b := fun a ha b hb =>
    (hr.intervalIntegrable ha hb).continuousOn_mul (continuous_flog hδ0 y).continuousOn
  have hsum : ∫ t in (-1 : ℝ)..1, flog δ y t * rho r t = ∑ i : Fin n, ∫ t in z i..z (i + 1), flog δ y t * rho r t := by
    rw [Fin.sum_univ_eq_sum_range (fun l => ∫ t in z l..z (l + 1), flog δ y t * rho r t) n,
      intervalIntegral.sum_integral_adjacent_intervals fun k _ => hfi _ (hz k) _ (hz (k + 1)), hz0, hzn]
  have hlen : ∑ i : Fin n, (z (i + 1) - z i) = 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun l => z (l + 1) - z l) n, Finset.sum_range_sub, hz0, hzn]; norm_num
  -- the error of one node
  set Err : Fin n → ℝ := fun i => ∫ t in z i..z (i + 1), (flog δ y (x i) - flog δ y t) * rho r t with hErr
  have herr : ∀ i, flog δ y (x i) - N * ∫ t in z i..z (i + 1), flog δ y t * rho r t =
      flog δ y (x i) * (1 - N * (cdf r (z (i + 1)) - cdf r (z i))) + N * Err i := fun i => by
    have h1 : Err i = flog δ y (x i) * (cdf r (z (i + 1)) - cdf r (z i)) - ∫ t in z i..z (i + 1), flog δ y t * rho r t := by
      rw [hr.cdf_sub (hz _) (hz _), ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub ((hr.intervalIntegrable (hz _) (hz _)).const_mul _) (hfi _ (hz _) _ (hz _))]
      exact intervalIntegral.integral_congr fun t _ => by ring
    rw [h1]; ring
  have hhalf : 1 / (2 * N) + 1 / (2 * N) = 1 / N := by field_simp; norm_num
  have hmass : ∀ i : Fin n, cdf r (z (i + 1)) - cdf r (z i) ≤ 1 / N := fun i => by
    obtain ⟨-, -, ⟨a, -⟩, b, -⟩ := hcell i; linarith
  have hmass0 : ∀ i : Fin n, 0 ≤ cdf r (z (i + 1)) - cdf r (z i) := fun i => by
    obtain ⟨a, b, -⟩ := hcell i
    have := hr.strictMonoOn_cdf.monotoneOn (hz i) (hz (i + 1)) (a.trans b); linarith
  -- the end nodes
  have hend : ∀ i, |flog δ y (x i) * (1 - N * (cdf r (z (i + 1)) - cdf r (z i)))| ≤ (if x i = -1 then 1 else 0) + if x i = 1 then 1 else 0 := fun i => by
    obtain ⟨-, -, ⟨-, a⟩, -, b⟩ := hcell i
    have hδT : δ < 1 / 4 := by linarith
    have h1 : 0 ≤ 1 - N * (cdf r (z (i + 1)) - cdf r (z i)) := by
      have := mul_le_mul_of_nonneg_left (hmass i) hN.le
      rw [mul_one_div_cancel hN.ne'] at this; linarith
    have h2 : 1 - N * (cdf r (z (i + 1)) - cdf r (z i)) ≤ 1 := by
      have := mul_nonneg hN.le (hmass0 i); linarith
    have h3 : (x i = -1 ∨ x i = 1) → |flog δ y (x i)| ≤ 1 := by
      rintro (h | h)
      · have h4 : flog δ y (-1) = flog δ (-y) 1 := by rw [flog, flog, ← abs_neg (y - -1)]; congr 3; ring
        rw [h, h4]; linarith [abs_log_near_one le_rfl (by rwa [abs_neg] : |-y| ≤ 1 / 4) hδT]
      · rw [h]; linarith [abs_log_near_one le_rfl hy hδT]
    rw [abs_mul, abs_of_nonneg h1]
    by_cases h : x i = -1 ∨ x i = 1
    · refine le_trans (mul_le_one₀ (h3 h) h1 h2) ?_
      rcases h with h | h
      · rw [ite_eq_left h]; split_ifs <;> norm_num
      · rw [ite_eq_left (c := x i = 1) h]; split_ifs <;> norm_num
    · rw [not_or] at h
      have h5 : N * (cdf r (z (i + 1)) - cdf r (z i)) = 1 := by
        have : cdf r (z (i + 1)) - cdf r (z i) = 1 / N := by linarith [a.resolve_right h.1, b.resolve_right h.2]
        rw [this, mul_one_div_cancel hN.ne']
      rw [h5, sub_self, mul_zero, ite_eq_right h.1, ite_eq_right h.2, add_zero]
  have hends : ∑ i, |flog δ y (x i) * (1 - N * (cdf r (z (i + 1)) - cdf r (z i)))| ≤ 2 := by
    refine (Finset.sum_le_sum fun i _ => hend i).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
    have : ∀ v : ℝ, ((Finset.univ.filter fun i => x i = v).card : ℝ) ≤ 1 := fun v => by
      exact_mod_cast Finset.card_le_one.2 fun i hi j hj => by
        have b1 := (Finset.mem_filter.1 hi).2
        have b2 := (Finset.mem_filter.1 hj).2
        exact hinj (b1.trans b2.symm)
    linarith [this (-1), this 1]
  -- the position of `y`
  obtain ⟨off, ho0, ho1, hoff⟩ : ∃ off : ℝ, 0 ≤ off ∧ off ≤ 1 / 2 ∧ ∀ i : Fin n, N * cdf r (x i) = i + off := by
    cases closed
    · refine ⟨1 / 2, by norm_num, le_rfl, fun i => ?_⟩
      rw [(isNodes_iff.1 hx i).2, hNd]; simp only [level, levN, Bool.false_eq_true, ite_false]; field_simp
    · refine ⟨0, le_rfl, by norm_num, fun i => ?_⟩
      rw [(isNodes_iff.1 hx i).2]
      have h1 : N = (n : ℝ) - 1 := by rw [hNd]; simp only [levN, ite_true]
      rw [h1] at hN
      rw [h1]; simp only [level, ite_true]; field_simp; ring
  have hyI : y ∈ Set.Icc (-1 : ℝ) 1 := by obtain ⟨a, b⟩ := abs_le.1 hy; exact ⟨by linarith, by linarith⟩
  have hcy : cdf r y ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := hr.strictMonoOn_cdf.monotoneOn (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) hyI hyI.1
    have h2 := hr.strictMonoOn_cdf.monotoneOn hyI (by norm_num : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) hyI.2
    rw [cdf_neg_one] at h1; rw [hr.cdf_one] at h2; exact ⟨h1, h2⟩
  set l := N * cdf r y - off with hl
  have hl0 : -1 ≤ l := by have := mul_nonneg hN.le hcy.1; linarith
  have hl1 : l ≤ n := by have := mul_le_mul_of_nonneg_left hcy.2 hN.le; linarith
  have hdist : ∀ i : Fin n, |l - i| = |N * cdf r (x i) - N * cdf r y| := fun i => by
    rw [hoff i, hl, abs_sub_comm]; congr 1; ring
  set K := 2 * M₀ / m₀ + 2 with hK
  have hK1 : 1 ≤ K := by have : 0 < 2 * M₀ / m₀ := by positivity
                         linarith
  -- the central cells
  classical
  set A := 3 * M₀ / (4 * (m₀ / 2) ^ 2) * ω with hA
  set B := 4 * M₀ ^ 2 / m₀ ^ 2 with hB
  set g : ℕ → ℝ := fun j => if h : j < n then (if -1 / 2 ≤ z j ∧ z (j + 1) ≤ 1 / 2 then N * |Err ⟨j, h⟩| else 0) else 0 with hg
  have hcen : ∀ i : Fin n, -1 / 2 ≤ z i ∧ z (i + 1) ≤ 1 / 2 → N * |Err i| ≤ M₀ / m₀ ∧ (K ≤ |l - i| → N * |Err i| ≤ A / |l - i| + B / |l - i| ^ 2) := fun i hi => by
    obtain ⟨a1, a2, ⟨-, a3⟩, -, a4⟩ := hcell i
    have hxi : x i ≠ -1 ∧ x i ≠ 1 := ⟨fun h => by linarith [hi.1], fun h => by linarith [hi.2]⟩
    obtain ⟨-, b1, b2⟩ := H.cell_central hr hN (x := y) (a := z i) (b := z (i + 1)) (c := x i) ⟨hi.1, by linarith [hi.2]⟩ ⟨by linarith [hi.1], hi.2⟩ a1 a2
      (a3.resolve_right hxi.1) (a4.resolve_right hxi.2) hNω hy
    constructor
    · rw [le_div_iff₀ hN] at b1; rw [mul_comm]; exact b1
    · intro hk
      have := b2 _ hk (hdist i).le
      rw [le_div_iff₀ hN] at this; rw [mul_comm]; exact this
  have hgsum := sum_error_le (n := n) (by omega) hl0 hl1 hK1 (by positivity : 0 ≤ A) (by positivity : 0 ≤ B) (by positivity : 0 ≤ M₀ / m₀) g
    (fun j hj => by
      simp only [hg, hj, dite_true]
      split_ifs with h
      · exact (hcen ⟨j, hj⟩ h).1
      · positivity)
    (fun j hj hk => by
      simp only [hg, hj, dite_true]
      split_ifs with h
      · exact (hcen ⟨j, hj⟩ h).2 hk
      · positivity)
  have hEsum : ∑ i, N * |Err i| ≤ ∑ j ∈ Finset.range n, g j + 16 := by
    have h1 : ∑ j ∈ Finset.range n, g j = ∑ i : Fin n, g i := (Fin.sum_univ_eq_sum_range g n).symm
    have h2 : (16 : ℝ) = ∑ i : Fin n, 8 * (z (i + 1) - z i) := by rw [← Finset.mul_sum, hlen]; norm_num
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨a1, a2, -⟩ := hcell i
    simp only [hg, i.2, dite_true, Fin.eta]
    split_ifs with h
    · linarith
    · have := H.cell_outer hr hN (x := y) (hz i) (hz (i + 1)) a1 a2 (hmass i) hNm hNM hy h
      rw [le_div_iff₀ hN] at this
      rw [zero_add, mul_comm]; exact this
  -- all together
  have htot : ∑ i, flog δ y (x i) - N * ∫ t in (-1 : ℝ)..1, flog δ y t * rho r t =
      ∑ i, (flog δ y (x i) * (1 - N * (cdf r (z (i + 1)) - cdf r (z i))) + N * Err i) := by
    rw [hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => herr i
  rw [htot]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ i, (|flog δ y (x i) * (1 - N * (cdf r (z (i + 1)) - cdf r (z i)))| + N * |Err i|) := Finset.sum_le_sum fun i _ => by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul N, abs_of_pos hN]
    _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        linarith

/-- The sum of the truncated logarithms over all nodes, compared with the potential. -/
theorem exists_sum_flog {ζ : ℝ} (hζ : 0 < ζ) (A : ℝ) : ∃ M₀ : ℝ, 1 ≤ M₀ ∧ A ≤ M₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ (closed : Bool) (n : ℕ), n₀ ≤ n → 2 ≤ n → ∀ x : Fin n → ℝ, IsNodes r closed n x →
    1 / (M₀ * levN closed n) ≤ 1 / 8 ∧ (∀ i l, i ≠ l → |x i| ≤ 1 / 4 → 1 / (M₀ * levN closed n) ≤ |x i - x l|) ∧
      ∀ y, |y| ≤ 1 / 4 → |∑ i, flog (1 / (M₀ * levN closed n)) y (x i) - n * potential (rho r) y| ≤ ζ * Real.log n + C := by
  obtain ⟨m₀, M₁, hω₁⟩ := exists_centerBounds hr
  obtain ⟨M₀, hMA, hω⟩ : ∃ M₀, A ≤ M₀ ∧ ∀ ω : ℝ, 0 < ω → ∃ δω, CenterBounds r m₀ M₀ ω δω := by
    refine ⟨max A M₁, le_max_left _ _, fun ω hω => ?_⟩
    obtain ⟨δω, H⟩ := hω₁ ω hω
    exact ⟨δω, H.pos, H.one_le.trans (le_max_right _ _), fun t ht => ⟨(H.bounds t ht).1, (H.bounds t ht).2.trans (le_max_right _ _)⟩, H.omega_pos, H.delta_pos, H.osc⟩
  have hm : 0 < m₀ := (hω 1 one_pos).choose_spec.pos
  have hM1 : 1 ≤ M₀ := (hω 1 one_pos).choose_spec.one_le
  have hM : 0 < M₀ := by linarith
  set a := 3 * M₀ / (4 * (m₀ / 2) ^ 2) with ha
  have ha0 : 0 < a := by positivity
  obtain ⟨δω, H⟩ := hω (ζ / (2 * a)) (by positivity)
  obtain ⟨hpi, hpc⟩ := potential_spec (rho r) hr.intervalIntegrable_rho (ratioMax r) hr.rho_bound
  obtain ⟨U, hU⟩ := isCompact_Icc.exists_bound_of_continuousOn hpc
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU 0 (by norm_num))
  refine ⟨M₀, hM1, hMA, 18 + M₀ / m₀ * (2 * (2 * M₀ / m₀ + 2) + 3) + ζ + 4 * (4 * M₀ ^ 2 / m₀ ^ 2) + 2 + U, by positivity,
    ⌈max (8 / m₀ + 2) (max 9 (1 / (m₀ * δω) + 1))⌉₊, fun closed n hn hn2 x hx => ?_⟩
  have hn' : max (8 / m₀ + 2) (max 9 (1 / (m₀ * δω) + 1)) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have k1 : 8 / m₀ + 2 ≤ n := (le_max_left _ _).trans hn'
  have k2 : (9 : ℝ) ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn')
  have k3 : 1 / (m₀ * δω) + 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn')
  obtain ⟨hN1, hN2⟩ := levN_bounds closed n
  set N := levN closed n with hNd
  have hN : 0 < N := by linarith
  have hδω := H.delta_pos
  have c1 : 8 < N * m₀ := by
    have : 8 / m₀ < N := by linarith
    rwa [div_lt_iff₀ hm] at this
  have c2 : 1 / (M₀ * N) ≤ 1 / 8 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    nlinarith
  have c3 : 1 / (N * m₀) ≤ δω := by
    have : 1 / (m₀ * δω) ≤ N := by linarith
    rw [div_le_iff₀ (by positivity)] at this ⊢
    linarith
  have hδ0 : 0 < 1 / (M₀ * N) := by positivity
  refine ⟨c2, fun i l hil hi => ?_, fun y hy => ?_⟩
  · obtain ⟨i1, i2⟩ := abs_le.1 hi
    by_cases hl : x l ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · have hiI : x i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
      have key : ∀ i l : Fin n, i < l → x i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) → x l ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) → 1 / (M₀ * N) ≤ |x i - x l| := fun i l h hi hl => by
        have h1 := (hx.strictMono hr hn2 h).le
        have h2 := (H.cdf_bounds hr hi hl h1).2
        rw [(isNodes_iff.1 hx i).2, (isNodes_iff.1 hx l).2, level_sub] at h2
        have h3 : (1 : ℝ) ≤ (l : ℕ) - (i : ℕ) := by
          have : ((i : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast h
          linarith
        have h4 : 1 / N ≤ (((l : ℕ) : ℝ) - (i : ℕ)) / levN closed n := by gcongr
        rw [abs_sub_comm, abs_of_nonneg (by linarith), div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ hN] at h4
        have := mul_le_mul_of_nonneg_right h2 hN.le
        linarith
      rcases lt_or_gt_of_ne hil with h | h
      · exact key i l h hiI hl
      · rw [abs_sub_comm]; exact key l i h hl hiI
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hl
      rcases hl with h | h
      · exact c2.trans (le_trans (by linarith) (le_abs_self _))
      · exact c2.trans (le_trans (by linarith) (neg_le_abs _))
  · obtain ⟨y1, y2⟩ := abs_le.1 hy
    have hyI : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h1 := H.sum_nodes hr hn2 hx c1 c2 c3 hy
    have hae : ∀ᵐ t ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), 0 ≤ rho r t :=
      (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht => (hr.rho_pos ht).le)
    obtain ⟨h2, h3⟩ := integral_flog_sub hδ0 hM.le hr.intervalIntegrable_rho (hpi y hyI) hae
      (Eventually.of_forall fun t ht => by
        obtain ⟨t1, t2⟩ := abs_le.1 (ht.trans c2)
        exact (H.bounds t ⟨by linarith, by linarith⟩).2)
    rw [← ha] at h1
    have h4 : 2 * (a * (ζ / (2 * a))) = ζ := by field_simp
    rw [h4] at h1
    have h5 := hU y hyI
    rw [Real.norm_eq_abs] at h5
    set I := ∫ t in (-1 : ℝ)..1, flog (1 / (M₀ * N)) y t * rho r t
    set P := potential (rho r) y
    have h6 : N * (2 * M₀ * (1 / (M₀ * N))) = 2 := by field_simp
    have h7 := mul_le_mul_of_nonneg_left h3 hN.le
    have h8 := mul_nonneg hN.le h2
    rw [h6] at h7
    have h9 : |(n - N) * P| ≤ U := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      calc (n - N) * |P| ≤ 1 * U := by gcongr; linarith
        _ = U := one_mul _
    have e : ∑ i, flog (1 / (M₀ * N)) y (x i) - n * P = (∑ i, flog (1 / (M₀ * N)) y (x i) - N * I) + N * (I - P) - (n - N) * P := by ring
    rw [e]
    obtain ⟨p1, p2⟩ := abs_le.1 h1
    obtain ⟨p3, p4⟩ := abs_le.1 h9
    rw [abs_le]
    constructor <;> linarith

/-- The products over the nodes near the centre, precise up to a small power of `n`. -/
theorem exists_node_prod_precise {ζ : ℝ} (hζ : 0 < ζ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ (closed : Bool) (n : ℕ), n₀ ≤ n → 2 ≤ n → ∀ x : Fin n → ℝ, IsNodes r closed n x →
    ∀ i, |x i| ≤ 1 / 4 → (∀ y, |y| ≤ 1 / 4 → (∏ l ∈ Finset.univ.erase i, |y - x l|) * max |y - x i| (1 / n) ≤ Real.exp (n * potential (rho r) y + ζ * Real.log n + C)) ∧
      Real.exp (n * potential (rho r) (x i) - ζ * Real.log n - C) * n ≤ ∏ l ∈ Finset.univ.erase i, |x i - x l| := by
  obtain ⟨M₀, hM1, -, C, hC, n₀, h⟩ := exists_sum_flog hr hζ 1
  have hM : 0 < M₀ := by linarith
  refine ⟨C + Real.log M₀ + Real.log 2, by have := Real.log_nonneg hM1; positivity, n₀, fun closed n hn hn2 x hx i hi => ?_⟩
  obtain ⟨hδ, hsep, hsum⟩ := h closed n hn hn2 x hx
  obtain ⟨hN1, hN2⟩ := levN_bounds closed n
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  set N := levN closed n
  have hN : 0 < N := by linarith
  set δ := 1 / (M₀ * N) with hδd
  have hδ0 : 0 < δ := by positivity
  have hlM := Real.log_nonneg hM1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro y hy
    by_cases hz : ∃ l ∈ Finset.univ.erase i, y = x l
    · obtain ⟨l, hl, h2⟩ := hz
      rw [Finset.prod_eq_zero hl (by rw [h2, sub_self, abs_zero]), zero_mul]
      positivity
    push Not at hz
    have h1 := (abs_le.1 (hsum y hy)).2
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at h1
    have h2 : ∑ l ∈ Finset.univ.erase i, Real.log |y - x l| ≤ ∑ l ∈ Finset.univ.erase i, flog δ y (x l) :=
      Finset.sum_le_sum fun l hl => log_le_flog (hz l hl)
    have h3 : ∏ l ∈ Finset.univ.erase i, |y - x l| = Real.exp (∑ l ∈ Finset.univ.erase i, Real.log |y - x l|) := by
      rw [Real.exp_sum]; exact Finset.prod_congr rfl fun l hl => (Real.exp_log (abs_pos.2 (sub_ne_zero.2 (hz l hl)))).symm
    have h4 : max |y - x i| (1 / n) ≤ M₀ * max |y - x i| δ := by
      refine max_le ((le_mul_of_one_le_left (abs_nonneg _) hM1).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hM.le)) ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) hM.le)
      rw [hδd]
      have : M₀ * (1 / (M₀ * N)) = 1 / N := by field_simp
      rw [this]; exact one_div_le_one_div_of_le hN hN2
    have h5 : max |y - x i| δ = Real.exp (flog δ y (x i)) := (Real.exp_log (lt_max_of_lt_right hδ0)).symm
    rw [h3]
    refine (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans ?_
    rw [h5, ← Real.exp_log hM, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Real.log_exp]
    linarith
  · have h1 := (abs_le.1 (hsum (x i) hi)).1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at h1
    have h2 : ∀ l ∈ Finset.univ.erase i, δ ≤ |x i - x l| := fun l hl => hsep i l (Finset.ne_of_mem_erase hl).symm hi
    have h3 : ∏ l ∈ Finset.univ.erase i, |x i - x l| = Real.exp (∑ l ∈ Finset.univ.erase i, flog δ (x i) (x l)) := by
      rw [Real.exp_sum]; exact Finset.prod_congr rfl fun l hl => by rw [flog_of_le (h2 l hl), Real.exp_log (hδ0.trans_le (h2 l hl))]
    have h4 : flog δ (x i) (x i) ≤ -(Real.log n - Real.log 2) := by
      rw [flog, sub_self, abs_zero, max_eq_right hδ0.le, hδd, Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub, neg_le_neg_iff,
        ← Real.log_div (by positivity) (by norm_num)]
      refine Real.log_le_log (by positivity) ?_
      nlinarith
    rw [h3]
    calc _ = Real.exp (n * potential (rho r) (x i) - ζ * Real.log n - (C + Real.log M₀ + Real.log 2) + Real.log n) := by
          rw [Real.exp_add _ (Real.log n), Real.exp_log hn0]
      _ ≤ _ := by
          rw [Real.exp_le_exp]
          linarith

end

end ExponentialWindow
