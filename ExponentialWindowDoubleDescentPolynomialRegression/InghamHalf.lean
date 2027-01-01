/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.InghamSet
public import Mathlib.Data.Finset.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Cosine sums at separated angles

Ingham's inequality for the points `± θ_i` with `θ_i ∈ [0, π]`, and the size of its constant. This is the
stability used in Lemma 4 of the written proof.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-- The cosine sums of degree less than `p` control the coefficients at angles `θ_i ∈ [0, π]` for which
the points `± θ_i` have distances at least `δ`, where `δ ≤ π < p δ` and `ingC δ p ≥ 0`. -/
theorem ingham_cos {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ)
    (hδπ : δ ≤ Real.pi) (hpδ : Real.pi < p * δ) (hC : 0 ≤ ingC δ p) {S : Finset ι} {θ : ι → ℝ}
    (hθ : ∀ i ∈ S, θ i ∈ Set.Icc 0 Real.pi) (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |θ i - θ j|)
    (he : ∀ i ∈ S, θ i ≠ 0 → θ i ≠ Real.pi → δ ≤ 2 * θ i ∧ δ ≤ 2 * (Real.pi - θ i)) (c : ι → ℝ) :
    ingC δ p / 2 * ∑ i ∈ S, c i ^ 2 ≤
      ∑ k ∈ Finset.range p, (if k = 0 then 1 else 2) * (∑ i ∈ S, c i * Real.cos (k * θ i)) ^ 2 := by
  classical
  have hpi := Real.pi_pos
  set S' := S.filter fun i => θ i ≠ 0 ∧ θ i ≠ Real.pi with hS'
  set u : ι ⊕ ι → ℝ := Sum.elim θ fun i => -θ i with hu
  set b : ι ⊕ ι → ℝ := Sum.elim (fun i => if θ i ≠ 0 ∧ θ i ≠ Real.pi then c i / 2 else c i)
    fun i => c i / 2 with hb
  have hmem : ∀ i ∈ S', i ∈ S ∧ θ i ≠ 0 ∧ θ i ≠ Real.pi := fun i hi => Finset.mem_filter.1 hi
  -- the distances
  have hTT : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ k : ℤ, δ ≤ |θ i - θ j + 2 * Real.pi * k| := by
    intro i hi j hj hij k
    have h1 := hd i hi j hj hij
    have h2 : |θ i - θ j| ≤ Real.pi := abs_le.2
      ⟨by linarith [(hθ i hi).1, (hθ j hj).2], by linarith [(hθ i hi).2, (hθ j hj).1]⟩
    rcases eq_or_ne k 0 with rfl | hk
    · simpa using h1
    · have h3 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      have h4 : |2 * Real.pi * (k : ℝ)| = 2 * Real.pi * |(k : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity)]
      have h5 : |2 * Real.pi * (k : ℝ)| ≤ |θ i - θ j + 2 * Real.pi * k| + |θ i - θ j| := by
        have := abs_sub (θ i - θ j + 2 * Real.pi * k) (θ i - θ j)
        rwa [add_sub_cancel_left] at this
      rw [h4] at h5
      nlinarith
  have hTN : ∀ i ∈ S, ∀ j ∈ S', ∀ k : ℤ, δ ≤ |θ i + θ j + 2 * Real.pi * k| := by
    intro i hi j hj k
    obtain ⟨hj, hj0, hj1⟩ := hmem j hj
    have a1 := hθ i hi
    have a2 := hθ j hj
    have h1 : δ ≤ θ i + θ j ∧ δ ≤ 2 * Real.pi - (θ i + θ j) := by
      rcases eq_or_ne i j with rfl | hij
      · have := he i hi hj0 hj1
        exact ⟨by linarith, by linarith⟩
      · have := hd i hi j hj hij
        have h2 : |θ i - θ j| ≤ θ i + θ j := abs_le.2 ⟨by linarith [a1.1], by linarith [a2.1]⟩
        have h3 : |θ i - θ j| ≤ 2 * Real.pi - (θ i + θ j) :=
          abs_le.2 ⟨by linarith [a2.2], by linarith [a1.2]⟩
        exact ⟨by linarith, by linarith⟩
    rcases le_or_gt 0 k with hk | hk
    · have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
      refine h1.1.trans ((le_add_of_nonneg_right (by positivity)).trans (le_abs_self _))
    · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      refine le_trans ?_ (neg_le_abs _)
      nlinarith [h1.2]
  have hsep : CircSep δ (S.disjSum S') u := by
    intro s hs t ht hst k
    rcases s with i | i <;> rcases t with j | j
    · exact hTT i (Finset.inl_mem_disjSum.1 hs) j (Finset.inl_mem_disjSum.1 ht)
        (fun h => hst (by rw [h])) k
    · have := hTN i (Finset.inl_mem_disjSum.1 hs) j (Finset.inr_mem_disjSum.1 ht) k
      simpa [hu] using this
    · have := hTN j (Finset.inl_mem_disjSum.1 ht) i (Finset.inr_mem_disjSum.1 hs) (-k)
      rw [← abs_neg] at this
      refine this.trans (le_of_eq ?_)
      congr 1
      simp only [hu, Sum.elim_inl, Sum.elim_inr]
      push_cast
      ring
    · have := hTT j (hmem j (Finset.inr_mem_disjSum.1 ht)).1 i
        (hmem i (Finset.inr_mem_disjSum.1 hs)).1 (fun h => hst (by rw [h])) k
      refine this.trans (le_of_eq ?_)
      congr 1
      simp only [hu, Sum.elim_inr]
      ring
  have hmain := ingham hp hδ hδπ hpδ hsep b
  have hsplit : ∀ f : ι → ℝ, ∑ i ∈ S', f i = ∑ i ∈ S, if θ i ≠ 0 ∧ θ i ≠ Real.pi then f i else 0 :=
    fun f => by rw [hS', Finset.sum_filter]
  have hcosk : ∀ k : ℕ, ∑ s ∈ S.disjSum S', b s * Real.cos (k * u s) =
      ∑ i ∈ S, c i * Real.cos (k * θ i) := fun k => by
    rw [Finset.sum_disjSum, hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hb, hu, Sum.elim_inl, Sum.elim_inr, mul_neg, Real.cos_neg]
    split_ifs <;> ring
  have hsink : ∀ k : ℕ, ∑ s ∈ S.disjSum S', b s * Real.sin (k * u s) = 0 := fun k => by
    rw [Finset.sum_disjSum, hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [hb, hu, Sum.elim_inl, Sum.elim_inr, mul_neg, Real.sin_neg]
    split_ifs with h
    · ring
    · rw [not_and_or, not_not, not_not] at h
      rcases h with h | h
      · rw [h, mul_zero, Real.sin_zero]; ring
      · rw [h, Real.sin_nat_mul_pi]; ring
  have hsq : (∑ i ∈ S, c i ^ 2) / 2 ≤ ∑ s ∈ S.disjSum S', b s ^ 2 := by
    rw [Finset.sum_disjSum, hsplit, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [hb, Sum.elim_inl, Sum.elim_inr]
    split_ifs
    · exact le_of_eq (by ring)
    · nlinarith [sq_nonneg (c i)]
  calc ingC δ p / 2 * ∑ i ∈ S, c i ^ 2 = ingC δ p * ((∑ i ∈ S, c i ^ 2) / 2) := by ring
    _ ≤ ingC δ p * ∑ s ∈ S.disjSum S', b s ^ 2 := mul_le_mul_of_nonneg_left hsq hC
    _ ≤ _ := hmain
    _ ≤ _ := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [hcosk, hsink, zero_pow two_ne_zero, add_zero]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        refine mul_le_of_le_one_right (by split_ifs <;> norm_num) (Real.cos_le_one _)

/-- The constant is of the order `p` if `p δ` exceeds `π` by a fixed factor and `δ` is small. -/
theorem exists_ingC_ge {κ : ℝ} (h0 : 0 < κ) (h1 : κ < 1) : ∃ c δ₀ : ℝ, 0 < c ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
    ∀ (δ : ℝ) (p : ℕ), 0 < δ → δ ≤ δ₀ → 1 ≤ p → Real.pi ≤ κ * (p * δ) → c * p ≤ ingC δ p := by
  have hpi := Real.pi_pos
  set κ₁ := (1 + κ ^ 2) / 2 with hκ₁
  have hκ2 : κ ^ 2 < 1 := by nlinarith
  have hκ₁0 : 0 < κ₁ := by positivity
  have hκ₁1 : κ₁ < 1 := by rw [hκ₁]; linarith
  set y := (1 - κ ^ 2 / κ₁) / 2 with hy
  have hy0 : 0 < y := by
    have : κ ^ 2 / κ₁ < 1 := by rw [div_lt_one hκ₁0, hκ₁]; linarith
    rw [hy]; linarith
  refine ⟨(1 - κ₁) * 2 / Real.pi, min 1 y, by have := sub_pos.2 hκ₁1; positivity,
    lt_min one_pos hy0, min_le_left _ _, fun δ p hδ hδ₀ hp hpδ => ?_⟩
  have hδ1 : δ ≤ 1 := hδ₀.trans (min_le_left _ _)
  have hδy : δ ≤ y := hδ₀.trans (min_le_right _ _)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  set a := Real.pi / (2 * p) with ha
  have ha0 : 0 < a := by positivity
  have haδ : a ≤ κ * (δ / 2) := by
    rw [ha, div_le_iff₀ (by positivity)]
    calc Real.pi ≤ κ * (p * δ) := hpδ
      _ = _ := by ring
  have ha1 : a ≤ 1 := by nlinarith
  have s1 : 0 < Real.sin (a / 2) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith [Real.pi_gt_three])
  have s2 : Real.sin (a / 2) ≤ a / 2 := Real.sin_le (by positivity)
  have s3 := Real.sin_gt_sub_cube (x := δ / 2) (by positivity)
  have s4 := Real.sin_gt_sub_cube ha0
  have s5 : a / 2 ≤ Real.sin a := by nlinarith [pow_le_one₀ ha0.le ha1 (n := 2), sq_nonneg a]
  have s6 : 0 < δ / 2 - (δ / 2) ^ 3 / 6 := by
    have : (δ / 2) ^ 3 ≤ δ / 2 := by
      calc (δ / 2) ^ 3 ≤ (δ / 2) ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
        _ = _ := pow_one _
    linarith
  -- the second term
  have t1 : κ ^ 2 ≤ κ₁ * (1 - (δ / 2) ^ 2 / 6) ^ 2 := by
    have h2 : κ ^ 2 = κ₁ * (1 - 2 * y) := by rw [hy]; field_simp; ring
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ hκ₁0.le
    nlinarith [sq_nonneg (δ ^ 2)]
  have t2 : 4 / Real.sin (δ / 2) ^ 2 ≤ κ₁ * (4 / a ^ 2) := by
    have h3 : (δ / 2 - (δ / 2) ^ 3 / 6) ^ 2 ≤ Real.sin (δ / 2) ^ 2 := by gcongr
    have h4 : a ^ 2 ≤ κ₁ * (δ / 2 - (δ / 2) ^ 3 / 6) ^ 2 := by
      calc a ^ 2 ≤ (κ * (δ / 2)) ^ 2 := by gcongr
        _ = κ ^ 2 * (δ / 2) ^ 2 := by ring
        _ ≤ κ₁ * (1 - (δ / 2) ^ 2 / 6) ^ 2 * (δ / 2) ^ 2 := by gcongr
        _ = _ := by ring
    have h5 : 0 < Real.sin (δ / 2) ^ 2 := lt_of_lt_of_le (by positivity) h3
    rw [mul_div_assoc', div_le_div_iff₀ h5 (by positivity)]
    nlinarith
  have t3 : 4 / a ^ 2 ≤ 1 / Real.sin (a / 2) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : Real.sin (a / 2) ^ 2 ≤ (a / 2) ^ 2 := by gcongr
    linarith
  have t4 : (1 - κ₁) * (4 / a ^ 2) ≤
      1 / Real.sin (Real.pi / (4 * p)) ^ 2 - 4 / Real.sin (δ / 2) ^ 2 := by
    rw [show Real.pi / (4 * p) = a / 2 by rw [ha]; ring]
    linarith
  have h1κ : 0 < 1 - κ₁ := sub_pos.2 hκ₁1
  calc (1 - κ₁) * 2 / Real.pi * p = a / 2 / 2 * ((1 - κ₁) * (4 / a ^ 2)) := by
        rw [ha]; field_simp; norm_num
    _ ≤ _ := by
        rw [ingC, ← ha]
        exact mul_le_mul (by linarith) t4 (by positivity) (by linarith)

end ExponentialWindow
