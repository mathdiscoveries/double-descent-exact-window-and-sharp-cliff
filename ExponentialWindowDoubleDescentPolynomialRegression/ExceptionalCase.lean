/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Chebyshev
public import ExponentialWindowDoubleDescentPolynomialRegression.Converge
public import ExponentialWindowDoubleDescentPolynomialRegression.Examples

/-!
# The exceptional ratio `2` of the Chebyshev case

For `ρ = w = η` and `p = 2n` the bias of the constant function `1` is `2/3` at the nodes of the closed
rule and `0` at the nodes of the open rule.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

theorem jacobi_half_eq_on : ∀ x ∈ Set.uIoo (-1 : ℝ) 1, jacobi (-1 / 2) (-1 / 2) x = arcsine x := by
  intro x hx
  rw [Set.uIoo_of_le (by norm_num)] at hx
  exact jacobi_neg_half hx

theorem integral_mul_jacobi_half (g : ℝ → ℝ) :
    ∫ x in (-1 : ℝ)..1, g x * jacobi (-1 / 2) (-1 / 2) x = ∫ x in (-1 : ℝ)..1, g x * arcsine x := by
  refine intervalIntegral.integral_congr_uIoo fun x hx => ?_
  simp only [jacobi_half_eq_on x hx]

theorem isOrthonormal_half : IsOrthonormal (jacobi (-1 / 2) (-1 / 2)) chebOrth :=
  ⟨isOrthonormal_chebOrth.1, fun j k => by
    rw [integral_mul_jacobi_half fun x => (chebOrth j).eval x * (chebOrth k).eval x]
    exact isOrthonormal_chebOrth.2 j k⟩

theorem isWeight_half : IsWeight (jacobi (-1 / 2) (-1 / 2)) := isWeight_jacobi le_rfl le_rfl

theorem nodes_eq_cos {n : ℕ} {closed : Bool} {x : Fin n → ℝ}
    (hx : IsNodes (fun _ => 1) closed n x) (i : Fin n) :
    x i = Real.cos (Real.pi * (1 - level closed n i)) := by
  obtain ⟨h1, h2⟩ := hx i
  rw [rho_one, integral_arcsine_to h1] at h2
  have h3 : Real.arccos (x i) = Real.pi * (1 - level closed n i) := by
    have := Real.pi_pos
    rw [← h2, Real.arccos]
    field_simp
    ring
  rw [← h3, Real.cos_arccos h1.1 h1.2]

section

variable {φ : ℕ → ℝ[X]} (hφ : IsOrthonormal (jacobi (-1 / 2) (-1 / 2)) φ) {n : ℕ} (hn : 2 ≤ n)
  {x : Fin n → ℝ}

include hφ hn in
/-- If `u` has degree `< 2n`, vanishes at the nodes and `1 - u` is orthogonal to all such polynomials,
then the bias of `1` is `‖u‖²`. -/
theorem bias_one_eq (hx : Function.Injective x) {u : ℝ[X]} (hu : u.degree < (2 * n : ℕ))
    (hu0 : ∀ i, u.eval (x i) = 0) (h : ∀ q : ℝ[X], q.degree < (2 * n : ℕ) → (∀ i, q.eval (x i) = 0) →
      form _ isWeight_half (1 - u) q = 0) :
    bias (jacobi (-1 / 2) (-1 / 2)) φ x (2 * n) 1 = normSq (jacobi (-1 / 2) (-1 / 2)) u := by
  rw [bias_eq]
  set F := fit φ x (2 * n) fun i => (1 : ℝ[X]).eval (x i) with hF
  set d := 1 - F - u with hd
  have h1 : (1 : ℝ[X]).degree < (2 * n : ℕ) := by
    rw [degree_one]
    exact_mod_cast (by omega : 0 < 2 * n)
  have hd1 : d.degree < (2 * n : ℕ) :=
    (degree_sub_le _ _).trans_lt (max_lt ((degree_sub_le _ _).trans_lt
      (max_lt h1 (degree_fit_lt hφ x _ _))) hu)
  have hd0 : ∀ i, d.eval (x i) = 0 := fun i => by
    rw [hd, eval_sub, eval_sub, hF, eval_fit isWeight_half hφ hx (by omega), hu0]
    simp
  have h2 : normSq (jacobi (-1 / 2) (-1 / 2)) d = 0 := by
    rw [normSq_eq_form isWeight_half]
    have h3 : form _ isWeight_half d d =
        form _ isWeight_half (1 - u) d - form _ isWeight_half F d := by
      rw [← LinearMap.sub_apply, ← map_sub]
      congr 2
      rw [hd]
      ring
    rw [h3, h d hd1 hd0, hF, form_fit_eq_zero isWeight_half hφ _ hx hd1 hd0, sub_zero]
  have h3 : d = 0 := by
    by_contra h4
    exact (normSq_pos_of_ne isWeight_half hφ hd1 h4).ne' h2
  rw [← sub_eq_zero.1 h3]

theorem eval_cos_of_half {q : ℝ[X]} (hq : q.degree < (2 * n : ℕ)) : ∃ c : Fin (2 * n) → ℝ,
    comb chebOrth (2 * n) c = q ∧ ∀ θ, q.eval (Real.cos θ) =
      ∑ k : Fin (2 * n), c k * if (k : ℕ) = 0 then 1 else √2 * Real.cos (k * θ) := by
  obtain ⟨c, hc⟩ := exists_comb isWeight_half isOrthonormal_half hq
  refine ⟨c, hc, fun θ => ?_⟩
  rw [← hc, comb_apply, eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ => by rw [eval_mul, eval_C, eval_chebOrth_cos]

theorem form_chebOrth_comb (c : Fin (2 * n) → ℝ) (k : ℕ) :
    form _ isWeight_half (chebOrth k) (comb chebOrth (2 * n) c) =
      ∑ j : Fin (2 * n), c j * if (j : ℕ) = k then 1 else 0 := by
  rw [comb_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_C_mul, map_smul, form_phi isWeight_half isOrthonormal_half, smul_eq_mul]
  simp only [eq_comm]

include hn in
theorem open_orth (hx : IsNodes (fun _ => 1) false n x) {q : ℝ[X]} (hq : q.degree < (2 * n : ℕ))
    (h0 : ∀ i, q.eval (x i) = 0) : form _ isWeight_half 1 q = 0 := by
  have hnR : (n : ℝ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have h1 : ∀ j ∈ Finset.range (2 * n), q.eval (Real.cos (Real.pi * (2 * j + 1) / (2 * n))) = 0 :=
    fun j hj => by
      have hj' := Finset.mem_range.1 hj
      have h2 : ∀ k < n, q.eval (Real.cos (Real.pi * (2 * k + 1) / (2 * n))) = 0 := fun k hk => by
        have hlt : n - 1 - k < n := by omega
        have h3 := h0 ⟨n - 1 - k, hlt⟩
        rw [nodes_eq_cos hx] at h3
        convert h3 using 3
        have h4 : ((n - 1 - k : ℕ) : ℝ) = n - 1 - k := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
        simp only [level, Bool.false_eq_true, ite_false, h4]
        field_simp
        ring
      rcases lt_or_ge j n with h3 | h3
      · exact h2 j h3
      · have h4 := h2 (2 * n - 1 - j) (by omega)
        have h5 : Real.pi * (2 * ((2 * n - 1 - j : ℕ) : ℝ) + 1) / (2 * n) =
            2 * Real.pi - Real.pi * (2 * j + 1) / (2 * n) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast
          field_simp
          ring
        rwa [h5, Real.cos_two_pi_sub] at h4
  obtain ⟨c, hc, h2⟩ := eval_cos_of_half hq
  have h3 : ∀ k : Fin (2 * n), ∑ j ∈ Finset.range (2 * n), (if (k : ℕ) = 0 then (1 : ℝ) else
      √2 * Real.cos (k * (Real.pi * (2 * j + 1) / (2 * n)))) =
        2 * n * (if (k : ℕ) = 0 then 1 else 0) := fun k => by
    rcases eq_or_ne (k : ℕ) 0 with hk | hk
    · rw [hk]
      simp
    · simp only [hk, ite_false]
      rw [← Finset.mul_sum, sum_cos_midpoint (Nat.pos_of_ne_zero hk) k.2, mul_zero, mul_zero]
  have h5 := Finset.sum_eq_zero h1
  simp_rw [h2] at h5
  rw [Finset.sum_comm] at h5
  simp_rw [← Finset.mul_sum, h3, mul_left_comm (c _)] at h5
  rw [← Finset.mul_sum] at h5
  rw [← chebOrth_zero, ← hc, form_chebOrth_comb]
  exact (mul_eq_zero.1 h5).resolve_left (by positivity)

include hn in
theorem closed_orth (hx : IsNodes (fun _ => 1) true n x) {q : ℝ[X]} (hq : q.degree < (2 * n : ℕ))
    (h0 : ∀ i, q.eval (x i) = 0) :
    form _ isWeight_half 1 q + 2 * form _ isWeight_half (Chebyshev.T ℝ (2 * (n - 1) : ℕ)) q = 0 := by
  set N := n - 1 with hN
  have hN0 : N ≠ 0 := by omega
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN0
  have hnN : (n : ℝ) - 1 = N := by rw [hN, Nat.cast_sub (by omega), Nat.cast_one]
  -- the values at all `cos(π j/N)`
  have h1 : ∀ j ∈ Finset.range (2 * N), q.eval (Real.cos (Real.pi * j / N)) = 0 := fun j hj => by
    have hj' := Finset.mem_range.1 hj
    have h2 : ∀ k ≤ N, q.eval (Real.cos (Real.pi * k / N)) = 0 := fun k hk => by
      have h3 := h0 ⟨N - k, by omega⟩
      rw [nodes_eq_cos hx] at h3
      convert h3 using 3
      simp only [level, ite_true, hnN, Nat.cast_sub hk]
      field_simp
      ring
    rcases le_or_gt j N with h3 | h3
    · exact h2 j h3
    · have h4 := h2 (2 * N - j) (by omega)
      have h5 : Real.pi * ((2 * N - j : ℕ) : ℝ) / N = 2 * Real.pi - Real.pi * j / N := by
        rw [Nat.cast_sub hj'.le]
        push_cast
        field_simp
      rwa [h5, Real.cos_two_pi_sub] at h4
  obtain ⟨c, hc, h2⟩ := eval_cos_of_half hq
  have h3 : ∀ k : Fin (2 * n), ∑ j ∈ Finset.range (2 * N),
      (if (k : ℕ) = 0 then (1 : ℝ) else √2 * Real.cos (k * (Real.pi * j / N))) =
        2 * N * ((if (k : ℕ) = 0 then 1 else 0) + if (k : ℕ) = 2 * N then √2 else 0) := fun k => by
    rcases eq_or_ne (k : ℕ) 0 with hk | hk
    · rw [hk]
      simp [hN0]
    · simp only [hk, ite_false]
      rw [← Finset.mul_sum, sum_cos_period hN0]
      have h4 : 2 * N ∣ (k : ℕ) ↔ (k : ℕ) = 2 * N := by
        constructor
        · intro h5
          have h6 := Nat.le_of_dvd (Nat.pos_of_ne_zero hk) h5
          obtain ⟨m, hm⟩ := h5
          have h7 := k.2
          have h8 : m < 2 := by
            by_contra h9
            have : 2 * N * 2 ≤ 2 * N * m := Nat.mul_le_mul_left _ (by omega)
            omega
          interval_cases m <;> omega
        · intro h5
          rw [h5]
      simp only [h4]
      split_ifs <;> ring
  have h4 : ∑ k : Fin (2 * n), c k * ((if (k : ℕ) = 0 then 1 else 0) +
      if (k : ℕ) = 2 * N then √2 else 0) = 0 := by
    have h5 := Finset.sum_eq_zero h1
    simp_rw [h2] at h5
    rw [Finset.sum_comm] at h5
    simp_rw [← Finset.mul_sum, h3] at h5
    have h6 : ∀ k : Fin (2 * n), c k * (2 * N * ((if (k : ℕ) = 0 then (1 : ℝ) else 0) +
        if (k : ℕ) = 2 * N then √2 else 0)) = 2 * N * (c k * ((if (k : ℕ) = 0 then 1 else 0) +
        if (k : ℕ) = 2 * N then √2 else 0)) := fun k => by ring
    simp_rw [h6] at h5
    rw [← Finset.mul_sum] at h5
    exact (mul_eq_zero.1 h5).resolve_left (by positivity)
  have h6 : (2 : ℝ) * form _ isWeight_half (Chebyshev.T ℝ (2 * N : ℕ)) q =
      √2 * form _ isWeight_half (chebOrth (2 * N)) q := by
    have h2' : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    rw [chebOrth_of_ne (by omega), ← smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_mul,
      ← mul_assoc, h2']
  rw [h6, ← chebOrth_zero, ← hc, form_chebOrth_comb, form_chebOrth_comb, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Eq.trans ?_ h4
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

end

theorem normSq_closed {N : ℕ} (hN : N ≠ 0) :
    normSq (jacobi (-1 / 2) (-1 / 2)) (C (2 / 3) * (1 - Chebyshev.T ℝ (2 * N : ℕ))) = 2 / 3 := by
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h1 : C (2 / 3) * (1 - Chebyshev.T ℝ (2 * N : ℕ)) =
      (2 / 3 : ℝ) • (chebOrth 0 - (√2 / 2) • chebOrth (2 * N)) := by
    rw [chebOrth_zero, chebOrth_of_ne (by omega), ← smul_eq_C_mul, ← smul_eq_C_mul, smul_smul]
    rw [show √2 / 2 * √2 = 1 by linarith, one_smul]
  have h3 := form_phi isWeight_half isOrthonormal_half
  rw [h1, normSq_eq_form isWeight_half]
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, h3]
  have h4 : (0 : ℕ) ≠ 2 * N := by omega
  simp only [h4, h4.symm, ite_true, ite_false]
  nlinarith

/-- **Part (5), the exceptional ratios cannot be left out.** Let `ρ = w = η`, that is `r = 1` and
`α = β = -1/2`, and let `γ = 2` and `f = 1`. Then `2` is in `𝓔`, and `B_2(1) = 2/3`. For every
`n ≥ 2`, `B(n, 2n; 1)` is `2/3` at the nodes of the closed rule and `0` at those of the open rule.
-/
theorem exceptional_example :
    IsDesign (fun _ => 1) ∧ IsLocallyHolder (fun _ => 1) ∧
      (∀ t ∈ Set.Ioo (-1 : ℝ) 1, jacobi (-1 / 2) (-1 / 2) t = arcsine t) ∧
      2 ∈ exceptional (fun _ => 1) (density fun _ => 1) ∧
      biasLimit (fun _ => 1) (jacobi (-1 / 2) (-1 / 2)) (density (fun _ => 1) 2) 1 = 2 / 3 ∧
      ∀ φ : ℕ → ℝ[X], IsOrthonormal (jacobi (-1 / 2) (-1 / 2)) φ → ∀ n : ℕ, 2 ≤ n →
        (∀ x : Fin n → ℝ, IsNodes (fun _ => 1) true n x →
          bias (jacobi (-1 / 2) (-1 / 2)) φ x (2 * n) 1 = 2 / 3) ∧
        ∀ x : Fin n → ℝ, IsNodes (fun _ => 1) false n x →
          bias (jacobi (-1 / 2) (-1 / 2)) φ x (2 * n) 1 = 0 := by
  have hd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (fun _ : ℝ => (1 : ℝ)) x = 1 := fun _ _ => rfl
  have hmax : ratioMax (fun _ => 1) = 1 := by
    rw [ratioMax, (Set.nonempty_Icc.2 (by norm_num)).image_const, csSup_singleton]
  have h2 : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1),
      density (fun _ => 1) 2 x / (2 * rho (fun _ => 1) x) = 1 := by
    have h1 := (extremal_densities _ isDesign_one).2.2 2 two_pos (Or.inr (by rw [hmax]; norm_num))
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with x h hx
    have h3 := arcsine_pos hx
    rw [h, rho, one_mul]
    exact div_self (by positivity)
  refine ⟨isDesign_one, ?_, fun t ht => jacobi_neg_half ht, ?_, ?_, fun φ hφ n hn => ⟨fun x hx => ?_,
    fun x hx => ?_⟩⟩
  · intro a b _ _ _
    exact ⟨0, 1, one_pos, fun x _ y _ => by simp⟩
  · rw [exceptional_eq]
    refine ⟨one_lt_two, 1, ?_⟩
    have h3 : volume.restrict (Set.Ioo (-1 : ℝ) 1) (exceptionalSet (fun _ => 1) 1 2)ᶜ = 0 := by
      filter_upwards [h2] with x hx
      simpa [exceptionalSet] using hx
    have h4 : volume.restrict (Set.Ioo (-1 : ℝ) 1) Set.univ ≤
        volume.restrict (Set.Ioo (-1 : ℝ) 1) (exceptionalSet (fun _ => 1) 1 2) + 0 := by
      rw [← h3, ← Set.union_compl_self (exceptionalSet (fun _ => 1) 1 2)]
      exact measure_union_le _ _
    rw [add_zero, Measure.restrict_apply_univ, Real.volume_Ioo] at h4
    exact lt_of_lt_of_le (by norm_num) h4
  · have h3 : biasLimit (fun _ => 1) (jacobi (-1 / 2) (-1 / 2)) (density (fun _ => 1) 2) 1 =
        ∫ x in (-1 : ℝ)..1, 2 / 3 * jacobi (-1 / 2) (-1 / 2) x := by
      rw [biasLimit, intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [h2] with x hx
      rw [hx, eval_one, Int.floor_one]
      norm_num
    rw [h3, intervalIntegral.integral_const_mul, isWeight_half.integral_eq_one, mul_one]
  · have hinj := (hx.strictMono isDesign_one hn).injective
    have h3 : (2 * (n - 1) : ℕ) ≠ 0 := by omega
    rw [bias_one_eq hφ hn hinj (u := C (2 / 3) * (1 - Chebyshev.T ℝ (2 * (n - 1) : ℕ))),
      normSq_closed (by omega)]
    · rw [degree_C_mul (by norm_num)]
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_one]
        exact_mod_cast (by omega : 0 < 2 * n)
      · rw [Chebyshev.degree_T]
        simp only [Int.natAbs_natCast]
        exact_mod_cast (by omega : 2 * (n - 1) < 2 * n)
    · intro i
      have h4 : ((n : ℝ) - 1) ≠ 0 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [nodes_eq_cos hx, eval_mul, eval_sub, eval_one, Chebyshev.T_real_cos]
      have h5 : (((2 * (n - 1) : ℕ) : ℤ) : ℝ) * (Real.pi * (1 - level true n i)) =
          ((n - 1 - i : ℕ) : ℝ) * (2 * Real.pi) := by
        have h6 := i.2
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
        simp only [level, ite_true]
        field_simp
      rw [h5, Real.cos_nat_mul_two_pi, sub_self, mul_zero]
    · intro q hq h0
      have h4 := closed_orth hn hx hq h0
      have h5 : (1 : ℝ[X]) - C (2 / 3) * (1 - Chebyshev.T ℝ (2 * (n - 1) : ℕ)) =
          (1 / 3 : ℝ) • 1 + (2 / 3 : ℝ) • Chebyshev.T ℝ (2 * (n - 1) : ℕ) := by
        have h6 : (C (1 / 3) : ℝ[X]) = 1 - C (2 / 3) := by
          rw [← C_1, ← C_sub]
          norm_num
        rw [smul_eq_C_mul, smul_eq_C_mul, h6]
        ring
      rw [h5, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      linarith
  · have hinj := (hx.strictMono isDesign_one hn).injective
    rw [bias_one_eq hφ hn hinj (u := 0)]
    · simp [normSq]
    · rw [degree_zero]
      exact WithBot.bot_lt_coe _
    · simp
    · intro q hq h0
      rw [sub_zero]
      exact open_orth hn hx hq h0

end ExponentialWindow
