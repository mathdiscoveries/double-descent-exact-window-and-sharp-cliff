/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Selection
public import ExponentialWindowDoubleDescentPolynomialRegression.VarianceAbove
public import ExponentialWindowDoubleDescentPolynomialRegression.CenterMinimum
public import Mathlib.LinearAlgebra.Lagrange

/-!
# The variance for `p < n`: Section 3.3 of the written proof

Let `0 < γ < 1`. The upper bound uses Lagrange interpolation at the selected nodes of a slightly larger
ratio, the lower bound the polynomial that vanishes at the selected nodes of a slightly smaller ratio.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

theorem exp_sub_le {a b M : ℝ} (h : Real.exp a ≤ Real.exp b * M) : Real.exp (a - b) ≤ M := by
  rwa [Real.exp_sub, div_le_iff₀ (Real.exp_pos _), mul_comm]

section

variable {r : ℝ → ℝ} (hr : IsDesign r)

include hr in
/-- For large `n` every point of `[-1, 1]` is close to a node, and neighbouring nodes are close. -/
theorem exists_gap {δ : ℝ} (hδ : 0 < δ) : ∃ n₀ : ℕ, ∀ (closed : Bool) (n : ℕ), n₀ ≤ n → 2 ≤ n →
    ∀ x : Fin n → ℝ, IsNodes r closed n x → (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ i, |y - x i| ≤ δ) ∧
      ∀ i j : Fin n, (i : ℕ) + 1 = j → x j - x i ≤ δ := by
  set ε := min δ 1 / 3 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 3 := by
    rw [hε]
    have := min_le_right δ 1
    linarith
  have hεδ : 3 * ε ≤ δ := by
    rw [hε]
    have := min_le_left δ 1
    linarith
  -- the smallest mass of an interval of length `ε`
  have hc : ContinuousOn (fun a => cdf r (a + ε) - cdf r a) (Set.Icc (-1) (1 - ε)) := by
    refine ContinuousOn.sub ?_ (hr.continuousOn_cdf.mono (Set.Icc_subset_Icc_right (by linarith)))
    refine hr.continuousOn_cdf.comp (by fun_prop) fun a ha => ?_
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  obtain ⟨a₀, ha₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 (by linarith)) hc
  set μ := cdf r (a₀ + ε) - cdf r a₀ with hμ
  have hμ0 : 0 < μ := sub_pos.2 (hr.strictMonoOn_cdf ⟨ha₀.1, by linarith [ha₀.2]⟩
    ⟨by linarith [ha₀.1], by linarith [ha₀.2]⟩ (by linarith))
  refine ⟨⌈5 / μ⌉₊, fun closed n hn0 hn x hx => ?_⟩
  have hnμ : 5 ≤ n * μ := by
    have h1 := (Nat.le_ceil (5 / μ)).trans (Nat.cast_le.2 hn0)
    rwa [div_le_iff₀ hμ0] at h1
  have key : ∀ a ∈ Set.Icc (-1 : ℝ) (1 - ε), ∃ i, x i ∈ Set.Icc a (a + ε) := fun a ha =>
    exists_node_mem hr hn hx ⟨ha.1, by linarith [ha.2]⟩ ⟨by linarith [ha.1], by linarith [ha.2]⟩
      (hnμ.trans (mul_le_mul_of_nonneg_left (hmin ha) (Nat.cast_nonneg _)))
  constructor
  · intro y hy
    rcases le_total y 0 with h | h
    · obtain ⟨i, hi⟩ := key y ⟨hy.1, by linarith⟩
      exact ⟨i, abs_le.2 ⟨by linarith [hi.2], by linarith [hi.1]⟩⟩
    · obtain ⟨i, hi⟩ := key (y - ε) ⟨by linarith, by linarith [hy.2]⟩
      exact ⟨i, abs_le.2 ⟨by linarith [hi.2], by linarith [hi.1]⟩⟩
  · intro i j hij
    by_contra h
    push Not at h
    obtain ⟨k, hk⟩ := key (x i + ε) ⟨by linarith [(hx i).1.1], by linarith [(hx j).1.2]⟩
    have hs := hx.strictMono hr hn
    have h1 : i < k := hs.lt_iff_lt.1 (by linarith [hk.1])
    have h2 : k < j := hs.lt_iff_lt.1 (by linarith [hk.2])
    have h3 : (i : ℕ) < k := h1
    have h4 : (k : ℕ) < j := h2
    omega

include hr in
/-- Lemma 2 for the selected nodes. -/
theorem exists_selection_prod {γ : ℝ} (h0 : 0 < γ) (hγ : γ < 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (closed : Bool) (n : ℕ), 2 ≤ n → ∀ x : Fin n → ℝ, IsNodes r closed n x →
      ∃ S : Finset (Fin n), γ * n - 4 ≤ S.card ∧ (S.card : ℝ) ≤ γ * n + 4 ∧
        (∀ y ∈ Set.Icc (-1 : ℝ) 1,
          (∏ i ∈ S, |y - x i| ≤ Real.exp (n * potential (density r γ) y + C * Real.log n)) ∧
          (∀ i, ∏ j ∈ S.erase i, |y - x j| ≤
            Real.exp (n * potential (density r γ) y + C * Real.log n)) ∧
          (∃ i, Real.exp (n * potential (density r γ) y - C * Real.log n) ≤
            ∏ j ∈ S.erase i, |y - x j|) ∧
          ∀ i, y = x i → Real.exp (n * potential (density r γ) y - C * Real.log n) ≤
            ∏ j ∈ S.erase i, |y - x j|) ∧
        ∀ j ∉ S, ∃ i : Fin n, ∃ t : ℝ, (i : ℕ) + 1 = j ∧ t ∈ Set.Ioo (x i) (x j) ∧
          ∀ y ∈ Set.Icc (-1 : ℝ) 1, potential (density r γ) t ≤ potential (density r γ) y := by
  obtain ⟨k, hk⟩ := exists_node_sep hr
  have hr1 := hr.one_le_ratioMax
  obtain ⟨C, hC, H⟩ := exists_prod_bounds (ratioMax r) 5 1 k
  have hE := density_isExtremal hr h0
  have hmc : IsCirc (dens r γ) (ratioMax r) := (isCirc_dens hr h0).mono (max_le le_rfl (by linarith))
  refine ⟨C, hC, fun closed n hn x hx => ?_⟩
  obtain ⟨S, hd, hS⟩ := exists_selection hr h0 hγ hn hx
  have hsep := hk closed n hn x hx
  have hsep' : ∀ i j, i ≠ j → 2 * (1 / (n : ℝ) ^ k) ≤ |x i - x j| := fun i j hij => by
    rw [mul_one_div]
    exact hsep i j hij
  have hmass : |∫ y in (-1 : ℝ)..1, density r γ y| ≤ ratioMax r := by
    rw [hE.mass, abs_of_pos h0]
    linarith
  have h3 : Disc S x n (density r γ) 5 := fun z hz =>
    ⟨(hd z hz).1.trans (by norm_num), (hd z hz).2.trans (by norm_num)⟩
  have h4 : ∀ i, Disc (S.erase i) x n (density r γ) 5 := fun i z hz =>
    ⟨((hd.erase i) z hz).1.trans (by norm_num), ((hd.erase i) z hz).2.trans (by norm_num)⟩
  have hcard := (hd 1 ⟨by norm_num, le_rfl⟩).1
  rw [Finset.filter_true_of_mem fun i _ => (hx i).1.2, hE.mass] at hcard
  obtain ⟨hc1, hc2⟩ := abs_le.1 hcard
  refine ⟨S, by linarith, by linarith, fun y hy => ?_, hS⟩
  have K := H n hn (Fin n) S x n (density r γ) (Nat.cast_nonneg _) (by linarith)
    hE.integrable hmc hmass (fun i _ => (hx i).1) h3 y hy
  have K' := fun i => H n hn (Fin n) (S.erase i) x n (density r γ) (Nat.cast_nonneg _)
    (by linarith) hE.integrable hmc hmass (fun i _ => (hx i).1) (h4 i) y hy
  refine ⟨K.1, fun i => (K' i).1, ?_, fun i hi => (K' i).2 fun j hj => ?_⟩
  · obtain ⟨i, hi⟩ := exists_nearest hn hsep' y
    exact ⟨i, (K' i).2 fun j hj => hi j (Finset.ne_of_mem_erase hj)⟩
  · rw [hi]
    have h5 := hsep' i j (Finset.ne_of_mem_erase hj).symm
    have h6 : 0 ≤ 1 / (n : ℝ) ^ k := by positivity
    linarith

include hr in
theorem potential_sub_le {γ : ℝ} (h0 : 0 < γ) {y z : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1)
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    potential (density r γ) y - potential (density r γ) z ≤ rate r γ / 2 := by
  have hmc := isCirc_dens hr h0
  have h1 := potential_cos hmc (Real.arccos y)
  have h2 := potential_cos hmc (Real.arccos z)
  rw [Real.cos_arccos hy.1 hy.2] at h1
  rw [Real.cos_arccos hz.1 hz.2] at h2
  have h3 := cpot_le_pmax hmc (Real.arccos y)
  have h4 := pmin_le_cpot hmc (Real.arccos z)
  rw [rate_eq hr h0, osc, h1, h2]
  simp only [dens] at h3 h4 ⊢
  linarith

include hr in
/-- Section 3.3 of the written proof: the upper bound for the variance for `γ < 1`, by the rate at
any larger `γ' < 1`. -/
theorem variance_below_upper {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) {φ : ℕ → ℝ[X]}
    (hφ : IsOrthonormal (jacobi α β) φ) {γ γ' : ℝ} (h0 : 0 < γ) (hγ : γ < γ') (h1 : γ' < 1) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ (closed : Bool) (n : ℕ), n₀ ≤ n → 2 ≤ n → ∀ x : Fin n → ℝ,
      IsNodes r closed n x →
        variance φ x ⌊γ * n⌋₊ ≤ Real.exp (n * rate r γ' + C * Real.log n) := by
  have h0' : 0 < γ' := h0.trans hγ
  obtain ⟨C, hC, H⟩ := exists_selection_prod hr h0' h1
  refine ⟨4 * C + 3, ⌈4 / (γ' - γ)⌉₊, fun closed n hn0 hn x hx => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hinj := (hx.strictMono hr hn).injective
  obtain ⟨S, hS, -, hprod, -⟩ := H closed n hn x hx
  set p := ⌊γ * n⌋₊ with hp
  have hpn : (p : ℝ) ≤ γ * n := Nat.floor_le (by positivity)
  have hpS : p ≤ S.card := by
    have h2 := (Nat.le_ceil (4 / (γ' - γ))).trans (Nat.cast_le.2 hn0)
    rw [div_le_iff₀ (sub_pos.2 hγ)] at h2
    have h3 : (p : ℝ) ≤ S.card := by linarith
    exact_mod_cast h3
  have hpn' : p ≤ n := by
    have : (p : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  set L := Real.exp (n * (rate r γ' / 2) + 2 * C * Real.log n) with hL
  -- the Lagrange polynomials
  have hbasis : ∀ i ∈ S, ∀ y ∈ Set.Icc (-1 : ℝ) 1, |(Lagrange.basis S x i).eval y| ≤ L := by
    intro i hi y hy
    have h2 : |(Lagrange.basis S x i).eval y| =
        (∏ j ∈ S.erase i, |y - x j|) / ∏ j ∈ S.erase i, |x i - x j| := by
      rw [Lagrange.basis, eval_prod, Finset.abs_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
      rw [abs_mul, abs_inv, inv_mul_eq_div]
    have h3 := (hprod y hy).2.1 i
    have h4 := (hprod _ (hx i).1).2.2.2 i rfl
    rw [h2]
    refine (div_le_div₀ (Real.exp_pos _).le h3 (Real.exp_pos _) h4).trans ?_
    rw [← Real.exp_sub, hL]
    refine Real.exp_le_exp.2 ?_
    have h5 := mul_le_mul_of_nonneg_left (potential_sub_le hr h0' hy (hx i).1) hnp.le
    linarith
  have hw := isWeight_jacobi hα hβ
  have hV := variance_le_of_norm hw hφ hinj hpn' (K := (n * L) ^ 2) (by positivity) fun q hq => by
    set M := √(∑ i, q.eval (x i) ^ 2) with hM
    have hM2 : M ^ 2 = ∑ i, q.eval (x i) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hval : ∀ i, |q.eval (x i)| ≤ M := fun i => by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => q.eval (x i) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    have hsup : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |q.eval y| ≤ n * (M * L) := fun y hy => by
      have h2 := Lagrange.eq_interpolate (hinj.injOn (s := (S : Set (Fin n))))
        (lt_of_lt_of_le hq (by exact_mod_cast hpS))
      rw [h2, Lagrange.interpolate_apply, eval_finsetSum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i ∈ S, |(Polynomial.C (q.eval (x i)) * Lagrange.basis S x i).eval y| ≤
            ∑ _i ∈ S, M * L := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [eval_mul, eval_C, abs_mul]
            exact mul_le_mul (hval i) (hbasis i hi y hy) (abs_nonneg _) (Real.sqrt_nonneg _)
        _ = S.card * (M * L) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ n * (M * L) := by
            have h3 : (S.card : ℝ) ≤ n := by
              have := Finset.card_le_univ S
              rw [Fintype.card_fin] at this
              exact_mod_cast this
            gcongr
    refine (normSq_le_of_abs_le hα hβ hsup).trans (le_of_eq ?_)
    rw [← hM2]
    ring
  refine hV.trans (le_of_eq ?_)
  have h2 : (n : ℝ) * (n * L) ^ 2 = Real.exp (3 * Real.log n) * L ^ 2 := by
    have h3 : Real.exp (3 * Real.log n) = (n : ℝ) ^ 3 := by
      have h4 := Real.exp_nat_mul (Real.log n) 3
      rw [Real.exp_log hnp] at h4
      exact_mod_cast h4
    rw [h3]
    ring
  rw [h2, hL, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

include hr in
/-- Section 3.3 of the written proof: the lower bound for the variance for `γ < 1`, by the rate at
any smaller `γ' > 0`. -/
theorem variance_below_lower {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) {φ : ℕ → ℝ[X]}
    (hφ : IsOrthonormal (jacobi α β) φ) {γ γ' : ℝ} (h0 : 0 < γ') (hγ : γ' < γ) (h1 : γ < 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ C : ℝ, ∃ n₀ : ℕ, ∀ (closed : Bool) (n : ℕ), n₀ ≤ n → 2 ≤ n →
      ∀ x : Fin n → ℝ, IsNodes r closed n x →
        Real.exp (n * (rate r γ' - ε) - C * Real.log n) ≤ variance φ x ⌊γ * n⌋₊ := by
  have hmc := isCirc_dens hr h0
  obtain ⟨C, hC, H⟩ := exists_selection_prod hr h0 (hγ.trans h1)
  obtain ⟨C', hC', H'⟩ := exists_sq_sup_le hα hβ 1
  set U := potential (density r γ') with hU
  -- uniform continuity of the potential
  have huc : ContinuousOn U (Set.Icc (-1) 1) :=
    (potential_spec _ (density_isExtremal hr h0).integrable _ (ang_bound hmc)).2
  obtain ⟨δ, hδ, hδU⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous huc) (ε / 2) (by positivity)
  obtain ⟨n₀, hgap⟩ := exists_gap hr (half_pos hδ)
  refine ⟨2 * C + C' + (2 * C + 1) + (|Real.log 2| / Real.log 2 + 2) * 2,
    max n₀ ⌈6 / (γ - γ')⌉₊, fun closed n hn0 hn x hx => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hinj := (hx.strictMono hr hn).injective
  have hw := isWeight_jacobi hα hβ
  obtain ⟨S, -, hS, hprod, hnot⟩ := H closed n hn x hx
  set p := ⌊γ * n⌋₊ with hp
  have hpn : (p : ℝ) ≤ γ * n := Nat.floor_le (by nlinarith)
  have hpn1 : γ * n < p + 1 := Nat.lt_floor_add_one _
  have hSp : S.card < p := by
    have h2 := (Nat.le_ceil (6 / (γ - γ'))).trans (Nat.cast_le.2 ((le_max_right _ _).trans hn0))
    rw [div_le_iff₀ (sub_pos.2 hγ)] at h2
    have h3 : (S.card : ℝ) < p := by linarith
    exact_mod_cast h3
  have hpn' : p ≤ n := by
    have : (p : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  set q : ℝ[X] := ∏ i ∈ S, (X - Polynomial.C (x i)) with hq
  have hqd : q.natDegree = S.card := by
    rw [hq, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  have hqe : ∀ y, |q.eval y| = ∏ i ∈ S, |y - x i| := fun y => by
    rw [hq, eval_prod, Finset.abs_prod]
    simp
  -- the extreme values of the potential
  obtain ⟨φ₁, hφ₁⟩ := (isGreatest_pmax hmc).1
  obtain ⟨φ₂, hφ₂⟩ := (isLeast_pmin hmc).1
  set y₁ := Real.cos φ₁ with hy₁
  have hy₁I : y₁ ∈ Set.Icc (-1 : ℝ) 1 := cos_mem_Icc _
  have hUU : U y₁ - U (Real.cos φ₂) = rate r γ' / 2 := by
    rw [rate_eq hr h0, osc, hU, hy₁, potential_cos hmc, potential_cos hmc, ← hφ₁, ← hφ₂]
    simp only [dens]
    ring
  -- the maximum of `q`
  obtain ⟨y₀, hy₀, hmax⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, by norm_num⟩ (q.continuous.abs.continuousOn)
  set M := |q.eval y₀| with hM
  have hMle : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |q.eval y| ≤ M := fun y hy => hmax hy
  have hM0 : 0 ≤ M := abs_nonneg _
  have hMlow : Real.exp (n * U y₁ - C * Real.log n) ≤ 2 * (n : ℝ) ^ (2 : ℝ) * M := by
    obtain ⟨i, hi⟩ := (hprod y₁ hy₁I).2.2.1
    refine hi.trans ?_
    by_cases hiS : i ∈ S
    · have h2 : q = (X - Polynomial.C (x i)) * ∏ j ∈ S.erase i, (X - Polynomial.C (x j)) := by
        rw [hq]
        exact (Finset.mul_prod_erase S (fun j => X - Polynomial.C (x j)) hiS).symm
      have h3 := abs_div_le (K := 4 * (p : ℝ) ^ 2 * M / (1 - -1)) h2 (convex_Icc (-1 : ℝ) 1) (hx i).1
        (fun z hz => abs_deriv_le (hqd.trans_le hSp.le) (by norm_num) hMle hz) hy₁I
      have h4 : |(∏ j ∈ S.erase i, (X - Polynomial.C (x j))).eval y₁| =
          ∏ j ∈ S.erase i, |y₁ - x j| := by
        rw [eval_prod, Finset.abs_prod]
        simp
      rw [h4] at h3
      refine h3.trans ?_
      have h5 : (p : ℝ) ≤ n := by exact_mod_cast hpn'
      rw [Real.rpow_two]
      calc 4 * (p : ℝ) ^ 2 * M / (1 - -1) = 2 * (p : ℝ) ^ 2 * M := by ring
        _ ≤ _ := by gcongr
    · rw [Finset.erase_eq_of_notMem hiS, ← hqe]
      refine (hMle _ hy₁I).trans (le_mul_of_one_le_left hM0 ?_)
      rw [Real.rpow_two]
      nlinarith
  set E := |Real.log 2| / Real.log 2 + 2 with hE
  have hMlow' : Real.exp (n * U y₁ - (C + E) * Real.log n) ≤ M := by
    have h2 := exp_sub_le (hMlow.trans (mul_le_mul_of_nonneg_right (mul_rpow_le two_pos 2 hn) hM0))
    refine le_trans (Real.exp_le_exp.2 (le_of_eq ?_)) h2
    ring
  have hN : Real.exp (2 * n * U y₁ - (2 * (C + E) + C') * Real.log n) ≤ normSq (jacobi α β) q := by
    have h2 := H' n hn q (by
      rw [one_mul, hqd]
      exact_mod_cast hSp.le.trans hpn') y₀ hy₀
    rw [← sq_abs, ← hM] at h2
    have h3 : Real.exp (n * U y₁ - (C + E) * Real.log n) ^ 2 ≤ M ^ 2 := by gcongr
    rw [← Real.exp_nat_mul] at h3
    have h4 := exp_sub_le (h3.trans h2)
    refine le_trans (Real.exp_le_exp.2 (le_of_eq ?_)) h4
    push_cast
    ring
  -- the values at the nodes
  have hvals : ∑ i, q.eval (x i) ^ 2 ≤
      Real.exp (2 * n * (U (Real.cos φ₂) + ε / 2) + (2 * C + 1) * Real.log n) := by
    have h2 : ∀ i, q.eval (x i) ^ 2 ≤
        Real.exp (n * (U (Real.cos φ₂) + ε / 2) + C * Real.log n) ^ 2 := fun i => by
      by_cases hiS : i ∈ S
      · have : q.eval (x i) = 0 := by
          rw [hq, eval_prod, Finset.prod_eq_zero hiS (by simp)]
        rw [this, zero_pow two_ne_zero]
        exact sq_nonneg _
      · obtain ⟨j, t, hj, ht, hmin⟩ := hnot i hiS
        have h3 := (hgap closed n ((le_max_left _ _).trans hn0) hn x hx).2 j i hj
        have htI : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨(hx j).1.1.trans ht.1.le, ht.2.le.trans (hx i).1.2⟩
        have h4 := hδU _ (hx i).1 t htI (by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.2])]
          linarith [ht.1])
        rw [Real.dist_eq] at h4
        have h5 := (abs_lt.1 h4).2
        have h6 := hmin _ (cos_mem_Icc φ₂)
        have h7 : U (x i) ≤ U (Real.cos φ₂) + ε / 2 := by
          rw [hU] at h5 ⊢
          linarith
        rw [← sq_abs, hqe]
        have h8 := (hprod _ (hx i).1).1
        have h9 : 0 ≤ ∏ j ∈ S, |x i - x j| := Finset.prod_nonneg fun _ _ => abs_nonneg _
        refine pow_le_pow_left₀ h9 (h8.trans (Real.exp_le_exp.2 ?_)) 2
        have := mul_le_mul_of_nonneg_left h7 hnp.le
        linarith
    calc ∑ i, q.eval (x i) ^ 2 ≤ ∑ _i : Fin n, _ := Finset.sum_le_sum fun i _ => h2 i
      _ = n * Real.exp (n * (U (Real.cos φ₂) + ε / 2) + C * Real.log n) ^ 2 := by simp
      _ = _ := by
          rw [← Real.exp_nat_mul]
          nth_rewrite 1 [← Real.exp_log hnp]
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring
  have hfin := normSq_le_variance hw hφ hinj hpn' (q := q) (by
    rw [hq, degree_prod]
    simp only [degree_X_sub_C, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hSp)
  have hV0 := variance_nonneg φ x p
  have h2 := exp_sub_le (hN.trans (hfin.trans (mul_le_mul_of_nonneg_right hvals hV0)))
  refine le_trans (Real.exp_le_exp.2 (le_of_eq ?_)) h2
  have h3 : rate r γ' = 2 * (U y₁ - U (Real.cos φ₂)) := by linarith
  rw [h3]
  ring

end

end ExponentialWindow
