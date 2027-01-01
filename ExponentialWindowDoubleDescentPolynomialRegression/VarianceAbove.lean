/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.PeakGrowth

/-!
# The variance for `p ≥ n`, up to powers of `n`

The interpolants for the upper bound have the other nodes as zeros, and one more zero in each of `p - n`
consecutive intervals of mass `1/n` of the excess density: the end point farther from the node `x_i`. Both
bounds are uniform in `p` with `n ≤ p ≤ Γ n`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

variable {r : ℝ → ℝ} (hr : IsDesign r)

include hr in
/-- The zeros from the excess density, with their discrepancy. No zero is nearer to `z` than `δ` if the intervals within the
distance `δ` of `z` have a mass less than `1/n`. -/
theorem exists_excess_zeros_disc (Γ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ p : ℕ, n ≤ p →
    (p : ℝ) ≤ Γ * n → ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∃ y : Fin (p - n) → ℝ,
      (∀ v ∈ Set.Icc (-1 : ℝ) 1, ∏ j, |v - y j| ≤
        Real.exp (n * potential (excess r ((p : ℝ) / n)) v + C * Real.log n)) ∧
      Real.exp (n * potential (excess r ((p : ℝ) / n)) z - C * Real.log n) ≤ ∏ j, |z - y j| ∧
      (∀ j, y j ∈ Set.Icc (-1 : ℝ) 1) ∧ Disc Finset.univ y n (excess r ((p : ℝ) / n)) 1 ∧
      ∀ δ : ℝ, (∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ v ∈ Set.Icc (-1 : ℝ) 1, u ≤ v → |z - u| < δ → |z - v| < δ →
        (n : ℝ) * ∫ x in u..v, excess r ((p : ℝ) / n) x < 1) → ∀ j, δ ≤ |z - y j| := by
  have hr1 := hr.one_le_ratioMax
  set G := max (ratioMax r) Γ + ratioMax r with hG
  have hG1 : 1 ≤ G := by
    have := le_max_left (ratioMax r) Γ
    linarith
  obtain ⟨k, hk⟩ := exists_le_pow (2 * G ^ 2)
  obtain ⟨C, hC, H⟩ := exists_prod_bounds G 1 1 (k + 2)
  refine ⟨C, hC, fun n hn p hnp hpΓ z hz => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set γ := (p : ℝ) / n with hγ
  have hγ1 : 1 ≤ γ := (one_le_div hn0).2 (by exact_mod_cast hnp)
  have hγ0 : 0 < γ := by linarith
  have hγΓ : γ ≤ Γ := (div_le_iff₀ hn0).2 hpΓ
  have hmc : IsCirc (ang (excess r γ)) G := (isCirc_excess hr hγ0).mono (by
    rw [hG]
    gcongr)
  have hi := excess_integrable hr hγ0
  have h0 := excess_nonneg hr hγ1
  have hm : (n : ℝ) * ∫ x in (-1 : ℝ)..1, excess r γ x = ((p - n : ℕ) : ℝ) := by
    rw [integral_excess hr hγ0, Nat.cast_sub hnp, hγ]
    field_simp
  have hmass : |∫ x in (-1 : ℝ)..1, excess r γ x| ≤ G := by
    rw [integral_excess hr hγ0, abs_of_nonneg (by linarith)]
    have := le_max_right (ratioMax r) Γ
    linarith
  obtain ⟨b, hb⟩ := exists_cells hi hm
  have hii : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      IntervalIntegrable (excess r γ) volume u v := fun u hu v hv => hi.mono_set (by
    rw [Set.uIcc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]
    exact Set.uIcc_subset_Icc hu hv)
  have hmass1 : ∀ j < p - n, (n : ℝ) * ∫ x in b j..b (j + 1), excess r γ x = 1 := fun j hj => by
    obtain ⟨h1, h2⟩ := hb j hj.le
    obtain ⟨h3, h4⟩ := hb (j + 1) hj
    have h5 := intervalIntegral.integral_add_adjacent_intervals
      (hii (-1) ⟨le_rfl, by norm_num⟩ _ h1) (hii _ h1 _ h3)
    rw [← h5, mul_add, h2] at h4
    push_cast at h4
    linarith
  -- the length of an interval of mass `1`
  have hcell : ∀ j < p - n, b j + 2 / (n : ℝ) ^ (k + 2) ≤ b (j + 1) := fun j hj => by
    obtain ⟨h1, h2⟩ := hb j hj.le
    obtain ⟨h3, h4⟩ := hb (j + 1) hj
    have h6 := hmass1 j hj
    have hle : b j ≤ b (j + 1) := by
      by_contra h7
      push Not at h7
      have h8 : 0 ≤ ∫ x in b (j + 1)..b j, excess r γ x := by
        rw [intervalIntegral.integral_of_le h7.le, integral_Ioc_eq_integral_Ioo]
        exact integral_nonneg_of_ae (ae_mono (Measure.restrict_mono
          (Set.Ioo_subset_Ioo h3.1 h1.2) le_rfl) h0)
      rw [intervalIntegral.integral_symm] at h6
      nlinarith
    have h7 := (le_abs_self _).trans (abs_integral_le_sqrt (ang_bound hmc) h1.1 hle h3.2
      (by linarith))
    have h8 : 1 / (n : ℝ) / G ≤ √(b (j + 1) - b j) := by
      rw [div_le_iff₀ (by linarith), div_le_iff₀ hn0]
      nlinarith
    have h9 := (Real.le_sqrt' (by positivity)).1 h8
    have h10 : 2 / (n : ℝ) ^ (k + 2) ≤ (1 / (n : ℝ) / G) ^ 2 := by
      have h6 := hk n hn
      rw [div_div, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), pow_add]
      nlinarith [show (0 : ℝ) < n ^ 2 by positivity]
    linarith
  -- the farther end point
  have hy : ∀ j : Fin (p - n), ∃ y ∈ Set.Icc (b j) (b (j + 1)), 1 / (n : ℝ) ^ (k + 2) ≤ |z - y| ∧
      |z - b j| ≤ |z - y| ∧ |z - b (j + 1)| ≤ |z - y| :=
    fun j => by
      have h1 := hcell j j.2
      have h2 : 0 < 1 / (n : ℝ) ^ (k + 2) := by positivity
      have h3 : 2 / (n : ℝ) ^ (k + 2) = 2 * (1 / (n : ℝ) ^ (k + 2)) := by ring
      rw [h3] at h1
      rcases le_total z ((b j + b (j + 1)) / 2) with h | h
      · refine ⟨b (j + 1), ⟨by linarith, le_rfl⟩, ?_⟩
        have h4 : |z - b (j + 1)| = b (j + 1) - z := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        rw [h4]
        exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩, le_rfl⟩
      · refine ⟨b j, ⟨le_rfl, by linarith⟩, ?_⟩
        have h4 : |z - b j| = z - b j := abs_of_nonneg (by linarith)
        rw [h4]
        exact ⟨by linarith, le_rfl, abs_le.2 ⟨by linarith, by linarith⟩⟩
  choose y hy1 hy2 using hy
  have hyI : ∀ j, y j ∈ Set.Icc (-1 : ℝ) 1 := fun j =>
    ⟨(hb j j.2.le).1.1.trans (hy1 j).1, (hy1 j).2.trans (hb (j + 1) j.2).1.2⟩
  have hd := disc_of_cells hi h0 hn0.le hm hb hy1
  have K := fun v hv => H n hn (Fin (p - n)) Finset.univ y n (excess r γ) hn0.le (by linarith) hi hmc
    hmass (fun j _ => hyI j) hd v hv
  refine ⟨y, fun v hv => (K v hv).1, (K z hz).2 fun j _ => (hy2 j).1, hyI, hd, fun δ hδ j => ?_⟩
  by_contra h
  rw [not_le] at h
  have h1 := hcell j j.2
  have h2 : 0 < 2 / (n : ℝ) ^ (k + 2) := by positivity
  exact absurd (hmass1 j j.2) (hδ _ (hb j j.2.le).1 _ (hb (j + 1) j.2).1 (by linarith) ((hy2 j).2.1.trans_lt h) ((hy2 j).2.2.trans_lt h)).ne

include hr in
/-- Section 3.2 of the written proof: `p - n` further zeros that follow the density `h_γ - ρ`, for
`γ = p/n`, and keep away from one given point `z`. -/
theorem exists_excess_zeros (Γ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ p : ℕ, n ≤ p →
    (p : ℝ) ≤ Γ * n → ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∃ y : Fin (p - n) → ℝ,
      (∀ v ∈ Set.Icc (-1 : ℝ) 1, ∏ j, |v - y j| ≤
        Real.exp (n * potential (excess r ((p : ℝ) / n)) v + C * Real.log n)) ∧
      Real.exp (n * potential (excess r ((p : ℝ) / n)) z - C * Real.log n) ≤ ∏ j, |z - y j| := by
  obtain ⟨C, hC, h⟩ := exists_excess_zeros_disc hr Γ
  refine ⟨C, hC, fun n hn p hnp hpΓ z hz => ?_⟩
  obtain ⟨y, h1, h2, -⟩ := h n hn p hnp hpΓ z hz
  exact ⟨y, h1, h2⟩

include hr in
/-- Section 3.2 of the written proof: the upper bound for the variance for `n ≤ p ≤ Γ n`, up to a
power of `n`. -/
theorem exists_variance_upper {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) (Γ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : ℕ → ℝ[X], IsOrthonormal (jacobi α β) φ → ∀ (closed : Bool) (n : ℕ),
      2 ≤ n → ∀ x : Fin n → ℝ, IsNodes r closed n x → ∀ p : ℕ, n ≤ p → (p : ℝ) ≤ Γ * n →
        variance φ x p ≤ Real.exp (4 * n * osc (dens r ((p : ℝ) / n)) + C * Real.log n) := by
  obtain ⟨C, hC, H⟩ := exists_node_prod hr
  obtain ⟨C', hC', H'⟩ := exists_excess_zeros hr Γ
  refine ⟨2 * (2 * C + 2 * C') + 1, by positivity, ?_⟩
  intro φ hφ closed n hn x hx p hnp hpΓ
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hinj := (hx.strictMono hr hn).injective
  set γ := (p : ℝ) / n with hγ
  have hγ1 : 1 ≤ γ := (one_le_div hn0).2 (by exact_mod_cast hnp)
  have hγ0 : 0 < γ := by linarith
  have hmc := isCirc_dens hr hγ0
  set L := Real.exp (2 * n * osc (dens r γ) + (2 * C + 2 * C') * Real.log n) with hL
  have key : ∀ i, ∃ q : ℝ[X], q.degree < p ∧ (∀ j, q.eval (x j) = if j = i then 1 else 0) ∧
      ∀ v ∈ Set.Icc (-1 : ℝ) 1, |q.eval v| ≤ L := fun i => by
    obtain ⟨y, hy, hyi⟩ := H' n hn p hnp hpΓ (x i) (hx i).1
    rw [← hγ] at hy hyi
    set P : ℝ[X] := (∏ j ∈ Finset.univ.erase i, (X - Polynomial.C (x j))) *
      ∏ j, (X - Polynomial.C (y j)) with hP
    have hPe : ∀ v, |P.eval v| = (∏ j ∈ Finset.univ.erase i, |v - x j|) * ∏ j, |v - y j| := fun v => by
      rw [hP, eval_mul, abs_mul, eval_prod, eval_prod, Finset.abs_prod, Finset.abs_prod]
      simp
    have h1 := (H closed n hn x hx (x i) (hx i).1).2.2.2 i rfl
    have h2 : Real.exp (n * (potential (rho r) (x i) + potential (excess r γ) (x i)) -
        (C + C') * Real.log n) ≤ |P.eval (x i)| := by
      rw [hPe]
      refine le_trans (le_of_eq ?_) (mul_le_mul h1 hyi (Real.exp_pos _).le
        (Finset.prod_nonneg fun _ _ => abs_nonneg _))
      rw [← Real.exp_add]
      congr 1
      ring
    have hP0 : 0 < |P.eval (x i)| := (Real.exp_pos _).trans_le h2
    refine ⟨Polynomial.C (P.eval (x i))⁻¹ * P, ?_, fun j => ?_, fun v hv => ?_⟩
    · have hdeg : P.degree = ((n - 1 + (p - n) : ℕ) : WithBot ℕ) := by
        rw [hP, degree_mul, degree_prod, degree_prod]
        simp [degree_X_sub_C, Finset.card_erase_of_mem]
      rw [degree_C_mul (inv_ne_zero (abs_pos.1 hP0)), hdeg]
      exact_mod_cast (by omega : n - 1 + (p - n) < p)
    · rw [eval_mul, eval_C]
      split_ifs with h
      · rw [h]
        exact inv_mul_cancel₀ (abs_pos.1 hP0)
      · have : P.eval (x j) = 0 := by
          rw [hP, eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h, Finset.mem_univ j⟩)
            (by simp), zero_mul]
        rw [this, mul_zero]
    · rw [eval_mul, eval_C, abs_mul, abs_inv, inv_mul_le_iff₀ hP0]
      have h3 : |P.eval v| ≤ Real.exp (n * (potential (rho r) v + potential (excess r γ) v) +
          (C + C') * Real.log n) := by
        rw [hPe]
        refine (mul_le_mul ((H closed n hn x hx v hv).2.1 i) (hy v hv)
          (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Real.exp_pos _).le).trans (le_of_eq ?_)
        rw [← Real.exp_add]
        congr 1
        ring
      refine h3.trans (le_trans ?_ (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le))
      rw [hL, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h4 : ∀ v ∈ Set.Icc (-1 : ℝ) 1, potential (rho r) v + potential (excess r γ) v =
          2 * cpot 0 (dens r γ) (Real.arccos v) - Real.log 2 * γ := fun v hv => by
        have h5 := potential_rho_cos hr (Real.arccos v)
        have h6 := potential_excess_cos hr hγ0 (Real.arccos v)
        rw [Real.cos_arccos hv.1 hv.2] at h5 h6
        rw [h5, h6]
        ring
      rw [h4 v hv, h4 _ (hx i).1]
      have h5 := cpot_le_pmax hmc (Real.arccos v)
      have h6 := pmin_le_cpot hmc (Real.arccos (x i))
      have h7 : 2 * (n : ℝ) * (cpot 0 (dens r γ) (Real.arccos v) -
          cpot 0 (dens r γ) (Real.arccos (x i))) ≤ 2 * n * osc (dens r γ) := by
        rw [osc]
        gcongr
      linarith
  choose q hq1 hq2 hq3 using key
  have h1 := variance_le_of_interp (isWeight_jacobi hα hβ) hφ hinj hnp q hq1 hq2
  refine h1.trans ?_
  calc ∑ i, normSq (jacobi α β) (q i) ≤ ∑ _i : Fin n, L ^ 2 :=
        Finset.sum_le_sum fun i _ => normSq_le_of_abs_le hα hβ (hq3 i)
    _ = n * L ^ 2 := by simp
    _ = _ := by
        conv_lhs => rw [← Real.exp_log hn0]
        rw [hL, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring

include hr in
/-- The variance for `n ≤ p ≤ Γ n`. The lower bound holds with every node. -/
theorem exists_variance_bounds {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) (Γ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : ℕ → ℝ[X], IsOrthonormal (jacobi α β) φ → ∀ (closed : Bool) (n : ℕ),
      2 ≤ n → ∀ x : Fin n → ℝ, IsNodes r closed n x → ∀ p : ℕ, n ≤ p → (p : ℝ) ≤ Γ * n →
        Real.log (variance φ x p) ≤ n * rate r ((p : ℝ) / n) + C * Real.log n ∧
          ∀ i, n * rate r ((p : ℝ) / n) - 4 * n * (cpot 0 (dens r ((p : ℝ) / n)) (Real.arccos (x i)) -
            pmin (dens r ((p : ℝ) / n))) - C * Real.log n ≤ Real.log (variance φ x p) := by
  obtain ⟨C, hC, H⟩ := exists_variance_upper hr hα hβ Γ
  obtain ⟨C', hC', H'⟩ := exists_normSq_lower hr hα hβ Γ
  refine ⟨max C C', hC.trans (le_max_left _ _), ?_⟩
  intro φ hφ closed n hn x hx p hnp hpΓ
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hln : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hinj := (hx.strictMono hr hn).injective
  have hw := isWeight_jacobi hα hβ
  have hpos := variance_pos hw hφ hinj (by omega) (show 1 ≤ p by omega)
  have hγ0 : 0 < (p : ℝ) / n := by
    have : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    positivity
  rw [rate_eq hr hγ0]
  constructor
  · rw [Real.log_le_iff_le_exp hpos]
    refine (H φ hφ closed n hn x hx p hnp hpΓ).trans (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_right (le_max_left C C') hln
    linarith
  · intro i
    rw [Real.le_log_iff_exp_le hpos]
    have h1 := H' closed n hn x hx p hnp hpΓ i (fit φ x p (Pi.single i 1)) (degree_fit_lt hφ x p _)
      fun j => by
        rw [eval_fit hw hφ hinj hnp, Pi.single_apply]
    have h2 : normSq (jacobi α β) (fit φ x p (Pi.single i 1)) ≤ variance φ x p := by
      rw [variance_eq_sum hw hφ]
      refine Finset.single_le_sum (f := fun i => normSq (jacobi α β) (fit φ x p (Pi.single i 1)))
        (fun j _ => ?_) (Finset.mem_univ i)
      exact normSq_nonneg_of_comb hw hφ (degree_fit_lt hφ x p _)
    refine le_trans (Real.exp_le_exp.2 ?_) (h1.trans h2)
    have := mul_le_mul_of_nonneg_right (le_max_right C C') hln
    rw [osc]
    linarith

end

end ExponentialWindow
