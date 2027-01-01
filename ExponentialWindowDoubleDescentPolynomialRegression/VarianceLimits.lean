/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.LocalInterp
public import ExponentialWindowDoubleDescentPolynomialRegression.Converge

/-!
# Sums over the nodes as integrals

A sum `∑ a_i` over the nodes is the integral of the step function `n a_{i(t)}` against `ρ`, where
`i(t) = ⌊n R(t)⌋` and `R` is the distribution function of `ρ`. With the two bounds of Lemma 5 at almost
every point, dominated convergence gives the bounds for the variance.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-- The index of the cell of `t`. -/
def cellIdx (r : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℕ := ⌊(n : ℝ) * cdf r t⌋₊

section

variable {r : ℝ → ℝ} (hr : IsDesign r)

include hr

theorem cdf_mem {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : 0 < cdf r t ∧ cdf r t < 1 := by
  constructor
  · have := hr.strictMonoOn_cdf (by norm_num) (Set.Ioo_subset_Icc_self ht) ht.1
    rwa [cdf_neg_one] at this
  · have := hr.strictMonoOn_cdf (Set.Ioo_subset_Icc_self ht) (by norm_num) ht.2
    rwa [hr.cdf_one] at this

theorem cellIdx_lt {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : cellIdx r n t < n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h0, h1⟩ := cdf_mem hr ht
  rw [cellIdx, Nat.floor_lt (by positivity)]
  nlinarith

theorem tendsto_level_cellIdx (closed : Bool) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    Tendsto (fun n => level closed n (cellIdx r n t)) atTop (𝓝 (cdf r t)) := by
  obtain ⟨h0, h1⟩ := cdf_mem hr ht
  have h2 : Tendsto (fun n : ℕ => ((cellIdx r n t : ℕ) : ℝ) / n) atTop (𝓝 (cdf r t)) := by
    have := (tendsto_nat_floor_mul_div_atTop h0.le).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, cellIdx]
    rw [mul_comm]
  cases closed
  · have h3 := h2.add ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2))
    rw [mul_zero, add_zero] at h3
    refine h3.congr fun n => ?_
    simp only [level, Bool.false_eq_true, ite_false]
    ring
  · have h3 := (tendsto_div_levN true).mul h2
    rw [one_mul] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    simp only [level, levN, ite_true]
    field_simp

theorem aestronglyMeasurable_cell (n : ℕ) (a : ℕ → ℝ) :
    AEStronglyMeasurable (fun t => a (cellIdx r n t)) (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
  have h1 : AEMeasurable (cdf r) (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    (hr.continuousOn_cdf.mono Set.Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo
  have h2 : Measurable fun s : ℝ => a ⌊(n : ℝ) * s⌋₊ :=
    measurable_from_nat.comp (Nat.measurable_floor.comp (measurable_const.mul measurable_id))
  exact (h2.comp_aemeasurable h1).aestronglyMeasurable

/-- The sum over the nodes as an integral. -/
theorem integral_cell {n : ℕ} (hn : 0 < n) (a : ℕ → ℝ) :
    ∫ t in (-1 : ℝ)..1, n * a (cellIdx r n t) * rho r t = ∑ i ∈ Finset.range n, a i := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : ∀ i : ℕ, ∃ b ∈ Set.Icc (-1 : ℝ) 1, i ≤ n → cdf r b = (i : ℝ) / n := fun i => by
    by_cases hi : i ≤ n
    · have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
      obtain ⟨b, hb, h⟩ := hr.surjOn_cdf (t := (i : ℝ) / n) ⟨by positivity, (div_le_one hn0).2 hi'⟩
      exact ⟨b, hb, fun _ => h⟩
    · exact ⟨0, by norm_num, fun h => absurd h hi⟩
  choose b hbI hbc using hb
  have hinj := hr.strictMonoOn_cdf.injOn
  have hb0 : b 0 = -1 := hinj (hbI 0) (by norm_num) (by rw [hbc 0 (Nat.zero_le _), cdf_neg_one]; simp)
  have hbn : b n = 1 := hinj (hbI n) (by norm_num) (by
    rw [hbc n le_rfl, hr.cdf_one, div_self hn0.ne'])
  have hlt : ∀ i < n, b i < b (i + 1) := fun i hi => by
    refine (hr.strictMonoOn_cdf.lt_iff_lt (hbI i) (hbI (i + 1))).1 ?_
    rw [hbc i hi.le, hbc (i + 1) hi]
    push_cast
    gcongr
    linarith
  have hidx : ∀ i < n, ∀ t ∈ Set.Ioo (b i) (b (i + 1)), cellIdx r n t = i := fun i hi t ht => by
    have htI : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨(hbI i).1.trans ht.1.le, ht.2.le.trans (hbI (i + 1)).2⟩
    have h1 := hr.strictMonoOn_cdf (hbI i) htI ht.1
    have h2 := hr.strictMonoOn_cdf htI (hbI (i + 1)) ht.2
    rw [hbc i hi.le, div_lt_iff₀ hn0] at h1
    rw [hbc (i + 1) hi, lt_div_iff₀ hn0] at h2
    rw [cellIdx, Nat.floor_eq_iff (by nlinarith [Nat.cast_nonneg (α := ℝ) i])]
    push_cast at h2
    exact ⟨by linarith, by linarith⟩
  have hcong : ∀ i < n, Set.EqOn (fun t => n * a (cellIdx r n t) * rho r t)
      (fun t => n * a i * rho r t) (Set.Ioo (b i) (b (i + 1))) := fun i hi t ht => by
    simp only [hidx i hi t ht]
  have hint : ∀ i < n, IntervalIntegrable (fun t => n * a (cellIdx r n t) * rho r t) volume
      (b i) (b (i + 1)) := fun i hi => by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (hlt i hi).le]
    have h1 := (hr.intervalIntegrable (hbI i) (hbI (i + 1))).const_mul (n * a i)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (hlt i hi).le] at h1
    exact h1.congr_fun (hcong i hi).symm measurableSet_Ioo
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (n := n) hint
  rw [hb0, hbn] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [intervalIntegral.integral_congr_uIoo (g := fun t => n * a i * rho r t) (by
      rw [Set.uIoo_of_le (hlt i hi).le]
      exact hcong i hi), intervalIntegral.integral_const_mul,
    ← hr.cdf_sub (hbI i) (hbI (i + 1)), hbc i hi.le, hbc (i + 1) hi]
  push_cast
  field_simp
  ring

section

variable {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) {γ : ℝ} (hγ : ratioMax r ≤ γ)

/-- The limit of `n` times the squared norm of the interpolant at `x`. -/
def varDens (r : ℝ → ℝ) (α β γ x : ℝ) : ℝ := jacobi α β x / rho r x * invInterp (γ / r x)

include hα hβ hγ

theorem varDens_facts : (∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ varDens r α β γ x) ∧
    IntegrableOn (fun x => varDens r α β γ x * rho r x) (Set.Ioo (-1 : ℝ) 1) ∧
    ∫ x in Set.Ioo (-1 : ℝ) 1, varDens r α β γ x * rho r x = varLimit r (jacobi α β) γ := by
  have h1 : Set.EqOn (fun x => varDens r α β γ x * rho r x)
      (fun x => invInterp (γ / r x) * jacobi α β x) (Set.Ioo (-1 : ℝ) 1) := fun x hx => by
    have := hr.rho_pos hx
    simp only [varDens]
    field_simp
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · refine mul_nonneg (div_pos (jacobi_pos hα hβ hx) (hr.rho_pos hx)).le ?_
    exact invInterp_nonneg ((one_le_div (hr.pos x hx)).2
      ((hr.le_ratioMax (Set.Ioo_subset_Icc_self hx)).trans hγ))
  · have h2 := (integrals_converge r hr α β hα hβ).1 γ hγ
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at h2
    exact h2.congr_fun h1.symm measurableSet_Ioo
  · rw [setIntegral_congr_fun measurableSet_Ioo h1, varLimit,
      intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]

theorem aesm_varDens : AEStronglyMeasurable (varDens r α β γ)
    (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
  have h1 := (varDens_facts hr hα hβ hγ).2.1.aestronglyMeasurable
  have h2 : AEStronglyMeasurable (rho r) (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1
      hr.intervalIntegrable_rho).aestronglyMeasurable
  refine (h1.aemeasurable.div h2.aemeasurable).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact mul_div_cancel_right₀ _ (hr.rho_pos hx).ne'

/-- Lower bounds at every point give a lower bound for the sums. -/
theorem sum_lower {a : ℕ → ℕ → ℝ} (ha : ∀ n i, 0 ≤ a n i)
    (h : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      varDens r α β γ t - ε ≤ n * a n (cellIdx r n t)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, varLimit r (jacobi α β) γ - ε ≤ ∑ i ∈ Finset.range n, a n i := by
  obtain ⟨h0, h1, h2⟩ := varDens_facts hr hα hβ hγ
  have hD := aesm_varDens hr hα hβ hγ
  have hρ := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1 hr.intervalIntegrable_rho
  have key : Tendsto (fun n : ℕ => ∫ t in Set.Ioo (-1 : ℝ) 1,
      min (n * a n (cellIdx r n t)) (varDens r α β γ t) * rho r t) atTop
        (𝓝 (∫ t in Set.Ioo (-1 : ℝ) 1, varDens r α β γ t * rho r t)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => varDens r α β γ t * rho r t)
      (fun n => ?_) h1 (fun n => ?_) ?_
    · exact (((aestronglyMeasurable_cell hr n (a n)).const_mul (n : ℝ)).inf hD).mul
        hρ.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have b1 := (hr.rho_pos ht).le
      have b2 : 0 ≤ min (n * a n (cellIdx r n t)) (varDens r α β γ t) :=
        le_min (mul_nonneg (Nat.cast_nonneg _) (ha _ _)) (h0 t ht)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg b2 b1)]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) b1
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      refine Tendsto.mul_const _ (tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩)
      · filter_upwards [h t ht ((varDens r α β γ t - c) / 2) (by linarith)] with n hn
        exact lt_min (by linarith) hc
      · exact Eventually.of_forall fun n => (min_le_right _ _).trans_lt hc
  rw [h2] at key
  filter_upwards [key.eventually_const_lt (sub_lt_self _ hε), eventually_gt_atTop 0] with n hn hn0
  refine hn.le.trans ?_
  rw [← integral_cell hr hn0 (a n), intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_mono_on ?_ ?_ measurableSet_Ioo fun t ht =>
    mul_le_mul_of_nonneg_right (min_le_left _ _) (hr.rho_pos ht).le
  · refine h1.mono' ((((aestronglyMeasurable_cell hr n (a n)).const_mul (n : ℝ)).inf hD).mul
        hρ.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have b1 := (hr.rho_pos ht).le
    have b2 : 0 ≤ min (n * a n (cellIdx r n t)) (varDens r α β γ t) :=
      le_min (mul_nonneg (Nat.cast_nonneg _) (ha _ _)) (h0 t ht)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg b2 b1)]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) b1
  · refine hρ.bdd_mul (c := n * ∑ i ∈ Finset.range n, a n i)
      ((aestronglyMeasurable_cell hr n (a n)).const_mul (n : ℝ)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha _ _))]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact Finset.single_le_sum (f := a n) (fun i _ => ha n i)
      (Finset.mem_range.2 (cellIdx_lt hr hn0 ht))

/-- Upper bounds at every point give an upper bound for the sums, if the terms are at most `L/n`. -/
theorem sum_upper {a : ℕ → ℕ → ℝ} (ha : ∀ n i, 0 ≤ a n i) {L : ℝ}
    (hL : ∀ᶠ n : ℕ in atTop, ∀ i, n * a n i ≤ L)
    (h : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      n * a n (cellIdx r n t) ≤ varDens r α β γ t + ε) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∑ i ∈ Finset.range n, a n i ≤ varLimit r (jacobi α β) γ + ε := by
  obtain ⟨h0, h1, h2⟩ := varDens_facts hr hα hβ hγ
  have hD := aesm_varDens hr hα hβ hγ
  have hρ := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1 hr.intervalIntegrable_rho
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun t => max (n * a n (cellIdx r n t))
      (varDens r α β γ t) * rho r t) (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := fun n =>
    (((aestronglyMeasurable_cell hr n (a n)).const_mul (n : ℝ)).sup hD).mul hρ.aestronglyMeasurable
  have hbd : ∀ᶠ n : ℕ in atTop, ∀ᵐ t ∂volume.restrict (Set.Ioo (-1 : ℝ) 1),
      ‖max (n * a n (cellIdx r n t)) (varDens r α β γ t) * rho r t‖ ≤
        L * rho r t + varDens r α β γ t * rho r t := by
    filter_upwards [hL] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have b1 := (hr.rho_pos ht).le
    have b0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (ha n (cellIdx r n t))
    have b2 : 0 ≤ max (n * a n (cellIdx r n t)) (varDens r α β γ t) := le_max_of_le_left b0
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg b2 b1), ← add_mul]
    refine mul_le_mul_of_nonneg_right (max_le ?_ ?_) b1
    · linarith [hn (cellIdx r n t), h0 t ht]
    · linarith [hn (cellIdx r n t)]
  have hLi : IntegrableOn (fun t => L * rho r t + varDens r α β γ t * rho r t) (Set.Ioo (-1 : ℝ) 1) :=
    (hρ.const_mul L).add h1
  have key : Tendsto (fun n : ℕ => ∫ t in Set.Ioo (-1 : ℝ) 1,
      max (n * a n (cellIdx r n t)) (varDens r α β γ t) * rho r t) atTop
        (𝓝 (∫ t in Set.Ioo (-1 : ℝ) 1, varDens r α β γ t * rho r t)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall hmeas) hbd hLi ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    refine Tendsto.mul_const _ (tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩)
    · exact Eventually.of_forall fun n => hc.trans_le (le_max_right _ _)
    · filter_upwards [h t ht ((c - varDens r α β γ t) / 2) (by linarith)] with n hn
      exact max_lt (by linarith) hc
  rw [h2] at key
  filter_upwards [key.eventually_lt_const (lt_add_of_pos_right _ hε), hbd, hL, eventually_gt_atTop 0]
    with n hn hb hLn hn0
  refine le_trans ?_ hn.le
  rw [← integral_cell hr hn0 (a n), intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_mono_on ?_ (hLi.mono' (hmeas n) hb) measurableSet_Ioo fun t ht =>
    mul_le_mul_of_nonneg_right (le_max_left _ _) (hr.rho_pos ht).le
  refine hρ.bdd_mul (c := L) ((aestronglyMeasurable_cell hr n (a n)).const_mul (n : ℝ)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha _ _))]
  exact hLn _

end

variable {closed : Bool} {x : ∀ n : ℕ, Fin n → ℝ} (hx : ∀ n, 2 ≤ n → IsNodes r closed n (x n))
  {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) {φ : ℕ → ℝ[X]} (hφ : IsOrthonormal (jacobi α β) φ)
  {γ : ℝ} (hγ : ratioMax r ≤ γ) {p : ℕ → ℕ}
  (hp : Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 γ)) (hnp : ∀ᶠ n in atTop, n ≤ p n)

include hx hα hβ hφ hγ hp hnp

/-- The lower bound for the variance, for `p_n/n → γ ≥ γ₊`. -/
theorem variance_ge_limit {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, varLimit r (jacobi α β) γ - ε ≤ variance φ (x n) (p n) := by
  have hw := isWeight_jacobi hα hβ
  have hp1 : ∀ᶠ n in atTop, 1 ≤ p n := by
    filter_upwards [hnp, eventually_ge_atTop 1] with n h1 h2 using h2.trans h1
  have hnn : ∀ (n : ℕ) (y : Fin n → ℝ), 0 ≤ normSq (jacobi α β) (fit φ (x n) (p n) y) := fun n y =>
    normSq_nonneg_of_comb hw hφ (degree_fit_lt hφ _ _ _)
  have h := sum_lower hr hα hβ hγ (a := fun n i => if h : i < n then
      normSq (jacobi α β) (fit φ (x n) (p n) (Pi.single ⟨i, h⟩ 1)) else 0)
    (fun n i => by
      split_ifs with h
      · exact hnn n _
      · exact le_rfl)
    (fun t ht ε hε => by
      have h1 := local_lower hr hx ht (tendsto_level_cellIdx hr closed ht) hp hp1 hα hβ hφ hnp
        ((hr.le_ratioMax (Set.Ioo_subset_Icc_self ht)).trans hγ) hε
      filter_upwards [h1, eventually_gt_atTop 0] with n h2 hn
      have h3 := cellIdx_lt hr hn ht
      rw [dite_eq_left h3]
      exact h2 h3) hε
  filter_upwards [h] with n hn
  refine hn.trans (le_of_eq ?_)
  rw [variance_eq_sum hw hφ, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => dite_eq_left i.2

omit hr hα hβ hφ hγ hp hnp hx in
/-- The upper bound for a part of the variance that is stable. `R n` is a quadratic form on the data that is
at most the squared norm of the interpolant, and at most `C/n` times the squared length of the data. -/
theorem form_le_limit (hr : IsDesign r) (hx : ∀ n, 2 ≤ n → IsNodes r closed n (x n))
    (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) (hφ : IsOrthonormal (jacobi α β) φ) (hγ : ratioMax r ≤ γ)
    (hp : Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 γ)) (hnp : ∀ᶠ n in atTop, n ≤ p n)
    {R : ∀ n : ℕ, (Fin n → ℝ) → ℝ} {C : ℝ} (hC : 0 < C) (h0 : ∀ n y, 0 ≤ R n y)
    (h1 : ∀ n, ∀ y y' : Fin n → ℝ, ∀ t : ℝ, 0 < t → R n (y - y') ≤ (1 + t) * R n y + (1 + 1 / t) * R n y')
    (h2 : ∀ᶠ n in atTop, ∀ y, R n y ≤ normSq (jacobi α β) (fit φ (x n) (p n) y))
    (h3 : ∀ᶠ n : ℕ in atTop, ∀ y, R n y ≤ C / n * ∑ i, y i ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∑ i, R n (Pi.single i 1) ≤ varLimit r (jacobi α β) γ + ε := by
  have hw := isWeight_jacobi hα hβ
  have hp1 : ∀ᶠ n in atTop, 1 ≤ p n := by
    filter_upwards [hnp, eventually_ge_atTop 1] with n h1 h2 using h2.trans h1
  have hone : ∀ (n : ℕ) (i : Fin n), ∑ j, (Pi.single i 1 : Fin n → ℝ) j ^ 2 = 1 := fun n i => by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp) (by simp)]
    simp
  have h := sum_upper hr hα hβ hγ (L := C) (a := fun n i => if h : i < n then
      R n (Pi.single ⟨i, h⟩ 1) else 0)
    (fun n i => by
      split_ifs with h
      · exact h0 n _
      · exact le_rfl)
    (by
      filter_upwards [h3, eventually_gt_atTop 0] with n h4 hn i
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      split_ifs with h
      · have := h4 (Pi.single ⟨i, h⟩ 1)
        rw [hone, mul_one, le_div_iff₀ hn0] at this
        linarith
      · rw [mul_zero]; exact hC.le)
    (fun t ht ε hε => by
      set A := varDens r α β γ t with hA
      have hA0 : 0 ≤ A := (varDens_facts hr hα hβ hγ).1 t ht
      set τ := min 1 (ε / (4 * (A + 1))) with hτ
      have hτ0 : 0 < τ := lt_min one_pos (by positivity)
      set ε₁ := min (ε / 8) (ε / (4 * ((1 + 1 / τ) * C))) with hε₁
      have hε₁0 : 0 < ε₁ := lt_min (by positivity) (by positivity)
      have h4 := exists_local_interp hr hx ht (tendsto_level_cellIdx hr closed ht) hp hp1 hα hβ
        ((hr.le_ratioMax (Set.Ioo_subset_Icc_self ht)).trans hγ) hε₁0
      filter_upwards [h4, h2, h3, hnp, eventually_ge_atTop 2] with n h5 h6 h7 h8 hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have h9 := cellIdx_lt hr (by omega : 0 < n) ht
      rw [dite_eq_left h9]
      obtain ⟨q, hq, hq1, hq2⟩ := h5
      set y : Fin n → ℝ := fun l => q.eval (x n l) with hy
      set e : Fin n → ℝ := Pi.single ⟨cellIdx r n t, h9⟩ 1 with he
      have e1 : e = y - (y - e) := by rw [sub_sub_cancel]
      have e2 : ∑ l, (y - e) l ^ 2 ≤ ε₁ := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)) hq2
        rw [Pi.sub_apply, he, Pi.single_apply, hy]
        congr 2
        by_cases hl : (l : ℕ) = cellIdx r n t
        · rw [ite_eq_left hl, ite_eq_left (Fin.ext hl)]
        · rw [ite_eq_right hl, ite_eq_right fun h => hl (congrArg Fin.val h)]
      have e3 : n * R n y ≤ A + ε₁ := by
        refine le_trans (mul_le_mul_of_nonneg_left ((h6 y).trans ?_) hn0.le) hq1
        exact normSq_fit_le hw hφ ((hx n hn).strictMono hr hn).injective h8 y hq fun _ => rfl
      have e4 : n * R n (y - e) ≤ C * ε₁ := by
        have := (h7 (y - e)).trans (mul_le_mul_of_nonneg_left e2 (by positivity))
        calc n * R n (y - e) ≤ n * (C / n * ε₁) := by gcongr
          _ = _ := by field_simp
      have e5 := h1 n y (y - e) τ hτ0
      rw [← e1] at e5
      have e6 : (1 + 1 / τ) * (C * ε₁) ≤ ε / 4 := by
        have : ε₁ ≤ ε / (4 * ((1 + 1 / τ) * C)) := min_le_right _ _
        rw [le_div_iff₀ (by positivity)] at this
        linarith
      have e7 : τ * A ≤ ε / 4 := by
        have : τ ≤ ε / (4 * (A + 1)) := min_le_right _ _
        rw [le_div_iff₀ (by positivity)] at this
        nlinarith
      have e8 : ε₁ ≤ ε / 8 := min_le_left _ _
      have e9 : τ ≤ 1 := min_le_left _ _
      calc n * R n e ≤ n * ((1 + τ) * R n y + (1 + 1 / τ) * R n (y - e)) := by gcongr
        _ = (1 + τ) * (n * R n y) + (1 + 1 / τ) * (n * R n (y - e)) := by ring
        _ ≤ (1 + τ) * (A + ε₁) + (1 + 1 / τ) * (C * ε₁) := by gcongr
        _ ≤ A + ε := by nlinarith) hε
  filter_upwards [h] with n hn
  refine le_trans (le_of_eq ?_) hn
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [dite_eq_left i.2]

end

end ExponentialWindow
