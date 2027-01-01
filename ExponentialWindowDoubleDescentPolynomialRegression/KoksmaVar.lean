/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Koksma
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The Koksma inequality with the total variation, and truncated logarithms

If the points `t_i` follow the density `M h` up to `D` in the counting functions, then the sum of `g(t_i)` differs from
`M ∫ g h` by at most `D` times `|g(1)| + ∫ |g'|`. It is used for the difference of two truncated logarithms
`log max(|x-t|, δ)` and `log max(|x₀-t|, δ)`, whose total variation is at most `4 log (3 T/δ) + 10 π` for
`|x|, |x₀| ≤ T` and `0 < δ < T`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

variable {ι : Type} {s : Finset ι} {t : ι → ℝ} {M D : ℝ} {h : ℝ → ℝ}

theorem koksma_var (H : Disc s t M h D) (ht : ∀ i ∈ s, t i ∈ Set.Icc (-1 : ℝ) 1) (hi : IntervalIntegrable h volume (-1) 1)
    {g G : ℝ → ℝ} (hG : IntervalIntegrable G volume (-1) 1) (hg : ∀ y ∈ Set.Icc (-1 : ℝ) 1, g y = g 1 - ∫ v in y..1, G v) :
    |∑ i ∈ s, g (t i) - M * ∫ y in (-1 : ℝ)..1, g y * h y| ≤ D * (|g 1| + ∫ v in (-1 : ℝ)..1, |G v|) := by
  have h11 : (-1 : ℝ) ≤ 1 := by norm_num
  have hi' := (intervalIntegrable_iff_integrableOn_Ioo_of_le h11).1 hi
  have hG' := (intervalIntegrable_iff_integrableOn_Ioo_of_le h11).1 hG
  set I := Set.Ioo (-1 : ℝ) 1 with hI
  have hsub : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} := measurableSet_lt measurable_fst measurable_snd
  -- the tail integral of `G`
  have htail : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∫ v in y..1, G v = ∫ v in I, if y < v then G v else 0 := fun y hy => by
    rw [intervalIntegral.integral_of_le hy.2, integral_Ioc_eq_integral_Ioo]
    have h1 : (fun v => if y < v then G v else 0) = (Set.Ioi y).indicator G := by ext v; simp [Set.indicator_apply]
    rw [h1, setIntegral_indicator measurableSet_Ioi]
    congr 2
    ext v
    simp only [hI, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
    exact ⟨fun a => ⟨⟨hy.1.trans_lt a.1, a.2⟩, a.1⟩, fun a => ⟨a.2, a.1.2⟩⟩
  have hint : ∀ y : ℝ, Integrable (fun v => if y < v then G v else 0) (volume.restrict I) := fun y => by
    have h1 : (fun v => if y < v then G v else 0) = (Set.Ioi y).indicator G := by ext v; simp [Set.indicator_apply]
    rw [h1]; exact hG'.indicator measurableSet_Ioi
  -- the sum
  have h1 : ∑ i ∈ s, g (t i) = s.card * g 1 - ∫ v in I, G v * ((s.filter fun i => t i < v).card : ℝ) := by
    have h2 : ∀ v, G v * ((s.filter fun i => t i < v).card : ℝ) = ∑ i ∈ s, if t i < v then G v else 0 := fun v => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp_rw [h2]
    rw [integral_finsetSum _ fun i _ => hint (t i), Finset.sum_congr rfl fun i hi => (hg _ (ht i hi)).trans (by rw [htail _ (ht i hi)]),
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  -- the integral
  have hprod : Integrable (Function.uncurry fun y v : ℝ => if y < v then h y * G v else 0) ((volume.restrict I).prod (volume.restrict I)) := by
    have h2 : Integrable (fun q : ℝ × ℝ => h q.1 * G q.2) ((volume.restrict I).prod (volume.restrict I)) := hi'.mul_prod hG'
    refine (h2.indicator hsub).congr (Eventually.of_forall fun q => ?_)
    simp only [Function.uncurry, Set.indicator_apply, Set.mem_ofPred_eq]
  have hF : ∀ v ∈ I, ∫ y in I, (if y < v then h y * G v else 0) = G v * ∫ y in (-1 : ℝ)..v, h y := fun v hv => by
    have h2 : (fun y => if y < v then h y * G v else 0) = (Set.Iio v).indicator fun y => h y * G v := by ext y; simp [Set.indicator_apply]
    rw [h2, setIntegral_indicator measurableSet_Iio, integral_mul_const, intervalIntegral.integral_of_le hv.1.le, integral_Ioc_eq_integral_Ioo, mul_comm]
    congr 3
    ext y
    simp only [hI, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
    exact ⟨fun a => ⟨a.1.1, a.2⟩, fun a => ⟨⟨a.1, a.2.trans hv.2⟩, a.2⟩⟩
  have hGF : Integrable (fun v => G v * ∫ y in (-1 : ℝ)..v, h y) (volume.restrict I) :=
    hprod.integral_prod_right.congr ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hF))
  have h3 : ∫ y in (-1 : ℝ)..1, g y * h y = g 1 * (∫ y in (-1 : ℝ)..1, h y) - ∫ v in I, G v * ∫ y in (-1 : ℝ)..v, h y := by
    have h4 := integral_integral_swap hprod
    rw [setIntegral_congr_fun measurableSet_Ioo hF] at h4
    have h5 : ∀ y ∈ I, ∫ v in I, (if y < v then h y * G v else 0) = g 1 * h y - g y * h y := fun y hy => by
      have h6 : (fun v => if y < v then h y * G v else 0) = fun v => h y * if y < v then G v else 0 := by ext v; split_ifs <;> simp
      rw [h6, integral_const_mul, ← htail y (Set.Ioo_subset_Icc_self hy), hg y (Set.Ioo_subset_Icc_self hy)]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo h5] at h4
    have h7 : Integrable (fun y => g 1 * h y - g y * h y) (volume.restrict I) :=
      hprod.integral_prod_left.congr ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall h5))
    have h8 : Integrable (fun y => g y * h y) (volume.restrict I) :=
      ((hi'.const_mul (g 1)).sub h7).congr (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring)
    rw [integral_sub (hi'.const_mul (g 1)) h8, integral_const_mul] at h4
    rw [intervalIntegral.integral_of_le h11, integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le h11, integral_Ioc_eq_integral_Ioo]
    linarith
  have hcard : Integrable (fun v => G v * ((s.filter fun i => t i < v).card : ℝ)) (volume.restrict I) := by
    have h2 : ∀ v, G v * ((s.filter fun i => t i < v).card : ℝ) = ∑ i ∈ s, if t i < v then G v else 0 := fun v => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp_rw [h2]
    exact integrable_finsetSum _ fun i _ => hint (t i)
  have h5 : ∑ i ∈ s, g (t i) - M * ∫ y in (-1 : ℝ)..1, g y * h y = g 1 * (s.card - M * ∫ y in (-1 : ℝ)..1, h y) -
      ∫ v in I, G v * (((s.filter fun i => t i < v).card : ℝ) - M * ∫ y in (-1 : ℝ)..v, h y) := by
    have h6 : ∫ v in I, G v * (((s.filter fun i => t i < v).card : ℝ) - M * ∫ y in (-1 : ℝ)..v, h y) =
        (∫ v in I, G v * ((s.filter fun i => t i < v).card : ℝ)) - M * ∫ v in I, G v * ∫ y in (-1 : ℝ)..v, h y := by
      rw [← integral_const_mul, ← integral_sub hcard (hGF.const_mul M)]
      exact integral_congr_ae (Eventually.of_forall fun v => by simp only []; ring)
    rw [h6, h1, h3]
    ring
  have h6 : |(s.card : ℝ) - M * ∫ y in (-1 : ℝ)..1, h y| ≤ D := by
    have h7 := (H 1 ⟨by norm_num, le_rfl⟩).1
    rwa [Finset.filter_true_of_mem fun i hi => (ht i hi).2] at h7
  have h7 : |∫ v in I, G v * (((s.filter fun i => t i < v).card : ℝ) - M * ∫ y in (-1 : ℝ)..v, h y)| ≤ D * ∫ v in (-1 : ℝ)..1, |G v| := by
    rw [intervalIntegral.integral_of_le h11, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on ?_ (hG'.abs.const_mul D) measurableSet_Ioo fun v hv => ?_)
    · refine Integrable.abs (((hcard.sub (hGF.const_mul M))).congr (Eventually.of_forall fun v => ?_))
      simp only [Pi.sub_apply]; ring
    · rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (H v (Set.Ioo_subset_Icc_self hv)).2 (abs_nonneg _)
  rw [h5]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, mul_add]
  refine add_le_add ?_ h7
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h6 (abs_nonneg _)

end

/-! ## Truncated logarithms -/

section

/-- The logarithm of the distance to `x`, truncated at the distance `δ`. -/
def flog (δ x t : ℝ) : ℝ := Real.log (max |x - t| δ)

/-- The derivative of `flog δ x`. -/
def dflog (δ x v : ℝ) : ℝ := if δ < |v - x| then 1 / (v - x) else 0

theorem dflog_bound {δ : ℝ} (hδ : 0 < δ) (x v : ℝ) : |dflog δ x v| ≤ 1 / δ := by
  rw [dflog]
  split_ifs with h
  · rw [abs_div, abs_one]; exact one_div_le_one_div_of_le hδ h.le
  · rw [abs_zero]; positivity

theorem measurable_dflog (δ x : ℝ) : Measurable (dflog δ x) := by
  unfold dflog
  refine Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const

theorem intervalIntegrable_dflog {δ : ℝ} (hδ : 0 < δ) (x a b : ℝ) : IntervalIntegrable (dflog δ x) volume a b := by
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (M := 1 / δ) (by simp) (measurable_dflog δ x).aestronglyMeasurable
    (Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact dflog_bound hδ x v)

theorem continuous_flog {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : Continuous (flog δ x) := by
  unfold flog
  refine Continuous.log (by fun_prop) fun t => (lt_max_of_lt_right hδ).ne'

theorem hasDerivAt_flog {δ : ℝ} (hδ : 0 < δ) {x v : ℝ} (h1 : v ≠ x - δ) (h2 : v ≠ x + δ) : HasDerivAt (flog δ x) (dflog δ x v) v := by
  have hne : |v - x| ≠ δ := fun h => by
    rcases abs_choice (v - x) with a | a <;> rw [a] at h
    · exact h2 (by linarith)
    · exact h1 (by linarith)
  have hc : Continuous fun t : ℝ => |x - t| := by fun_prop
  rcases lt_or_gt_of_ne hne with h | h
  · rw [dflog, ite_eq_right (not_lt.2 h.le)]
    refine (hasDerivAt_const v (Real.log δ)).congr_of_eventuallyEq ?_
    rw [abs_sub_comm] at h
    filter_upwards [hc.continuousAt.eventually_lt_const h] with t ht
    rw [flog, max_eq_right ht.le]
  · rw [dflog, ite_eq_left h]
    have h0 : v - x ≠ 0 := fun h0 => by rw [h0, abs_zero] at h; linarith
    have h3 : HasDerivAt (fun t => Real.log (t - x)) (1 / (v - x)) v := ((hasDerivAt_id v).sub_const x).log h0
    refine h3.congr_of_eventuallyEq ?_
    rw [abs_sub_comm] at h
    filter_upwards [hc.continuousAt.eventually_const_lt h] with t ht
    rw [flog, max_eq_left ht.le, abs_sub_comm, Real.log_abs]

theorem flog_eq {δ : ℝ} (hδ : 0 < δ) (x : ℝ) {a b : ℝ} (hab : a ≤ b) : flog δ x a = flog δ x b - ∫ v in a..b, dflog δ x v := by
  have h := integral_eq_of_hasDerivAt_off_countable_of_le (flog δ x) (dflog δ x) hab (s := {x - δ, x + δ}) ((Set.countable_singleton _).insert _)
    (continuous_flog hδ x).continuousOn (fun v hv => by
      have h1 := hv.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h1
      exact hasDerivAt_flog hδ h1.1 h1.2) (intervalIntegrable_dflog hδ x a b)
  linarith

theorem log_le_flog {δ : ℝ} {x t : ℝ} (h : x ≠ t) : Real.log |x - t| ≤ flog δ x t :=
  Real.log_le_log (abs_pos.2 (sub_ne_zero.2 h)) (le_max_left _ _)

theorem flog_of_le {δ x t : ℝ} (h : δ ≤ |x - t|) : flog δ x t = Real.log |x - t| := by rw [flog, max_eq_left h]

/-- The truncation changes the potential little where the density is bounded. -/
theorem integral_flog_sub {δ x S : ℝ} {h : ℝ → ℝ} (hδ : 0 < δ) (hS : 0 ≤ S) (hi : IntervalIntegrable h volume (-1) 1)
    (hl : IntervalIntegrable (fun t => Real.log |x - t| * h t) volume (-1) 1)
    (h0 : ∀ᵐ t ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), 0 ≤ h t)
    (h1 : ∀ᵐ t ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), |x - t| ≤ δ → h t ≤ S) :
    0 ≤ (∫ t in (-1 : ℝ)..1, flog δ x t * h t) - potential h x ∧ (∫ t in (-1 : ℝ)..1, flog δ x t * h t) - potential h x ≤ 2 * S * δ := by
  have h11 : (-1 : ℝ) ≤ 1 := by norm_num
  have hf : IntervalIntegrable (fun t => flog δ x t * h t) volume (-1) 1 := hi.continuousOn_mul (continuous_flog hδ x).continuousOn
  rw [potential, ← intervalIntegral.integral_sub hf hl, intervalIntegral.integral_of_le h11, integral_Ioc_eq_integral_Ioo]
  have hne : ∀ᵐ t ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), t ≠ x := ae_restrict_of_ae (Measure.ae_ne volume x)
  have hd := (intervalIntegrable_iff_integrableOn_Ioo_of_le h11).1 (hf.sub hl)
  constructor
  · refine integral_nonneg_of_ae ?_
    filter_upwards [h0, hne] with t a1 a2
    rw [← sub_mul]
    exact mul_nonneg (sub_nonneg.2 (log_le_flog a2.symm)) a1
  · -- the majorant lives on `|x - t| ≤ δ`
    have hlog : IntervalIntegrable (fun t => Real.log (x - t)) volume (x - δ) (x + δ) := by
      have h2 := (intervalIntegral.intervalIntegrable_log' (a := δ) (b := -δ)).comp_sub_left x
      rwa [sub_neg_eq_add] at h2
    have hK' : IntervalIntegrable (fun t => S * (Real.log δ - Real.log (x - t))) volume (x - δ) (x + δ) :=
      (intervalIntegrable_const.sub hlog).const_mul S
    have hle : x - δ ≤ x + δ := by linarith
    have hK := (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hK'
    have hval : ∫ t in Set.Ioc (x - δ) (x + δ), S * (Real.log δ - Real.log (x - t)) = 2 * S * δ := by
      rw [← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub intervalIntegrable_const hlog, intervalIntegral.integral_const,
        intervalIntegral.integral_comp_sub_left (fun t => Real.log t) x, integral_log, smul_eq_mul]
      rw [show x - (x + δ) = -δ by ring, show x - (x - δ) = δ by ring, Real.log_neg_eq_log]
      ring
    have hKi : Integrable ((Set.Ioc (x - δ) (x + δ)).indicator fun t => S * (Real.log δ - Real.log (x - t))) := hK.integrable_indicator measurableSet_Ioc
    have hnn : ∀ t, t ≠ x → 0 ≤ (Set.Ioc (x - δ) (x + δ)).indicator (fun t => S * (Real.log δ - Real.log (x - t))) t := fun t htx => by
      by_cases ht : t ∈ Set.Ioc (x - δ) (x + δ)
      swap
      · rw [Set.indicator_of_notMem ht]
      rw [Set.indicator_of_mem ht]
      refine mul_nonneg hS (sub_nonneg.2 ?_)
      rw [← Real.log_abs (x - t)]
      exact Real.log_le_log (abs_pos.2 (sub_ne_zero.2 htx.symm)) (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    calc _ ≤ ∫ t in Set.Ioo (-1 : ℝ) 1, (Set.Ioc (x - δ) (x + δ)).indicator (fun t => S * (Real.log δ - Real.log (x - t))) t := by
          refine integral_mono_ae hd hKi.integrableOn ?_
          filter_upwards [h0, h1, hne] with t a1 a2 a3
          rw [← sub_mul]
          by_cases b : |x - t| ≤ δ
          · by_cases b2 : t ∈ Set.Ioc (x - δ) (x + δ)
            · rw [Set.indicator_of_mem b2, flog, max_eq_right b, Real.log_abs, mul_comm]
              refine mul_le_mul_of_nonneg_right (a2 b) (sub_nonneg.2 ?_)
              rw [← Real.log_abs (x - t)]
              exact Real.log_le_log (abs_pos.2 (sub_ne_zero.2 a3.symm)) b
            · have b3 : |x - t| = δ := by
                rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at b2
                obtain ⟨c1, c2⟩ := abs_le.1 b
                rcases b2 with b2 | b2
                · rw [abs_of_nonneg (by linarith)]; linarith
                · linarith
              rw [Set.indicator_of_notMem b2, flog, b3, max_self, sub_self, zero_mul]
          · rw [flog_of_le (not_le.1 b).le, sub_self, zero_mul]
            exact hnn t a3
      _ ≤ ∫ t, (Set.Ioc (x - δ) (x + δ)).indicator (fun t => S * (Real.log δ - Real.log (x - t))) t :=
          setIntegral_le_integral hKi ((Measure.ae_ne volume x).mono fun t ht => hnn t ht)
      _ = 2 * S * δ := by rw [integral_indicator measurableSet_Ioc, hval]

/-- The integral of `|1/(v-x) - 1/(v-x₀)|` over the truncated ranges. -/
theorem integral_abs_dflog_sub {δ T x x₀ : ℝ} (hδ : 0 < δ) (hδT : δ < T) (hx : |x| ≤ T) (hx₀ : |x₀| ≤ T) :
    ∫ v in (-1 : ℝ)..1, |dflog δ x v - dflog δ x₀ v| ≤ 4 * Real.log (3 * T / δ) + 10 * Real.pi := by
  have hT : 0 < T := hδ.trans hδT
  -- the near part
  set A : ℝ → ℝ → ℝ := fun z v => (Set.Ioc (z + δ) (z + 3 * T)).indicator (fun v => 1 / (v - z)) v +
    (Set.Icc (z - 3 * T) (z - δ)).indicator (fun v => 1 / (z - v)) v with hA
  have hAi : ∀ z, Integrable (A z) ∧ ∫ v, A z v = 2 * Real.log (3 * T / δ) := fun z => by
    have h1 : IntervalIntegrable (fun v => 1 / (v - z)) volume (z + δ) (z + 3 * T) := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.div continuousOn_const (continuous_id.sub continuous_const).continuousOn fun v hv => ?_)
      rw [Set.uIcc_of_le (by linarith)] at hv
      have h : 0 < v - z := by linarith [hv.1]
      exact h.ne'
    have h2 : IntervalIntegrable (fun v => 1 / (z - v)) volume (z - 3 * T) (z - δ) := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.div continuousOn_const (continuous_const.sub continuous_id).continuousOn fun v hv => ?_)
      rw [Set.uIcc_of_le (by linarith)] at hv
      have h : 0 < z - v := by linarith [hv.2]
      exact h.ne'
    have e1 : ∫ v in (z + δ)..(z + 3 * T), 1 / (v - z) = Real.log (3 * T / δ) := by
      rw [intervalIntegral.integral_comp_sub_right (fun u => 1 / u) z, add_sub_cancel_left, add_sub_cancel_left,
        integral_one_div_of_pos hδ (by linarith)]
    have e2 : ∫ v in (z - 3 * T)..(z - δ), 1 / (z - v) = Real.log (3 * T / δ) := by
      rw [intervalIntegral.integral_comp_sub_left (fun u => 1 / u) z, sub_sub_cancel, sub_sub_cancel,
        integral_one_div_of_pos hδ (by linarith)]
    have i1 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 h1).integrable_indicator measurableSet_Ioc
    have i2 := ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).1 h2).integrable_indicator measurableSet_Icc
    refine ⟨i1.add i2, ?_⟩
    rw [hA]
    simp only []
    rw [integral_add i1 i2, integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le (by linarith), e1, e2]
    ring
  have hA0 : ∀ z v, 0 ≤ A z v := fun z v => by
    refine add_nonneg (Set.indicator_nonneg (fun v hv => ?_) v) (Set.indicator_nonneg (fun v hv => ?_) v)
    · exact one_div_nonneg.2 (by linarith [hv.1])
    · exact one_div_nonneg.2 (by linarith [hv.2])
  have hAle : ∀ z v, |v - z| ≤ 3 * T → |dflog δ z v| ≤ A z v := fun z v hv => by
    rw [dflog]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := abs_le.1 hv
      rcases lt_abs.1 h with h3 | h3
      · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (Set.indicator_nonneg (fun v hv => ?_) v))
        · rw [Set.indicator_of_mem (show v ∈ Set.Ioc (z + δ) (z + 3 * T) from ⟨by linarith, by linarith⟩), abs_of_pos (one_div_pos.2 (by linarith))]
        · exact one_div_nonneg.2 (by linarith [hv.2])
      · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (Set.indicator_nonneg (fun v hv => ?_) v))
        · rw [Set.indicator_of_mem (show v ∈ Set.Icc (z - 3 * T) (z - δ) from ⟨by linarith, by linarith⟩), abs_div, abs_one,
            abs_sub_comm, abs_of_pos (by linarith)]
        · exact one_div_nonneg.2 (by linarith [hv.1])
    · rw [abs_zero]; exact hA0 z v
  -- the far part
  set W : ℝ → ℝ := fun v => 10 / T * (1 + (v / T) ^ 2)⁻¹ with hW
  have hWi : Integrable W := (integrable_inv_one_add_sq.comp_div hT.ne').const_mul _
  have hWv : ∫ v, W v = 10 * Real.pi := by
    rw [hW, integral_const_mul, Measure.integral_comp_div (fun u => (1 + u ^ 2)⁻¹) T, integral_univ_inv_one_add_sq, abs_of_pos hT, smul_eq_mul]
    field_simp
  have hW0 : ∀ v, 0 ≤ W v := fun v => by positivity
  have hpt : ∀ v, |dflog δ x v - dflog δ x₀ v| ≤ A x v + A x₀ v + W v := fun v => by
    obtain ⟨x1, x2⟩ := abs_le.1 hx
    obtain ⟨y1, y2⟩ := abs_le.1 hx₀
    by_cases h : |v| ≤ 2 * T
    · obtain ⟨v1, v2⟩ := abs_le.1 h
      have h1 := hAle x v (abs_le.2 ⟨by linarith, by linarith⟩)
      have h2 := hAle x₀ v (abs_le.2 ⟨by linarith, by linarith⟩)
      linarith [abs_sub (dflog δ x v) (dflog δ x₀ v), hW0 v]
    · rw [not_le] at h
      have h1 : |v| / 2 ≤ |v - x| := by linarith [abs_sub_abs_le_abs_sub v x]
      have h2 : |v| / 2 ≤ |v - x₀| := by linarith [abs_sub_abs_le_abs_sub v x₀]
      have hv0 : 0 < |v| := by linarith
      have h3 : 0 < |v - x| := by linarith
      have h4 : 0 < |v - x₀| := by linarith
      rw [dflog, dflog, ite_eq_left (by linarith), ite_eq_left (by linarith)]
      have h5 : 1 / (v - x) - 1 / (v - x₀) = (x - x₀) / ((v - x) * (v - x₀)) := by
        have := abs_pos.1 h3
        have := abs_pos.1 h4
        field_simp
        ring
      have h6 : |x - x₀| ≤ 2 * T := abs_le.2 ⟨by linarith, by linarith⟩
      have h7 : |(x - x₀) / ((v - x) * (v - x₀))| ≤ 8 * T / v ^ 2 := by
        rw [abs_div, abs_mul]
        calc _ ≤ 2 * T / (|v| / 2 * (|v| / 2)) := by gcongr
          _ = 8 * T / v ^ 2 := by rw [← sq_abs v]; field_simp; norm_num
      have h8 : 8 * T / v ^ 2 ≤ W v := by
        have h9 : 4 * T ^ 2 ≤ v ^ 2 := by rw [← sq_abs v]; nlinarith
        have h10 : 0 < v ^ 2 := by nlinarith
        have h11 : W v = 10 * T / (T ^ 2 + v ^ 2) := by rw [hW]; field_simp
        rw [h11, div_le_div_iff₀ h10 (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left h9 hT.le]
      rw [h5]
      linarith [hA0 x v, hA0 x₀ v]
  have htot : Integrable fun v => A x v + A x₀ v + W v := ((hAi x).1.add (hAi x₀).1).add hWi
  rw [intervalIntegral.integral_of_le (by norm_num)]
  calc _ ≤ ∫ v in Set.Ioc (-1 : ℝ) 1, (A x v + A x₀ v + W v) := by
        refine setIntegral_mono ?_ htot.integrableOn hpt
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 ((intervalIntegrable_dflog hδ x _ _).sub (intervalIntegrable_dflog hδ x₀ _ _))).abs
    _ ≤ ∫ v, (A x v + A x₀ v + W v) := setIntegral_le_integral htot (Eventually.of_forall fun v => by
        simp only [Pi.zero_apply]; linarith [hA0 x v, hA0 x₀ v, hW0 v])
    _ = _ := by
        have e1 : ∫ v, (A x v + A x₀ v + W v) = (∫ v, (A x v + A x₀ v)) + ∫ v, W v := integral_add ((hAi x).1.add (hAi x₀).1) hWi
        have e2 : ∫ v, (A x v + A x₀ v) = (∫ v, A x v) + ∫ v, A x₀ v := integral_add (hAi x).1 (hAi x₀).1
        rw [e1, e2, (hAi x).2, (hAi x₀).2, hWv]
        ring

end

end ExponentialWindow
