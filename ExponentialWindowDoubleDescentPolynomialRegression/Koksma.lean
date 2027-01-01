/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Transfer
public import ExponentialWindowDoubleDescentPolynomialRegression.PolyBounds

/-!
# Lemma 2 of the written proof: products of distances and the potential

Points `t_i` follow a density `M h`, `M ≤ Γ n`, up to a bounded error in the counting function (`Disc`), and
`h` is at most a constant times `η`. The product of the distances `|x - t_i|` is then at most `e^{M U^h(x)}`
times a power of `n`. If no point is nearer to `x` than `n^{-k}`, it is also at least `e^{M U^h(x)}` divided
by a power of `n`. The logarithm is smoothed by
moving `x = cos φ` to the complex point `cos(φ + i s)`, with `s` a negative power of `n`, and its
sublevel sets are intervals.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-! ## Discrepancy -/

/-- The points `t i`, `i ∈ s`, follow the density `M h` on `[-1, 1]` with an error at most `D` in both
counting functions. -/
def Disc {ι : Type} (s : Finset ι) (t : ι → ℝ) (M : ℝ) (h : ℝ → ℝ) (D : ℝ) : Prop :=
  ∀ y ∈ Set.Icc (-1 : ℝ) 1,
    |((s.filter fun i => t i ≤ y).card : ℝ) - M * ∫ v in (-1 : ℝ)..y, h v| ≤ D ∧
      |((s.filter fun i => t i < y).card : ℝ) - M * ∫ v in (-1 : ℝ)..y, h v| ≤ D

section

variable {ι : Type} {s : Finset ι} {t : ι → ℝ} {M D B : ℝ} {h : ℝ → ℝ}

theorem Disc.nonneg (H : Disc s t M h D) : 0 ≤ D :=
  (abs_nonneg _).trans (H 0 ⟨by norm_num, zero_le_one⟩).1

theorem Disc.erase [DecidableEq ι] (H : Disc s t M h D) (i : ι) : Disc (s.erase i) t M h (D + 1) := by
  intro y hy
  have key : ∀ (p : ι → Prop) [DecidablePred p], |(((s.erase i).filter p).card : ℝ) -
      ((s.filter p).card : ℝ)| ≤ 1 := fun p _ => by
    rw [Finset.filter_erase]
    have h1 := Finset.card_erase_le (s := s.filter p) (a := i)
    have h2 := Finset.pred_card_le_card_erase (s := s.filter p) (a := i)
    have h3 : (((s.filter p).erase i).card : ℝ) ≤ (s.filter p).card := by exact_mod_cast h1
    have h4 : ((s.filter p).card : ℝ) ≤ ((s.filter p).erase i).card + 1 := by
      exact_mod_cast (by omega : (s.filter p).card ≤ ((s.filter p).erase i).card + 1)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨h1, h2⟩ := H y hy
  have h3 := key fun i => t i ≤ y
  have h4 := key fun i => t i < y
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  obtain ⟨c1, c2⟩ := abs_le.1 h3
  obtain ⟨d1, d2⟩ := abs_le.1 h4
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The counting error for an open interval. -/
theorem Disc.interval (H : Disc s t M h D) (ht : ∀ i ∈ s, t i ∈ Set.Icc (-1 : ℝ) 1)
    (hi : IntervalIntegrable h volume (-1) 1) {u v : ℝ} (huv : u < v) :
    |((s.filter fun i => t i ∈ Set.Ioo u v).card : ℝ) -
      M * ∫ y in Set.Ioo (-1 : ℝ) 1 ∩ Set.Ioo u v, h y| ≤ 2 * D := by
  classical
  have hi' := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1 hi
  -- both counting functions for all real `y`
  have h1 : ∀ y : ℝ, |((s.filter fun i => t i ≤ y).card : ℝ) -
      M * ∫ v in Set.Ioo (-1 : ℝ) 1 ∩ Set.Iio y, h v| ≤ D ∧
      |((s.filter fun i => t i < y).card : ℝ) -
        M * ∫ v in Set.Ioo (-1 : ℝ) 1 ∩ Set.Iio y, h v| ≤ D := fun y => by
    have hin : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∫ v in Set.Ioo (-1 : ℝ) 1 ∩ Set.Iio y, h v =
        ∫ v in (-1 : ℝ)..y, h v := fun y hy => by
      rw [intervalIntegral.integral_of_le hy.1, integral_Ioc_eq_integral_Ioo]
      congr 2
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le hy.2⟩, h.2⟩⟩
    rcases lt_or_ge y (-1) with hy | hy
    · have e1 : (s.filter fun i => t i ≤ y) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun i hi h => by linarith [(ht i hi).1]
      have e2 : (s.filter fun i => t i < y) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun i hi h => by linarith [(ht i hi).1]
      have e3 : Set.Ioo (-1 : ℝ) 1 ∩ Set.Iio y = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩
        linarith [h1.1]
      rw [e1, e2, e3]
      simpa using H.nonneg
    · rcases le_or_gt y 1 with hy' | hy'
      · rw [hin y ⟨hy, hy'⟩]
        exact H y ⟨hy, hy'⟩
      · have e1 : (s.filter fun i => t i ≤ y) = s.filter fun i => t i ≤ 1 :=
          Finset.filter_congr fun i hi => ⟨fun _ => (ht i hi).2, fun h => h.trans hy'.le⟩
        have e2 : (s.filter fun i => t i < y) = s.filter fun i => t i ≤ 1 :=
          Finset.filter_congr fun i hi => ⟨fun _ => (ht i hi).2, fun h => h.trans_lt hy'⟩
        have e3 : Set.Ioo (-1 : ℝ) 1 ∩ Set.Iio y = Set.Ioo (-1 : ℝ) 1 ∩ Set.Iio 1 := by
          ext z
          simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
          exact ⟨fun h => ⟨h.1, h.1.2⟩, fun h => ⟨h.1, h.1.2.trans hy'⟩⟩
        rw [e1, e2, e3, hin 1 ⟨by norm_num, le_rfl⟩]
        exact ⟨(H 1 ⟨by norm_num, le_rfl⟩).1, (H 1 ⟨by norm_num, le_rfl⟩).1⟩
  have h2 : ((s.filter fun i => t i ∈ Set.Ioo u v).card : ℝ) =
      (s.filter fun i => t i < v).card - (s.filter fun i => t i ≤ u).card := by
    have h3 : (s.filter fun i => t i < v) = (s.filter fun i => t i ≤ u) ∪
        s.filter fun i => t i ∈ Set.Ioo u v := by
      rw [← Finset.filter_or]
      refine Finset.filter_congr fun i _ => ⟨fun h => ?_, fun h => ?_⟩
      · rcases le_or_gt (t i) u with h4 | h4
        · exact Or.inl h4
        · exact Or.inr ⟨h4, h⟩
      · rcases h with h | h
        · exact h.trans_lt huv
        · exact h.2
    rw [h3, Finset.card_union_of_disjoint]
    · push_cast
      ring
    · refine Finset.disjoint_filter.2 fun i _ h h' => ?_
      exact h'.1.not_ge h
  have h3 : ∫ y in Set.Ioo (-1 : ℝ) 1 ∩ Set.Ioo u v, h y =
      (∫ y in Set.Ioo (-1 : ℝ) 1 ∩ Set.Iio v, h y) - ∫ y in Set.Ioo (-1 : ℝ) 1 ∩ Set.Iio u, h y := by
    have h4 : (Set.Ioo (-1 : ℝ) 1 ∩ Set.Iio v) =
        (Set.Ioo (-1 : ℝ) 1 ∩ Set.Iio u) ∪ (Set.Ioo (-1 : ℝ) 1 ∩ Set.Ico u v) := by
      rw [← Set.inter_union_distrib_left, Set.Iio_union_Ico_eq_Iio huv.le]
    have h5 : ∫ y in Set.Ioo (-1 : ℝ) 1 ∩ Set.Ioo u v, h y =
        ∫ y in Set.Ioo (-1 : ℝ) 1 ∩ Set.Ico u v, h y := by
      refine setIntegral_congr_set ?_
      exact Filter.EventuallyEqSet.inter (Eventually.of_forall fun _ => rfl) Ioo_ae_eq_Ico
    have hdis : Disjoint (Set.Ioo (-1 : ℝ) 1 ∩ Set.Iio u) (Set.Ioo (-1 : ℝ) 1 ∩ Set.Ico u v) :=
      Set.disjoint_left.2 fun z hz hz' => hz'.2.1.not_gt hz.2
    rw [h4, setIntegral_union hdis
      (measurableSet_Ioo.inter measurableSet_Ico) (hi'.mono_set Set.inter_subset_left)
      (hi'.mono_set Set.inter_subset_left), h5]
    ring
  rw [h2, h3]
  have h4 := abs_le.1 (h1 v).2
  have h5 := abs_le.1 (h1 u).1
  exact abs_le.2 ⟨by linarith [h4.1, h5.2], by linarith [h4.2, h5.1]⟩

/-! ## Sums of a function with sublevel sets of small counting error -/

theorem integral_indicator_lt {a K : ℝ} (ha : |a| ≤ K) :
    ∫ v in Set.Ioc (-K) K, (if a < v then (1 : ℝ) else 0) = K - a := by
  obtain ⟨h1, h2⟩ := abs_le.1 ha
  have h3 : (fun v : ℝ => if a < v then (1 : ℝ) else 0) = (Set.Ioi a).indicator 1 := by
    ext v
    simp [Set.indicator_apply]
  rw [h3, setIntegral_indicator measurableSet_Ioi]
  have h4 : Set.Ioc (-K) K ∩ Set.Ioi a = Set.Ioc a K := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h1.trans_lt h.1, h.2⟩, h.1⟩⟩
  rw [h4]
  simp only [Pi.one_apply]
  rw [setIntegral_const, Real.volume_real_Ioc_of_le h2, smul_eq_mul, mul_one]

/-- If every sublevel set of `g` has the counting error `E`, then the sum of `g` over the points differs
from `M ∫ g h` by at most `K D + 2 K E`, where `|g| ≤ K`. -/
theorem abs_sum_sub_le (H : Disc s t M h D) (ht : ∀ i ∈ s, t i ∈ Set.Icc (-1 : ℝ) 1)
    (hi : IntervalIntegrable h volume (-1) 1) {g : ℝ → ℝ} (hg : Measurable g) {K E : ℝ}
    (hK : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |g y| ≤ K)
    (hE : ∀ v : ℝ, |((s.filter fun i => g (t i) < v).card : ℝ) -
      M * ∫ y in Set.Ioo (-1 : ℝ) 1 ∩ {y | g y < v}, h y| ≤ E) :
    |∑ i ∈ s, g (t i) - M * ∫ y in (-1 : ℝ)..1, g y * h y| ≤ K * D + 2 * K * E := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 ⟨by norm_num, zero_le_one⟩)
  have hi' := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1 hi
  set I := Set.Ioo (-1 : ℝ) 1 with hI
  set F : ℝ → ℝ := fun v => ∫ y in I ∩ {y | g y < v}, h y with hF
  have hsub : MeasurableSet {q : ℝ × ℝ | g q.1 < q.2} :=
    measurableSet_lt (hg.comp measurable_fst) measurable_snd
  -- the sum as an integral
  have h1 : ∑ i ∈ s, g (t i) = K * s.card -
      ∫ v in Set.Ioc (-K) K, ((s.filter fun i => g (t i) < v).card : ℝ) := by
    have h2 : ∀ v, ((s.filter fun i => g (t i) < v).card : ℝ) =
        ∑ i ∈ s, if g (t i) < v then (1 : ℝ) else 0 := fun v => by
      rw [Finset.sum_boole]
    simp_rw [h2]
    rw [integral_finsetSum]
    · rw [Finset.sum_congr rfl fun i hi => integral_indicator_lt (hK _ (ht i hi)),
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    · intro i _
      refine Integrable.mono' (integrable_const (1 : ℝ)) (Measurable.aestronglyMeasurable
        (Measurable.ite measurableSet_Ioi measurable_const measurable_const)) ?_
      exact Eventually.of_forall fun v => by split_ifs <;> simp
  have hprod : Integrable (Function.uncurry fun y v : ℝ => h y * if g y < v then (1 : ℝ) else 0)
      ((volume.restrict I).prod (volume.restrict (Set.Ioc (-K) K))) := by
    have h2 : Integrable (fun q : ℝ × ℝ => h q.1)
        ((volume.restrict I).prod (volume.restrict (Set.Ioc (-K) K))) := hi'.comp_fst _
    refine (h2.bdd_mul (c := 1) (f := fun q : ℝ × ℝ => if g q.1 < q.2 then (1 : ℝ) else 0)
      (Measurable.ite hsub measurable_const measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun q => by split_ifs <;> simp)).congr
      (Eventually.of_forall fun q => ?_)
    simp only [Function.uncurry]
    ring
  have h2 : ∫ y in I, g y * h y = K * (∫ y in I, h y) - ∫ v in Set.Ioc (-K) K, F v := by
    have h3 := integral_integral_swap hprod
    have h4 : ∀ v, ∫ y in I, h y * (if g y < v then (1 : ℝ) else 0) = F v := fun v => by
      show _ = ∫ y in I ∩ {y | g y < v}, h y
      rw [← setIntegral_indicator (measurableSet_lt hg measurable_const)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs <;> simp
    simp_rw [h4] at h3
    have h5 : ∫ y in I, ∫ v in Set.Ioc (-K) K, h y * (if g y < v then (1 : ℝ) else 0) =
        ∫ y in I, (K * h y - g y * h y) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
      rw [integral_const_mul, integral_indicator_lt (hK y (Set.Ioo_subset_Icc_self hy))]
      ring
    rw [h5, integral_sub (hi'.const_mul K), integral_const_mul] at h3
    · linarith
    · exact hi'.bdd_mul hg.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun y hy => by
          rw [Real.norm_eq_abs]
          exact hK y (Set.Ioo_subset_Icc_self hy)))
  have hFi : Integrable F (volume.restrict (Set.Ioc (-K) K)) := by
    have h3 := hprod.integral_prod_right
    refine h3.congr (Eventually.of_forall fun v => ?_)
    rw [hF]
    simp only [Function.uncurry]
    rw [← setIntegral_indicator (measurableSet_lt hg measurable_const)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> simp
  have hNi : Integrable (fun v => ((s.filter fun i => g (t i) < v).card : ℝ))
      (volume.restrict (Set.Ioc (-K) K)) := by
    have h3 : ∀ v, ((s.filter fun i => g (t i) < v).card : ℝ) =
        ∑ i ∈ s, if g (t i) < v then (1 : ℝ) else 0 := fun v => by
      rw [Finset.sum_boole]
    simp_rw [h3]
    refine integrable_finsetSum _ fun i _ => ?_
    refine Integrable.mono' (integrable_const (1 : ℝ)) (Measurable.aestronglyMeasurable
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)) ?_
    exact Eventually.of_forall fun v => by split_ifs <;> simp
  have h3 : ∑ i ∈ s, g (t i) - M * ∫ y in (-1 : ℝ)..1, g y * h y =
      K * (s.card - M * ∫ y in I, h y) -
        ∫ v in Set.Ioc (-K) K, (((s.filter fun i => g (t i) < v).card : ℝ) - M * F v) := by
    have h4 : ∫ y in (-1 : ℝ)..1, g y * h y = ∫ y in I, g y * h y := by
      rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    rw [integral_sub hNi (hFi.const_mul M), integral_const_mul, h1, h4, h2]
    ring
  have h4 : |(s.card : ℝ) - M * ∫ y in I, h y| ≤ D := by
    have h5 := (H 1 ⟨by norm_num, le_rfl⟩).1
    rwa [Finset.filter_true_of_mem fun i hi => (ht i hi).2,
      intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo] at h5
  have h5 : |∫ v in Set.Ioc (-K) K, (((s.filter fun i => g (t i) < v).card : ℝ) - M * F v)| ≤
      2 * K * E := by
    have h6 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc (-K) K) (C := E)
      (f := fun v => ((s.filter fun i => g (t i) < v).card : ℝ) - M * F v) (by simp)
      fun v _ => hE v
    rw [Real.volume_real_Ioc_of_le (by linarith), Real.norm_eq_abs] at h6
    linarith
  rw [h3]
  refine (abs_sub _ _).trans (add_le_add ?_ h5)
  rw [abs_mul, abs_of_nonneg hK0]
  exact mul_le_mul_of_nonneg_left h4 hK0

/-! ## The smoothed logarithm -/

/-- `log|cos(φ + i s) - t|` for real `t`. -/
def slog (σ φ y : ℝ) : ℝ :=
  Real.log ((Real.cos φ * Real.cosh σ - y) ^ 2 + (Real.sin φ * Real.sinh σ) ^ 2) / 2

theorem slog_arg (σ φ θ : ℝ) :
    (Real.cos φ * Real.cosh σ - Real.cos θ) ^ 2 + (Real.sin φ * Real.sinh σ) ^ 2 =
      (Real.cosh σ - Real.cos (φ - θ)) * (Real.cosh σ - Real.cos (φ + θ)) := by
  have h1 := Real.sin_sq_add_cos_sq φ
  have h2 := Real.sin_sq_add_cos_sq θ
  have h3 := Real.cosh_sq σ
  rw [Real.cos_sub, Real.cos_add]
  have h4 : Real.sinh σ ^ 2 = Real.cosh σ ^ 2 - 1 := by linarith
  have h5 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linarith
  have h6 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith
  have e : (Real.sin φ * Real.sinh σ) ^ 2 = (1 - Real.cos φ ^ 2) * (Real.cosh σ ^ 2 - 1) := by
    rw [mul_pow, h4, h5]
  have e' : (Real.sin φ * Real.sin θ) ^ 2 = (1 - Real.cos φ ^ 2) * (1 - Real.cos θ ^ 2) := by
    rw [mul_pow, h5, h6]
  linear_combination e + e'

theorem slog_eq {σ : ℝ} (hσ : 0 < σ) (φ θ : ℝ) :
    slog σ φ (Real.cos θ) = lk σ (φ - θ) + lk σ (φ + θ) - Real.log 2 := by
  have h1 := kernel_pos hσ.ne' (φ - θ)
  have h2 := kernel_pos hσ.ne' (φ + θ)
  have h3 : (Real.cos φ * Real.cosh σ - Real.cos θ) ^ 2 + (Real.sin φ * Real.sinh σ) ^ 2 =
      (2 * Real.cosh σ - 2 * Real.cos (φ - θ)) * (2 * Real.cosh σ - 2 * Real.cos (φ + θ)) /
        (2 * 2) := by
    rw [slog_arg]
    ring
  rw [slog, h3, Real.log_div (by positivity) (by norm_num), Real.log_mul h1.ne' h2.ne',
    Real.log_mul (by norm_num) (by norm_num), lk, lk]
  ring

theorem measurable_slog (σ φ : ℝ) : Measurable (slog σ φ) := by
  unfold slog
  fun_prop

theorem slog_arg_ge {σ : ℝ} (φ : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    (Real.cosh σ - 1) ^ 2 ≤
      (Real.cos φ * Real.cosh σ - y) ^ 2 + (Real.sin φ * Real.sinh σ) ^ 2 ∧
      (Real.cos φ * Real.cosh σ - y) ^ 2 + (Real.sin φ * Real.sinh σ) ^ 2 ≤ (Real.cosh σ + 1) ^ 2 := by
  have h0 := Real.one_le_cosh σ
  rw [← Real.cos_arccos hy.1 hy.2, slog_arg]
  have h1 := Real.cos_le_one (φ - Real.arccos y)
  have h2 := Real.cos_le_one (φ + Real.arccos y)
  have h3 := Real.neg_one_le_cos (φ - Real.arccos y)
  have h4 := Real.neg_one_le_cos (φ + Real.arccos y)
  constructor
  · rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  · rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

theorem integral_slog (hm : IsCirc (ang h) B) {σ : ℝ} (hσ : 0 < σ) (φ : ℝ) :
    ∫ y in (-1 : ℝ)..1, slog σ φ y * h y =
      2 * cpot σ (ang h) φ - Real.log 2 * ∫ y in (-1 : ℝ)..1, h y := by
  have hi := hm.mul_integrable (f := fun θ => lk σ (φ - θ)) (a := 0) (b := 2 * Real.pi)
    ((intervalIntegrable_lk σ (φ - 0) (φ - 2 * Real.pi)).comp_sub_left φ |> fun h => by
      simpa using h)
  have hi' := hm.mul_integrable (f := fun θ => lk σ (φ + θ)) (a := 0) (b := 2 * Real.pi)
    ((intervalIntegrable_lk σ (φ + 0) (φ + 2 * Real.pi)).comp_add_left φ |> fun h => by
      simpa using h)
  rw [integral_mul_eq_cavg, integral_eq_cavg]
  have h1 : ∀ θ, slog σ φ (Real.cos θ) * ang h θ =
      (lk σ (φ - θ) * ang h θ + lk σ (φ + θ) * ang h θ) - Real.log 2 * ang h θ := fun θ => by
    rw [slog_eq hσ]
    ring
  simp_rw [h1]
  rw [cavg_sub (hi.add hi') ((hm.intervalIntegrable _ _).const_mul _), cavg_add hi hi', cavg_const_mul,
    ← cpot_eq hm, cpot_ang_neg hm]
  ring

theorem disc_slog (H : Disc s t M h D) (ht : ∀ i ∈ s, t i ∈ Set.Icc (-1 : ℝ) 1)
    (hi : IntervalIntegrable h volume (-1) 1) {σ : ℝ} (hσ : 0 < σ) (φ v : ℝ) :
    |((s.filter fun i => slog σ φ (t i) < v).card : ℝ) -
      M * ∫ y in Set.Ioo (-1 : ℝ) 1 ∩ {y | slog σ φ y < v}, h y| ≤ 2 * D := by
  set a := Real.cos φ * Real.cosh σ with ha
  set b := Real.sin φ * Real.sinh σ with hb
  have hpos : ∀ y ∈ Set.Icc (-1 : ℝ) 1, 0 < (a - y) ^ 2 + b ^ 2 := fun y hy => by
    refine lt_of_lt_of_le ?_ (slog_arg_ge φ hy).1
    have := Real.one_lt_cosh.2 hσ.ne'
    have : 0 < Real.cosh σ - 1 := by linarith
    positivity
  have hiff : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      (slog σ φ y < v ↔ (a - y) ^ 2 < Real.exp (2 * v) - b ^ 2) := fun y hy => by
    rw [slog, div_lt_iff₀ two_pos, Real.log_lt_iff_lt_exp (hpos y hy), mul_comm v]
    constructor <;> intro h <;> linarith
  rcases le_or_gt (Real.exp (2 * v) - b ^ 2) 0 with h0 | h0
  · have e1 : (s.filter fun i => slog σ φ (t i) < v) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun i hi h => by
        have := (hiff _ (ht i hi)).1 h
        nlinarith [sq_nonneg (a - t i)]
    have e2 : Set.Ioo (-1 : ℝ) 1 ∩ {y | slog σ φ y < v} = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      have := (hiff _ (Set.Ioo_subset_Icc_self h1)).1 h2
      nlinarith [sq_nonneg (a - y)]
    rw [e1, e2]
    simpa using H.nonneg
  · set ρ := √(Real.exp (2 * v) - b ^ 2) with hρ
    have hρ0 : 0 < ρ := Real.sqrt_pos.2 h0
    have hiff' : ∀ y ∈ Set.Icc (-1 : ℝ) 1, (slog σ φ y < v ↔ y ∈ Set.Ioo (a - ρ) (a + ρ)) :=
      fun y hy => by
        rw [hiff y hy, Real.sq_lt, Set.mem_Ioo]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have e1 : (s.filter fun i => slog σ φ (t i) < v) =
        s.filter fun i => t i ∈ Set.Ioo (a - ρ) (a + ρ) :=
      Finset.filter_congr fun i hi => hiff' _ (ht i hi)
    have e2 : Set.Ioo (-1 : ℝ) 1 ∩ {y | slog σ φ y < v} =
        Set.Ioo (-1 : ℝ) 1 ∩ Set.Ioo (a - ρ) (a + ρ) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact and_congr_right fun h1 => hiff' _ (Set.Ioo_subset_Icc_self h1)
    rw [e1, e2]
    exact H.interval ht hi (by linarith)

end

/-! ## Lemma 2 -/

section

variable {ι : Type} {s : Finset ι} {t : ι → ℝ} {M D B : ℝ} {h : ℝ → ℝ}

theorem sinh_le_two_mul {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) : Real.sinh σ ≤ 2 * σ := by
  have h2 := Real.sinh_sq σ
  have h3 := cosh_sub_one_le h0 h1
  have h4 := Real.one_le_cosh σ
  refine le_of_sq_le_sq ?_ (by linarith)
  have h5 : σ ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  rw [h2]
  nlinarith [sq_nonneg σ]

/-- The smoothed logarithm is at least the logarithm, and close to it away from the point. -/
theorem exp_slog_bounds {σ : ℝ} (h0 : 0 < σ) (h1 : σ ≤ 1) (φ : ℝ) {y : ℝ}
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |Real.cos φ - y| ≤ Real.exp (slog σ φ y) ∧
      Real.exp (slog σ φ y) ≤ |Real.cos φ - y| + 3 * σ := by
  have hc := cosh_sub_one_le h0.le h1
  have hc1 := Real.one_le_cosh σ
  have hc2 := Real.one_lt_cosh.2 h0.ne'
  obtain ⟨g1, -⟩ := slog_arg_ge (σ := σ) φ hy
  have hpos : 0 < (Real.cos φ * Real.cosh σ - y) ^ 2 + (Real.sin φ * Real.sinh σ) ^ 2 := by
    refine lt_of_lt_of_le ?_ g1
    have : 0 < Real.cosh σ - 1 := by linarith
    positivity
  have he : Real.exp (slog σ φ y) =
      √((Real.cos φ * Real.cosh σ - y) ^ 2 + (Real.sin φ * Real.sinh σ) ^ 2) := by
    rw [slog, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
    congr 1
    ring
  rw [he]
  constructor
  · rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have h2 := slog_arg σ φ (Real.arccos y)
    have h3 := slog_arg 0 φ (Real.arccos y)
    rw [Real.cos_arccos hy.1 hy.2] at h2 h3
    rw [Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero] at h3
    have h4 : (Real.cos φ - y) ^ 2 =
        (1 - Real.cos (φ - Real.arccos y)) * (1 - Real.cos (φ + Real.arccos y)) := by linarith
    rw [h2, h4]
    have h5 := Real.cos_le_one (φ - Real.arccos y)
    have h6 := Real.cos_le_one (φ + Real.arccos y)
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  · rw [Real.sqrt_le_left (by positivity)]
    have h2 := sinh_le_two_mul h0.le h1
    have h2' := Real.sinh_nonneg_iff.2 h0.le
    set a := Real.cos φ * Real.cosh σ - y with ha
    set b := Real.sin φ * Real.sinh σ with hb
    have h3 : |a| ≤ |Real.cos φ - y| + σ ^ 2 := by
      have : a = (Real.cos φ - y) + Real.cos φ * (Real.cosh σ - 1) := by rw [ha]; ring
      rw [this]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hc1)]
      calc |Real.cos φ| * (Real.cosh σ - 1) ≤ 1 * σ ^ 2 :=
            mul_le_mul (Real.abs_cos_le_one _) hc (by linarith) zero_le_one
        _ = σ ^ 2 := one_mul _
    have h4 : |b| ≤ 2 * σ := by
      rw [hb, abs_mul, abs_of_nonneg h2']
      calc |Real.sin φ| * Real.sinh σ ≤ 1 * (2 * σ) :=
            mul_le_mul (Real.abs_sin_le_one _) h2 h2' zero_le_one
        _ = 2 * σ := one_mul _
    have h5 : σ ^ 2 ≤ σ := by nlinarith
    have h6 : a ^ 2 + b ^ 2 ≤ (|a| + |b|) ^ 2 := by
      nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b]
    refine h6.trans ?_
    have h7 : |a| + |b| ≤ |Real.cos φ - y| + 3 * σ := by linarith
    have := abs_nonneg a
    have := abs_nonneg b
    gcongr

theorem abs_slog_le {k n : ℕ} (hn : 2 ≤ n) (φ : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |slog (1 / (n : ℝ) ^ k) φ y| ≤ (2 * k + 2) * Real.log n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln := log_two_le hn
  set σ := 1 / (n : ℝ) ^ k with hσ
  have h0 : 0 < σ := by positivity
  have h1 : σ ≤ 1 := by
    rw [hσ, div_le_one (by positivity)]
    exact one_le_pow₀ (by linarith)
  obtain ⟨g1, g2⟩ := slog_arg_ge (σ := σ) φ hy
  have hc := cosh_sub_one_le h0.le h1
  have hc' := one_add_sq_half_le_cosh σ
  have hσ2 : σ ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
  set A := (Real.cos φ * Real.cosh σ - y) ^ 2 + (Real.sin φ * Real.sinh σ) ^ 2 with hA
  have h2 : (σ ^ 2 / 2) ^ 2 ≤ A := le_trans (by gcongr; linarith) g1
  have h3 : A ≤ 2 ^ 4 := by
    refine g2.trans ?_
    have : Real.cosh σ + 1 ≤ 4 := by linarith
    have h4 := Real.one_le_cosh σ
    calc (Real.cosh σ + 1) ^ 2 ≤ 4 ^ 2 := by gcongr
      _ = 2 ^ 4 := by norm_num
  have hpos : 0 < (σ ^ 2 / 2) ^ 2 := by positivity
  have h4 := Real.log_le_log hpos h2
  have h5 := Real.log_le_log (hpos.trans_le h2) h3
  have h6 : Real.log ((σ ^ 2 / 2) ^ 2) = -(4 * k * Real.log n) - 2 * Real.log 2 := by
    rw [Real.log_pow, Real.log_div (by positivity) two_ne_zero, Real.log_pow, hσ,
      Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow]
    push_cast
    ring
  rw [h6] at h4
  rw [Real.log_pow] at h5
  push_cast at h5
  rw [slog, ← hA, abs_le]
  have h7 : 0 ≤ (k : ℝ) * Real.log n := by positivity
  constructor <;> nlinarith

/-- **Lemma 2** of the written proof, for real `x`. The points need not follow the density better than up
to a bounded number. -/
theorem exists_prod_bounds (B D Γ : ℝ) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, 2 ≤ n → ∀ (ι : Type) (s : Finset ι) (t : ι → ℝ) (M : ℝ) (h : ℝ → ℝ), 0 ≤ M →
      M ≤ Γ * n → IntervalIntegrable h volume (-1) 1 → IsCirc (ang h) B →
      |∫ y in (-1 : ℝ)..1, h y| ≤ B →
      (∀ i ∈ s, t i ∈ Set.Icc (-1 : ℝ) 1) → Disc s t M h D → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        ∏ i ∈ s, |x - t i| ≤ Real.exp (M * potential h x + C * Real.log n) ∧
          ((∀ i ∈ s, 1 / (n : ℝ) ^ k ≤ |x - t i|) →
            Real.exp (M * potential h x - C * Real.log n) ≤ ∏ i ∈ s, |x - t i|) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set D' := |D| with hD'
  set K := 2 * ((k + 1 : ℕ) : ℝ) + 2 with hK
  set E := |Γ| * |B| + 3 * (|Γ| * |B| + D') with hE
  have hK0 : 0 ≤ K := by positivity
  have hE0 : 0 ≤ E := by positivity
  refine ⟨K * D' + 2 * K * (2 * D') + E / Real.log 2, by positivity, ?_⟩
  intro n hn ι s t M h hM0 hM hi hm hmass ht H x hx
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hln : 0 < Real.log n := hl2.trans_le (log_two_le hn)
  have hB0 := hm.bound_nonneg
  have hD0 : D' = D := abs_of_nonneg H.nonneg
  have hB1 : |B| = B := abs_of_nonneg hB0
  have hΓ : M ≤ |Γ| * n := hM.trans (by gcongr; exact le_abs_self _)
  set φ := Real.arccos x with hφ
  have hxφ : Real.cos φ = x := Real.cos_arccos hx.1 hx.2
  set σ := 1 / (n : ℝ) ^ (k + 1) with hσ
  have hσ0 : 0 < σ := by positivity
  have hσn : σ * n = 1 / (n : ℝ) ^ k := by
    rw [hσ, pow_succ]
    field_simp
  have hσn' : σ * n ≤ 1 := by
    rw [hσn, div_le_one (by positivity)]
    exact one_le_pow₀ (by linarith)
  have hσ1 : σ ≤ 1 := by nlinarith
  have h1 := abs_sum_sub_le H ht hi (measurable_slog σ φ) (K := K * Real.log n) (E := 2 * D)
    (fun y hy => abs_slog_le hn φ hy) fun v => disc_slog H ht hi hσ0 φ v
  rw [integral_slog hm hσ0] at h1
  have h2 : potential h x = 2 * cpot 0 (ang h) φ - Real.log 2 * ∫ y in (-1 : ℝ)..1, h y := by
    rw [← hxφ]
    exact potential_cos hm φ
  have h3 := abs_cpot_sub_le hm hσ0.le φ
  have h4 : |M * (2 * cpot σ (ang h) φ - Real.log 2 * ∫ y in (-1 : ℝ)..1, h y) -
      M * potential h x| ≤ |Γ| * |B| := by
    rw [h2]
    have h5 : M * (2 * cpot σ (ang h) φ - Real.log 2 * ∫ y in (-1 : ℝ)..1, h y) -
        M * (2 * cpot 0 (ang h) φ - Real.log 2 * ∫ y in (-1 : ℝ)..1, h y) =
          M * 2 * (cpot σ (ang h) φ - cpot 0 (ang h) φ) := by ring
    rw [h5, abs_mul, abs_of_nonneg (by positivity)]
    calc M * 2 * |cpot σ (ang h) φ - cpot 0 (ang h) φ| ≤ (|Γ| * n) * 2 * (B * (σ / 2)) := by gcongr
      _ = |Γ| * B * (σ * n) := by ring
      _ ≤ |Γ| * B * 1 := by gcongr
      _ = |Γ| * |B| := by rw [hB1, mul_one]
  have hES : E ≤ E / Real.log 2 * Real.log n := le_mul_log hE0 hn
  have hKD : K * Real.log n * D + 2 * (K * Real.log n) * (2 * D) =
      (K * D' + 2 * K * (2 * D')) * Real.log n := by rw [hD0]; ring
  rw [hKD] at h1
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨b1, b2⟩ := abs_le.1 h4
  have hG0 : 0 ≤ 3 * (|Γ| * |B| + D') := by positivity
  have hprod : ∏ i ∈ s, Real.exp (slog σ φ (t i)) = Real.exp (∑ i ∈ s, slog σ φ (t i)) :=
    (Real.exp_sum _ _).symm
  constructor
  · calc ∏ i ∈ s, |x - t i| ≤ ∏ i ∈ s, Real.exp (slog σ φ (t i)) := by
          refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i hi => ?_
          rw [← hxφ]
          exact (exp_slog_bounds hσ0 hσ1 φ (ht i hi)).1
      _ ≤ _ := by
          rw [hprod]
          refine Real.exp_le_exp.2 ?_
          rw [add_mul]
          linarith
  · intro hsep
    -- the number of points
    have hcard : (s.card : ℝ) ≤ (|Γ| * |B| + D') * n := by
      have h5 := (abs_le.1 (H 1 ⟨by norm_num, le_rfl⟩).1).2
      rw [Finset.filter_true_of_mem fun i hi => (ht i hi).2] at h5
      have h6 : M * ∫ v in (-1 : ℝ)..1, h v ≤ |Γ| * n * |B| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_of_nonneg hM0]
        exact mul_le_mul hΓ (hmass.trans (le_abs_self _)) (abs_nonneg _) (by positivity)
      have h7 : D' ≤ D' * n := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
      rw [hD0] at h7 ⊢
      linarith
    have h5 : ∀ i ∈ s, Real.exp (slog σ φ (t i)) ≤ |x - t i| * Real.exp (3 / n) := fun i hi => by
      have h6 := (exp_slog_bounds hσ0 hσ1 φ (ht i hi)).2
      rw [hxφ] at h6
      refine h6.trans ?_
      have h7 : 3 * σ ≤ |x - t i| * (3 / n) := by
        calc 3 * σ = 1 / (n : ℝ) ^ k * (3 / n) := by
              rw [← hσn]
              field_simp
          _ ≤ _ := by
              have := hsep i hi
              gcongr
      have h8 := Real.add_one_le_exp (3 / (n : ℝ))
      nlinarith [abs_nonneg (x - t i)]
    have h6 : Real.exp (∑ i ∈ s, slog σ φ (t i)) ≤
        (∏ i ∈ s, |x - t i|) * Real.exp (3 * (|Γ| * |B| + D')) := by
      rw [← hprod]
      calc ∏ i ∈ s, Real.exp (slog σ φ (t i)) ≤ ∏ i ∈ s, (|x - t i| * Real.exp (3 / n)) :=
            Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) h5
        _ = (∏ i ∈ s, |x - t i|) * Real.exp (s.card * (3 / n)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_nat_mul]
        _ ≤ _ := by
            have h9 : 0 ≤ ∏ i ∈ s, |x - t i| := Finset.prod_nonneg fun i _ => abs_nonneg _
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h9
            calc (s.card : ℝ) * (3 / n) ≤ (|Γ| * |B| + D') * n * (3 / n) := by gcongr
              _ = _ := by field_simp
    have h7 : Real.exp (∑ i ∈ s, slog σ φ (t i) - 3 * (|Γ| * |B| + D')) ≤ ∏ i ∈ s, |x - t i| := by
      rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
      exact h6
    refine le_trans (Real.exp_le_exp.2 ?_) h7
    rw [add_mul]
    linarith

end

end ExponentialWindow
