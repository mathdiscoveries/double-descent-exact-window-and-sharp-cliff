/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.GapIntegrals
public import ExponentialWindowDoubleDescentPolynomialRegression.Extremal

/-!
# Densities with one peak: the function `G` and formula (2.1)

Let `ρ = r η` be a design density with `r` even, nonincreasing on `[0, 1]` and not constant. The function `G = innerMean r`
falls from `r(0)` at `0` to `1` at `1` and takes each value strictly between them once. If `G(a(s)) = s` with `0 < a(s) < 1`
for `1 < s < r(0)`, then for `0 < x < 1`
`∫_1^{r(0)} x/√(x² - a(s)²) 1_{a(s) < x} ds = r(0) - r(x)`. As in the written proof, the push-forward of
`ds` under `a` is compared with the push-forward of `(2/π) dv dσ` under `T(v)/sin σ`, where `T` is the
generalized inverse `peakInv r` of `r` on `[0, 1]`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

variable {r : ℝ → ℝ}

/-! ## The values of `r` -/

theorem IsPeaked.abs (hp : IsPeaked r) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : r |x| = r x := by
  rcases abs_choice x with h | h
  · rw [h]
  · rw [h, hp.even x hx]

theorem IsPeaked.le_zero (hp : IsPeaked r) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : r x ≤ r 0 := by
  rw [← hp.abs hx]
  exact hp.antitoneOn ⟨le_rfl, zero_le_one⟩ ⟨abs_nonneg _, abs_le.2 hx⟩ (abs_nonneg _)

theorem IsPeaked.one_le (hp : IsPeaked r) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : r 1 ≤ r x := by
  rw [← hp.abs hx]
  exact hp.antitoneOn ⟨abs_nonneg _, abs_le.2 hx⟩ ⟨zero_le_one, le_rfl⟩ (abs_le.2 hx)

theorem IsPeaked.ratioMax_eq (hr : IsDesign r) (hp : IsPeaked r) : ratioMax r = r 0 := by
  obtain ⟨⟨x, hx, h⟩, -⟩ := hr.isGreatest
  exact le_antisymm (h ▸ hp.le_zero hx) (hr.le_ratioMax ⟨by norm_num, zero_le_one⟩)

theorem IsPeaked.ratioMin_eq (hr : IsDesign r) (hp : IsPeaked r) : ratioMin r = r 1 := by
  obtain ⟨⟨x, hx, h⟩, -⟩ := hr.isLeast
  exact le_antisymm (hr.ratioMin_le ⟨by norm_num, le_rfl⟩) (h ▸ hp.one_le hx)

theorem IsPeaked.lt_one_lt (hr : IsDesign r) (hp : IsPeaked r) : r 1 < 1 ∧ 1 < r 0 := by
  rw [← hp.ratioMin_eq hr, ← hp.ratioMax_eq hr]
  rcases hr.eq_one_or with h | h
  · obtain ⟨x, hx, h1⟩ := hp.not_constant
    exact absurd ((h x hx).trans (h 0 ⟨by norm_num, zero_le_one⟩).symm) h1
  · exact h

/-! ## The function `G` -/

/-- A continuous extension of `r` from `[-1, 1]` to the line. -/
def clampRatio (r : ℝ → ℝ) (x : ℝ) : ℝ := r (max (-1) (min 1 x))

theorem clampRatio_eq {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : clampRatio r x = r x := by
  rw [clampRatio, min_eq_right hx.2, max_eq_right hx.1]

theorem continuous_clampRatio (hr : ContinuousOn r (Set.Icc (-1) 1)) : Continuous (clampRatio r) :=
  hr.comp_continuous (by fun_prop) fun x => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem mul_sin_mem {a s : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc 0 (Real.pi / 2)) :
    a * Real.sin s ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2, Real.pi_pos])
  exact ⟨mul_nonneg ha.1 h1, (mul_le_of_le_one_left h1 ha.2).trans (Real.sin_le_one s)⟩

theorem Icc_zero_one_sub {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : x ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨by linarith [hx.1], hx.2⟩

theorem innerMean_eq_clamp {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    innerMean r a = 2 / Real.pi * ∫ s in (0 : ℝ)..(Real.pi / 2), clampRatio r (a * Real.sin s) := by
  rw [innerMean]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le (by positivity)] at hs
  exact (clampRatio_eq (Icc_zero_one_sub (mul_sin_mem ha hs))).symm

theorem intervalIntegrable_clamp_sin (hr : ContinuousOn r (Set.Icc (-1) 1)) (a c d : ℝ) :
    IntervalIntegrable (fun s => clampRatio r (a * Real.sin s)) volume c d :=
  ((continuous_clampRatio hr).comp (by fun_prop)).intervalIntegrable _ _

theorem continuousOn_innerMean (hr : ContinuousOn r (Set.Icc (-1) 1)) :
    ContinuousOn (innerMean r) (Set.Icc 0 1) := by
  have h1 : Continuous fun a => 2 / Real.pi * ∫ s in (0 : ℝ)..(Real.pi / 2), clampRatio r (a * Real.sin s) := by
    refine continuous_const.mul ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    exact (continuous_clampRatio hr).comp (by fun_prop)
  exact h1.continuousOn.congr fun a ha => innerMean_eq_clamp ha

theorem innerMean_zero : innerMean r 0 = r 0 := by
  have hp := Real.pi_pos
  simp only [innerMean, zero_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

theorem innerMean_one (hr : IsDesign r) (hp : IsPeaked r) : innerMean r 1 = 1 := by
  have hpi := Real.pi_pos
  have h0 := integral_mul_arcsine r
  have h1 : ∫ t in (-1 : ℝ)..1, r t * arcsine t = 1 := hr.mass
  rw [h1] at h0
  have hc := continuous_circRatio hr.continuousOn
  have h2 : ∫ θ in (0 : ℝ)..Real.pi, r (Real.cos θ) =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), circRatio r θ) + ∫ θ in (Real.pi / 2)..Real.pi, circRatio r θ :=
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)).symm
  have h3 : ∫ θ in (0 : ℝ)..(Real.pi / 2), r (1 * Real.sin θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), circRatio r θ := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi / 2) (circRatio r)
      (Real.pi / 2)
    rw [sub_zero, sub_self] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun θ _ => by
      simp only [circRatio, Real.cos_pi_div_two_sub, one_mul]
  have h4 : ∫ θ in (0 : ℝ)..(Real.pi / 2), circRatio r θ =
      ∫ θ in (Real.pi / 2)..Real.pi, circRatio r θ := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi / 2) (circRatio r) Real.pi
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun θ _ => by
      simp only [circRatio, Real.cos_pi_sub]
      exact (hp.even _ (cos_mem_Icc θ)).symm
  rw [innerMean, h3]
  rw [h2, ← h4] at h0
  field_simp at h0 ⊢
  linarith

theorem innerMean_antitoneOn (hr : IsDesign r) (hp : IsPeaked r) :
    AntitoneOn (innerMean r) (Set.Icc 0 1) := by
  intro a ha b hb hab
  have hpi := Real.pi_pos
  rw [innerMean_eq_clamp ha, innerMean_eq_clamp hb]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine intervalIntegral.integral_mono_on (by positivity)
    (intervalIntegrable_clamp_sin hr.continuousOn _ _ _)
    (intervalIntegrable_clamp_sin hr.continuousOn _ _ _) fun s hs => ?_
  have h1 := mul_sin_mem ha hs
  have h2 := mul_sin_mem hb hs
  rw [clampRatio_eq (Icc_zero_one_sub h1), clampRatio_eq (Icc_zero_one_sub h2)]
  exact hp.antitoneOn h1 h2 (mul_le_mul_of_nonneg_right hab
    (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2])))

/-- `G` is strictly decreasing where it is below its largest value. -/
theorem innerMean_lt (hr : IsDesign r) (hp : IsPeaked r) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a < b) (h : innerMean r b < r 0) :
    innerMean r b < innerMean r a := by
  have hpi := Real.pi_pos
  refine lt_of_le_of_ne (innerMean_antitoneOn hr hp ha hb hab.le) fun heq => h.ne ?_
  have hb0 : 0 < b := ha.1.trans_lt hab
  have hc := continuous_clampRatio hr.continuousOn
  -- the two integrands agree
  have h1 : ∀ s ∈ Set.Icc 0 (Real.pi / 2), r (b * Real.sin s) = r (a * Real.sin s) := by
    have hle : ∀ s ∈ Set.Icc 0 (Real.pi / 2), r (b * Real.sin s) ≤ r (a * Real.sin s) := fun s hs =>
      hp.antitoneOn (mul_sin_mem ha hs) (mul_sin_mem hb hs) (mul_le_mul_of_nonneg_right hab.le
        (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2])))
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs, hne⟩ := hcon
    have hpos : 0 < ∫ s in (0 : ℝ)..(Real.pi / 2),
        (clampRatio r (a * Real.sin s) - clampRatio r (b * Real.sin s)) := by
      refine intervalIntegral.integral_pos (by positivity)
        ((hc.comp (by fun_prop)).sub (hc.comp (by fun_prop))).continuousOn (fun u hu => ?_)
        ⟨s, hs, ?_⟩
      · have hu' := Set.Ioc_subset_Icc_self hu
        rw [clampRatio_eq (Icc_zero_one_sub (mul_sin_mem ha hu')),
          clampRatio_eq (Icc_zero_one_sub (mul_sin_mem hb hu'))]
        exact sub_nonneg.2 (hle u hu')
      · rw [clampRatio_eq (Icc_zero_one_sub (mul_sin_mem ha hs)),
          clampRatio_eq (Icc_zero_one_sub (mul_sin_mem hb hs))]
        exact sub_pos.2 (lt_of_le_of_ne (hle s hs) hne)
    rw [intervalIntegral.integral_sub (intervalIntegrable_clamp_sin hr.continuousOn _ _ _)
      (intervalIntegrable_clamp_sin hr.continuousOn _ _ _)] at hpos
    rw [innerMean_eq_clamp ha, innerMean_eq_clamp hb] at heq
    have h2 := mul_left_cancel₀ (by positivity) heq
    linarith
  set q := a / b with hq
  have hq0 : 0 ≤ q := div_nonneg ha.1 hb0.le
  have hq1 : q < 1 := (div_lt_one hb0).2 hab
  have hqb : q * b = a := div_mul_cancel₀ _ hb0.ne'
  have h2 : ∀ x ∈ Set.Icc (0 : ℝ) b, r x = r (q * x) := fun x hx => by
    have h3 : x / b ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hx.1 hb0.le, (div_le_one hb0).2 hx.2⟩
    have h4 := h1 (Real.arcsin (x / b)) ⟨Real.arcsin_nonneg.2 h3.1, Real.arcsin_le_pi_div_two _⟩
    rw [Real.sin_arcsin (by linarith [h3.1]) h3.2, mul_div_cancel₀ _ hb0.ne'] at h4
    rw [h4, hq]
    congr 1
    ring
  have h3 : ∀ x ∈ Set.Icc (0 : ℝ) b, ∀ k : ℕ, r x = clampRatio r (q ^ k * x) := by
    intro x hx k
    have hk : q ^ k * x ∈ Set.Icc 0 b := ⟨by have := hx.1; positivity,
      (mul_le_of_le_one_left hx.1 (pow_le_one₀ hq0 hq1.le)).trans hx.2⟩
    rw [clampRatio_eq (Icc_zero_one_sub ⟨hk.1, hk.2.trans hb.2⟩)]
    induction k with
    | zero => rw [pow_zero, one_mul]
    | succ k ih =>
      have hk' : q ^ k * x ∈ Set.Icc 0 b := ⟨by have := hx.1; positivity,
        (mul_le_of_le_one_left hx.1 (pow_le_one₀ hq0 hq1.le)).trans hx.2⟩
      rw [ih hk', h2 _ hk']
      congr 1
      ring
  have h4 : ∀ x ∈ Set.Icc (0 : ℝ) b, r x = r 0 := fun x hx => by
    have h5 : Tendsto (fun k : ℕ => clampRatio r (q ^ k * x)) atTop (𝓝 (clampRatio r (0 * x))) :=
      (hc.tendsto _).comp ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const x)
    rw [zero_mul, clampRatio_eq ⟨by norm_num, zero_le_one⟩] at h5
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun k => h3 x hx k) h5
  rw [innerMean, intervalIntegral.integral_congr (g := fun _ => r 0) fun s hs => ?_]
  · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp
  · rw [Set.uIcc_of_le (by positivity)] at hs
    have h5 := mul_sin_mem hb hs
    exact h4 _ ⟨h5.1, mul_le_of_le_one_right hb.1 (Real.sin_le_one s)⟩

theorem exists_innerMean (hr : IsDesign r) (hp : IsPeaked r) {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 (r 0)) :
    ∃! a : ℝ, a ∈ Set.Ioo (0 : ℝ) 1 ∧ innerMean r a = γ := by
  have h1 := intermediate_value_Ioo' zero_le_one (continuousOn_innerMean hr.continuousOn)
  rw [innerMean_zero, innerMean_one hr hp] at h1
  obtain ⟨a, ha, h2⟩ := h1 hγ
  refine ⟨a, ⟨ha, h2⟩, fun b ⟨hb, h3⟩ => ?_⟩
  have ha' := Set.Ioo_subset_Icc_self ha
  have hb' := Set.Ioo_subset_Icc_self hb
  rcases lt_trichotomy a b with h | h | h
  · have := innerMean_lt hr hp ha' hb' h (by rw [h3]; exact hγ.2)
    linarith
  · exact h.symm
  · have := innerMean_lt hr hp hb' ha' h (by rw [h2]; exact hγ.2)
    linarith

/-! ## The generalized inverse of `r` on `[0, 1]` -/

/-- `T(v)` is the greatest `t` in `[0, 1]` with `r(t) ≥ v`, or `0` if there is none. -/
def peakInv (r : ℝ → ℝ) (v : ℝ) : ℝ := sSup {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ v ≤ r t}

theorem peakInv_bdd (r : ℝ → ℝ) (v : ℝ) : BddAbove {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ v ≤ r t} :=
  ⟨1, fun _ ht => ht.1.2⟩

theorem peakInv_nonneg (r : ℝ → ℝ) (v : ℝ) : 0 ≤ peakInv r v :=
  Real.sSup_nonneg fun _ ht => ht.1.1

theorem peakInv_antitone (r : ℝ → ℝ) : Antitone (peakInv r) := by
  intro v v' h
  rcases Set.eq_empty_or_nonempty {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ v' ≤ r t} with h1 | h1
  · rw [peakInv, h1, Real.sSup_empty]
    exact peakInv_nonneg r v
  · exact csSup_le_csSup (peakInv_bdd r v) h1 fun t ht => ⟨ht.1, h.trans ht.2⟩

theorem peakInv_lt_iff (hr : ContinuousOn r (Set.Icc (-1) 1)) (hp : IsPeaked r) {v c : ℝ}
    (hv : v ≤ r 0) (hc : c ∈ Set.Icc (0 : ℝ) 1) : peakInv r v < c ↔ r c < v := by
  constructor
  · intro h
    by_contra h1
    exact h.not_ge (le_csSup (peakInv_bdd r v) ⟨hc, not_lt.1 h1⟩)
  · intro h
    have hcl : IsClosed {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ v ≤ r t} :=
      (hr.mono fun t ht => Icc_zero_one_sub ht).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hcomp : IsCompact {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ v ≤ r t} :=
      isCompact_Icc.of_isClosed_subset hcl fun t ht => ht.1
    have hm := hcomp.sSup_mem ⟨0, ⟨le_rfl, zero_le_one⟩, hv⟩
    by_contra h1
    have h2 := hp.antitoneOn hc hm.1 (not_lt.1 h1)
    have h3 := hm.2
    linarith

/-! ## Formula (2.1) -/

/-- `a(s)` solves `G(a(s)) = s` for `1 < s < r(0)`. -/
def IsInnerInv (r a : ℝ → ℝ) : Prop :=
  ∀ s ∈ Set.Ioo 1 (r 0), a s ∈ Set.Ioo (0 : ℝ) 1 ∧ innerMean r (a s) = s

variable {a : ℝ → ℝ}

theorem IsInnerInv.lt_iff (hr : IsDesign r) (hp : IsPeaked r) (ha : IsInnerInv r a) {s b : ℝ}
    (hs : s ∈ Set.Ioo 1 (r 0)) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hsb : s ≠ innerMean r b) :
    a s < b ↔ innerMean r b < s := by
  obtain ⟨h1, h2⟩ := ha s hs
  have h1' := Set.Ioo_subset_Icc_self h1
  constructor
  · intro h
    have := innerMean_antitoneOn hr hp h1' hb h.le
    rw [h2] at this
    exact lt_of_le_of_ne this hsb.symm
  · intro h
    by_contra h3
    have := innerMean_antitoneOn hr hp hb h1' (not_lt.1 h3)
    rw [h2] at this
    linarith

theorem IsInnerInv.antitoneOn (hr : IsDesign r) (hp : IsPeaked r) (ha : IsInnerInv r a) :
    StrictAntiOn a (Set.Ioo 1 (r 0)) := by
  intro s hs s' hs' h
  obtain ⟨h1, h2⟩ := ha s hs
  have h3 := (ha.lt_iff hr hp hs' (Set.Ioo_subset_Icc_self h1) (by rw [h2]; exact h.ne')).2
  exact h3 (by rwa [h2])

theorem IsInnerInv.aemeasurable (hr : IsDesign r) (hp : IsPeaked r) (ha : IsInnerInv r a) :
    AEMeasurable a (volume.restrict (Set.Ioo 1 (r 0))) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioo (ha.antitoneOn hr hp).antitoneOn

/-- The push-forward of `ds` under `a`. -/
theorem IsInnerInv.map_Iio (hr : IsDesign r) (hp : IsPeaked r) (ha : IsInnerInv r a) {b : ℝ}
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    (volume.restrict (Set.Ioo 1 (r 0))).map a (Set.Iio b) =
      ENNReal.ofReal (r 0 - innerMean r b) := by
  rw [Measure.map_apply_of_aemeasurable (ha.aemeasurable hr hp) measurableSet_Iio,
    Measure.restrict_apply' measurableSet_Ioo, ← Real.volume_Ioo]
  have h1 : 1 ≤ innerMean r b := by
    rw [← innerMean_one hr hp]
    exact innerMean_antitoneOn hr hp hb ⟨zero_le_one, le_rfl⟩ hb.2
  refine measure_congr ?_
  filter_upwards [Measure.ae_ne volume (innerMean r b)] with s hs
  refine propext ⟨fun h => ⟨?_, h.2.2⟩, fun h => ?_⟩
  · exact (ha.lt_iff hr hp h.2 hb hs).1 h.1
  · have h2 : s ∈ Set.Ioo 1 (r 0) := ⟨h1.trans_lt h.1, h.2⟩
    exact ⟨(ha.lt_iff hr hp h2 hb hs).2 h.1, h2⟩

/-- `T(v)/sin σ`. -/
def peakMap (r : ℝ → ℝ) (z : ℝ × ℝ) : ℝ := peakInv r z.1 / Real.sin z.2

theorem measurable_peakMap (r : ℝ → ℝ) : Measurable (peakMap r) :=
  ((peakInv_antitone r).measurable.comp measurable_fst).div
    (Real.measurable_sin.comp measurable_snd)

/-- The product measure `dv dσ` on `(r(1), r(0)) × (0, π/2)`. -/
def peakProd (r : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioo (r 1) (r 0))).prod (volume.restrict (Set.Ioo 0 (Real.pi / 2)))

instance (r : ℝ → ℝ) : IsFiniteMeasure (peakProd r) := by
  unfold peakProd
  infer_instance

theorem peakProd_Iio (hr : IsDesign r) (hp : IsPeaked r) {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    (peakProd r).map (peakMap r) (Set.Iio b) =
      ENNReal.ofReal (Real.pi / 2) * ENNReal.ofReal (r 0 - innerMean r b) := by
  have hpi := Real.pi_pos
  rw [Measure.map_apply (measurable_peakMap r) measurableSet_Iio, peakProd,
    Measure.prod_apply_symm (measurable_peakMap r measurableSet_Iio)]
  have h1 : ∀ σ ∈ Set.Ioo 0 (Real.pi / 2), (volume.restrict (Set.Ioo (r 1) (r 0)))
      ((fun v => (v, σ)) ⁻¹' (peakMap r ⁻¹' Set.Iio b)) =
      ENNReal.ofReal (r 0 - clampRatio r (b * Real.sin σ)) := fun σ hσ => by
    have hs : 0 < Real.sin σ := Real.sin_pos_of_pos_of_lt_pi hσ.1 (by linarith [hσ.2])
    have hm := mul_sin_mem hb (Set.Ioo_subset_Icc_self hσ)
    rw [Measure.restrict_apply' measurableSet_Ioo, clampRatio_eq (Icc_zero_one_sub hm),
      ← Real.volume_Ioo]
    congr 1
    ext v
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, peakMap, div_lt_iff₀ hs, Set.mem_Ioo]
    constructor
    · rintro ⟨h2, h3, h4⟩
      exact ⟨(peakInv_lt_iff hr.continuousOn hp h4.le hm).1 h2, h4⟩
    · rintro ⟨h2, h3⟩
      exact ⟨(peakInv_lt_iff hr.continuousOn hp h3.le hm).2 h2,
        (hp.one_le (Icc_zero_one_sub hm)).trans_lt h2, h3⟩
  have hint : IntervalIntegrable (fun σ => r 0 - clampRatio r (b * Real.sin σ)) volume 0 (Real.pi / 2) :=
    intervalIntegrable_const.sub (intervalIntegrable_clamp_sin hr.continuousOn _ _ _)
  rw [setLIntegral_congr_fun measurableSet_Ioo h1, ← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).1 hint), ←
    integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegrable_clamp_sin hr.continuousOn _ _ _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← ENNReal.ofReal_mul (by positivity),
    innerMean_eq_clamp hb]
  · congr 1
    field_simp
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun σ hσ => ?_)
    have hm := mul_sin_mem hb (Set.Ioo_subset_Icc_self hσ)
    simp only [Pi.zero_apply]
    rw [clampRatio_eq (Icc_zero_one_sub hm)]
    exact sub_nonneg.2 (hp.le_zero (Icc_zero_one_sub hm))

/-- The two push-forwards agree below `1`. -/
theorem map_eq (hr : IsDesign r) (hp : IsPeaked r) (ha : IsInnerInv r a) :
    (ENNReal.ofReal (Real.pi / 2) • (volume.restrict (Set.Ioo 1 (r 0))).map a).restrict (Set.Iio 1) =
      ((peakProd r).map (peakMap r)).restrict (Set.Iio 1) := by
  set μ := ENNReal.ofReal (Real.pi / 2) • (volume.restrict (Set.Ioo 1 (r 0))).map a with hμ
  set ν := (peakProd r).map (peakMap r) with hν
  have : IsFiniteMeasure μ := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have key : ∀ b ∈ Set.Icc (0 : ℝ) 1, μ (Set.Iio b) = ν (Set.Iio b) := fun b hb => by
    rw [hμ, hν, peakProd_Iio hr hp hb, Measure.smul_apply, ha.map_Iio hr hp hb, smul_eq_mul]
  have hz : μ (Set.Iio 0) = 0 := by
    rw [hμ, Measure.smul_apply, ha.map_Iio hr hp ⟨le_rfl, zero_le_one⟩, innerMean_zero, sub_self,
      ENNReal.ofReal_zero, smul_zero]
  refine ext_of_generate_finite _ (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iio ℝ))
    isPiSystem_Iio ?_ ?_
  · rintro _ ⟨b, rfl⟩
    rw [Measure.restrict_apply measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
      Set.Iio_inter_Iio]
    rcases le_total 0 (b ⊓ 1) with h | h
    · exact key _ ⟨h, inf_le_right⟩
    · rw [measure_mono_null (Set.Iio_subset_Iio h) hz,
        measure_mono_null (Set.Iio_subset_Iio h) ((key 0 ⟨le_rfl, zero_le_one⟩).symm.trans hz)]
  · rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    exact key 1 ⟨zero_le_one, le_rfl⟩

theorem measurable_gapRatio (x : ℝ) : Measurable (gapRatio x) := by
  unfold gapRatio
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) (by fun_prop) measurable_const

/-- **Formula (2.1).** -/
theorem lintegral_gapRatio (hr : IsDesign r) (hp : IsPeaked r) (ha : IsInnerInv r a) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∫⁻ s in Set.Ioo 1 (r 0), ENNReal.ofReal (gapRatio x (a s)) = ENNReal.ofReal (r 0 - r x) := by
  have hpi := Real.pi_pos
  set φ : ℝ → ENNReal := fun b => ENNReal.ofReal (gapRatio x b) with hφ
  have hφm : Measurable φ := (measurable_gapRatio x).ennreal_ofReal
  have hφ0 : ∀ b, 1 ≤ b → φ b = 0 := fun b hb => by
    rw [hφ]
    simp only
    rw [gapRatio, ite_eq_right (by linarith [hx.2]), ENNReal.ofReal_zero]
  have hres : ∀ μ : Measure ℝ, ∫⁻ b, φ b ∂μ.restrict (Set.Iio 1) = ∫⁻ b, φ b ∂μ := fun μ => by
    refine setLIntegral_eq_of_support_subset fun b hb => ?_
    by_contra h
    exact hb (hφ0 b (not_lt.1 h))
  have h1 := congrArg (fun μ : Measure ℝ => ∫⁻ b, φ b ∂μ) (map_eq hr hp ha)
  simp only [hres] at h1
  rw [lintegral_smul_measure, lintegral_map' hφm.aemeasurable (ha.aemeasurable hr hp),
    lintegral_map hφm (measurable_peakMap r), peakProd,
    lintegral_prod (fun z => φ (peakMap r z)) (hφm.comp (measurable_peakMap r)).aemeasurable] at h1
  have h2 : ∀ v ∈ Set.Ioo (r 1) (r 0),
      ∫⁻ σ in Set.Ioo 0 (Real.pi / 2), φ (peakMap r (v, σ)) =
        (Set.Ioi (r x)).indicator (fun _ => ENNReal.ofReal (Real.pi / 2)) v := fun v hv => by
    have h3 := peakInv_lt_iff hr.continuousOn hp hv.2.le (Set.Ioo_subset_Icc_self hx)
    by_cases h4 : r x < v
    · rw [Set.indicator_of_mem (show v ∈ Set.Ioi (r x) from h4)]
      exact lintegral_gapRatio_sin (peakInv_nonneg r v) (h3.2 h4)
    · rw [Set.indicator_of_notMem (show v ∉ Set.Ioi (r x) from h4)]
      exact lintegral_gapRatio_sin_zero hx.1 (not_lt.1 fun h => h4 (h3.1 h))
  rw [setLIntegral_congr_fun measurableSet_Ioo h2, lintegral_indicator measurableSet_Ioi,
    setLIntegral_const, Measure.restrict_apply measurableSet_Ioi, Set.Ioi_inter_Ioo,
    max_eq_left (hp.one_le (Icc_zero_one_sub (Set.Ioo_subset_Icc_self hx))), Real.volume_Ioo,
    smul_eq_mul] at h1
  exact (ENNReal.mul_right_inj (by simpa using hpi) ENNReal.ofReal_ne_top).1 h1

theorem integral_gapRatio_inv (hr : IsDesign r) (hp : IsPeaked r) (ha : IsInnerInv r a) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (fun s => gapRatio x (a s)) (Set.Ioo 1 (r 0)) ∧
      ∫ s in Set.Ioo 1 (r 0), gapRatio x (a s) = r 0 - r x := by
  have h := lintegral_gapRatio hr hp ha hx
  have hm : AEStronglyMeasurable (fun s => gapRatio x (a s)) (volume.restrict (Set.Ioo 1 (r 0))) :=
    ((measurable_gapRatio x).comp_aemeasurable (ha.aemeasurable hr hp)).aestronglyMeasurable
  have h0 : 0 ≤ᵐ[volume.restrict (Set.Ioo 1 (r 0))] fun s => gapRatio x (a s) :=
    Eventually.of_forall fun s => gapRatio_nonneg hx.1.le _
  constructor
  · refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal h0, h]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae h0 hm, h, ENNReal.toReal_ofReal]
    exact sub_nonneg.2 (hp.le_zero (Icc_zero_one_sub (Set.Ioo_subset_Icc_self hx)))

end ExponentialWindow
