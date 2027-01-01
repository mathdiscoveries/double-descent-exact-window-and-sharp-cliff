/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Transfer
public import ExponentialWindowDoubleDescentPolynomialRegression.Nodes

/-!
# Extremal densities, the shape of the rate and the duality

Parts (0), (1) and (2) of the statement that concern potential theory only. The conditions of
`IsExtremal` are carried to the circle, where existence, uniqueness and monotonicity were proved
for one constrained problem (`Upper`). The problem for `γ < 1` is the same problem for the negative
functions. Sections 1.1 to 1.3 of the written proof.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-! ## Small additions on the circle -/

theorem cpot_refl {m : ℝ → ℝ} {B : ℝ} (hm : IsCirc m B) (s φ : ℝ) :
    cpot s (fun θ => m (-θ)) φ = cpot s m (-φ) := by
  rw [cpot, cpot, ← cavg_neg (f := fun t => lk s t * m (-(φ + t))) (fun t => by
    change lk s (t + 2 * Real.pi) * m (-(φ + (t + 2 * Real.pi))) = lk s t * m (-(φ + t))
    rw [lk_periodic, show -(φ + (t + 2 * Real.pi)) = -(φ + t) - 2 * Real.pi by ring,
      hm.periodic.sub_eq])]
  simp only [lk_neg]
  congr 1
  ext t
  rw [show -(φ + -t) = -φ + t by ring]

theorem IsCirc.refl {m : ℝ → ℝ} {B : ℝ} (hm : IsCirc m B) : IsCirc (fun θ => m (-θ)) B := by
  refine ⟨fun θ => ?_, ?_, ae_refl hm.bdd⟩
  · rw [show -(θ + 2 * Real.pi) = -θ - 2 * Real.pi by ring, hm.periodic.sub_eq]
  · exact hm.aesm.comp_measurePreserving (Measure.measurePreserving_neg volume)

theorem IsCirc.congr {m m' : ℝ → ℝ} {B : ℝ} (hm : IsCirc m B) (hp : Function.Periodic m' (2 * Real.pi))
    (h : ∀ᵐ θ : ℝ, m θ = m' θ) : IsCirc m' B :=
  ⟨hp, hm.aesm.congr h, by filter_upwards [hm.bdd, h] with θ h1 h2; rwa [← h2]⟩

theorem Upper.congr {R R' m m' : ℝ → ℝ} (h : Upper R m) (hR : ∀ᵐ θ : ℝ, R θ = R' θ)
    (hm : ∀ᵐ θ : ℝ, m θ = m' θ) : Upper R' m' := by
  constructor
  · filter_upwards [h.le, hR, hm] with θ h1 h2 h3
    rwa [← h2, ← h3]
  · filter_upwards [h.isMax, hR, hm] with θ h1 h2 h3 h4 φ
    rw [← cpot_congr_ae hm, ← cpot_congr_ae hm]
    exact h1 (by rwa [h2, h3]) φ

theorem Upper.refl_neg {R m : ℝ → ℝ} {B : ℝ} (hm : IsCirc m B) (h : Upper R m) :
    Upper (fun θ => R (-θ)) fun θ => m (-θ) := by
  constructor
  · exact ae_refl h.le
  · filter_upwards [ae_refl h.isMax] with θ h1 h2 φ
    rw [cpot_refl hm, cpot_refl hm]
    exact h1 h2 _

theorem cpot_affine {m : ℝ → ℝ} {B : ℝ} (hm : IsCirc m B) (a b φ : ℝ) :
    cpot 0 (fun θ => a * m θ + b) φ = a * cpot 0 m φ := by
  rw [cpot_add (hm.const_mul a) (IsCirc.const b), cpot_const_mul, cpot_const le_rfl]
  ring

theorem Upper.affine {R m : ℝ → ℝ} {B : ℝ} (hm : IsCirc m B) (h : Upper R m) {a : ℝ} (ha : 0 < a)
    (b : ℝ) : Upper (fun θ => a * R θ + b) fun θ => a * m θ + b := by
  constructor
  · filter_upwards [h.le] with θ h1
    gcongr
  · filter_upwards [h.isMax] with θ h1 h2 φ
    rw [cpot_affine hm, cpot_affine hm]
    exact mul_le_mul_of_nonneg_left (h1 (lt_of_mul_lt_mul_left (by linarith) ha.le) φ) ha.le

theorem osc_affine {m : ℝ → ℝ} {B : ℝ} (hm : IsCirc m B) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    osc (fun θ => a * m θ + b) = a * osc m := by
  have h1 : Set.range (cpot 0 fun θ => a * m θ + b) = (fun u => a * u) '' Set.range (cpot 0 m) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun φ => cpot_affine hm a b φ)
  have hmono : Monotone fun u : ℝ => a * u := fun x y h => mul_le_mul_of_nonneg_left h ha
  have h2 := (hmono.map_isGreatest (isGreatest_pmax hm)).csSup_eq
  have h3 := (hmono.map_isLeast (isLeast_pmin hm)).csInf_eq
  rw [osc, pmax, pmin, h1, h2, h3, osc]
  ring

theorem osc_congr {m m' : ℝ → ℝ} (h : ∀ᵐ θ : ℝ, m θ = m' θ) : osc m = osc m' := by
  have : cpot 0 m = cpot 0 m' := funext fun φ => cpot_congr_ae h 0 φ
  rw [osc, osc, pmax, pmax, pmin, pmin, this]

theorem abs_osc_sub_le {m m' : ℝ → ℝ} {B B' ε : ℝ} (hm : IsCirc m B) (hm' : IsCirc m' B')
    (h : ∀ φ, |cpot 0 m φ - cpot 0 m' φ| ≤ ε) : |osc m - osc m'| ≤ 2 * ε := by
  obtain ⟨⟨a, ha⟩, -⟩ := isGreatest_pmax hm
  obtain ⟨⟨a', ha'⟩, -⟩ := isGreatest_pmax hm'
  obtain ⟨⟨b, hb⟩, -⟩ := isLeast_pmin hm
  obtain ⟨⟨b', hb'⟩, -⟩ := isLeast_pmin hm'
  have h1 := cpot_le_pmax hm a'
  have h2 := cpot_le_pmax hm' a
  have h3 := pmin_le_cpot hm b'
  have h4 := pmin_le_cpot hm' b
  have e1 := abs_le.1 (h a)
  have e2 := abs_le.1 (h a')
  have e3 := abs_le.1 (h b)
  have e4 := abs_le.1 (h b')
  rw [osc, osc, abs_le]
  constructor <;> linarith

/-! ## The ratio on the circle -/

/-- The ratio `r` at `cos θ`. -/
def circRatio (r : ℝ → ℝ) (θ : ℝ) : ℝ := r (Real.cos θ)

theorem cos_mem_Icc (θ : ℝ) : Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩

theorem continuous_circRatio {r : ℝ → ℝ} (hr : ContinuousOn r (Set.Icc (-1) 1)) :
    Continuous (circRatio r) :=
  hr.comp_continuous Real.continuous_cos cos_mem_Icc

theorem circRatio_neg (r : ℝ → ℝ) (θ : ℝ) : circRatio r (-θ) = circRatio r θ := by
  rw [circRatio, Real.cos_neg, circRatio]

/-- Two continuous functions that satisfy `f ≤ g` almost everywhere satisfy it everywhere. -/
theorem le_of_ae_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ᵐ θ : ℝ, f θ ≤ g θ) (θ : ℝ) : f θ ≤ g θ := by
  have h1 : (fun θ => min (f θ) (g θ)) = f :=
    Continuous.ae_eq_iff_eq volume (hf.min hg) hf |>.1 (h.mono fun θ h => min_eq_left h)
  rw [← h1]
  exact min_le_right _ _

variable {r : ℝ → ℝ}

theorem IsDesign.isCirc (hr : IsDesign r) : IsCirc (circRatio r) (ratioMax r) :=
  ⟨fun θ => by rw [circRatio, circRatio, Real.cos_add_two_pi],
    (continuous_circRatio hr.continuousOn).aestronglyMeasurable,
    Eventually.of_forall fun θ => by
      rw [circRatio, abs_of_nonneg (hr.nonneg (cos_mem_Icc θ))]
      exact hr.le_ratioMax (cos_mem_Icc θ)⟩

theorem IsDesign.cavg_circRatio (hr : IsDesign r) : cavg (circRatio r) = 1 := by
  rw [← hr.mass, integral_eq_cavg]
  exact cavg_congr_ae ((ang_rho r).mono fun θ h => h.symm)

theorem IsDesign.ratioMax_le_iff (hr : IsDesign r) {c : ℝ} :
    ratioMax r ≤ c ↔ ∀ᵐ θ : ℝ, circRatio r θ ≤ c := by
  constructor
  · exact fun h => Eventually.of_forall fun θ => (hr.le_ratioMax (cos_mem_Icc θ)).trans h
  · intro h
    obtain ⟨⟨x, hx, h1⟩, -⟩ := hr.isGreatest
    have := le_of_ae_le (continuous_circRatio hr.continuousOn) continuous_const h (Real.arccos x)
    rwa [circRatio, Real.cos_arccos hx.1 hx.2, h1] at this

theorem IsDesign.le_ratioMin_iff (hr : IsDesign r) {c : ℝ} :
    c ≤ ratioMin r ↔ ∀ᵐ θ : ℝ, c ≤ circRatio r θ := by
  constructor
  · exact fun h => Eventually.of_forall fun θ => h.trans (hr.ratioMin_le (cos_mem_Icc θ))
  · intro h
    obtain ⟨⟨x, hx, h1⟩, -⟩ := hr.isLeast
    have := le_of_ae_le continuous_const (continuous_circRatio hr.continuousOn) h (Real.arccos x)
    rwa [circRatio, Real.cos_arccos hx.1 hx.2, h1] at this

/-! ## Extremal densities on the circle -/

theorem IsExtremal.isCirc {γ : ℝ} {h : ℝ → ℝ} (H : IsExtremal r γ h) : ∃ C, IsCirc (ang h) C :=
  H.bounded.imp fun _ hC => isCirc_ang H.integrable hC

theorem IsExtremal.cavg {γ : ℝ} {h : ℝ → ℝ} (H : IsExtremal r γ h) : cavg (ang h) = γ := by
  rw [← integral_eq_cavg, H.mass]

/-- The conditions for `γ ≥ 1`. For `γ = 1` the second one is empty. -/
theorem IsExtremal.upper {γ : ℝ} {h : ℝ → ℝ} (H : IsExtremal r γ h) (hγ : 1 ≤ γ) :
    Upper (circRatio r) (ang h) := by
  obtain ⟨C, hC⟩ := H.isCirc
  rcases hγ.eq_or_lt with h1 | h1
  · have h2 := ae_ang_eq.1 (H.at_one h1.symm)
    constructor
    · filter_upwards [h2, ang_rho r] with θ a b
      rw [a, b, circRatio]
    · filter_upwards [h2, ang_rho r] with θ a b c
      rw [a, b, circRatio] at c
      exact absurd c (lt_irrefl _)
  · obtain ⟨h2, h3⟩ := H.above h1
    constructor
    · filter_upwards [ae_ang_le.1 h2, ang_rho r] with θ a b
      rwa [b] at a
    · filter_upwards [ae_cos_iff.1 h3, ang_rho r, ae_sin_ne_zero] with θ a b c d
      rw [circRatio, ← b, ang_lt_iff c] at d
      exact (isMax_potential_iff hC θ).1 (a d)

/-- The conditions for `γ ≤ 1`. -/
theorem IsExtremal.lower {γ : ℝ} {h : ℝ → ℝ} (H : IsExtremal r γ h) (hγ : γ ≤ 1) :
    Upper (fun θ => -circRatio r θ) fun θ => -ang h θ := by
  obtain ⟨C, hC⟩ := H.isCirc
  rcases hγ.eq_or_lt with h1 | h1
  · have h2 := ae_ang_eq.1 (H.at_one h1)
    constructor
    · filter_upwards [h2, ang_rho r] with θ a b
      rw [a, b, circRatio]
    · filter_upwards [h2, ang_rho r] with θ a b c
      rw [a, b, circRatio] at c
      exact absurd c (lt_irrefl _)
  · obtain ⟨h2, h3⟩ := H.below h1
    constructor
    · filter_upwards [ae_ang_le.1 (h2.mono fun x hx => hx.2), ang_rho r] with θ a b
      rw [b] at a
      exact neg_le_neg a
    · filter_upwards [ae_cos_iff.1 h3, ang_rho r, ae_sin_ne_zero] with θ a b c d φ
      rw [neg_lt_neg_iff, circRatio, ← b, ang_lt_iff c] at d
      rw [cpot_neg, cpot_neg]
      exact neg_le_neg ((isMin_potential_iff hC θ).1 (a d) φ)

theorem isExtremal_of_upper {γ : ℝ} (hγ : 1 < γ) {h : ℝ → ℝ} {C : ℝ}
    (hi : IntervalIntegrable h volume (-1) 1)
    (hb : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), |h x| ≤ C * arcsine x)
    (hav : ExponentialWindow.cavg (ang h) = γ) (H : Upper (circRatio r) (ang h)) : IsExtremal r γ h := by
  have hC := isCirc_ang hi hb
  refine ⟨hi, ⟨C, hb⟩, by rw [integral_eq_cavg, hav], fun _ => ⟨?_, ?_⟩,
    fun h1 => absurd h1 hγ.not_gt, fun h1 => absurd h1 hγ.ne'⟩
  · refine ae_ang_le.2 ?_
    filter_upwards [H.le, ang_rho r] with θ a b
    rwa [b]
  · refine ae_cos_iff.2 ?_
    filter_upwards [H.isMax, ang_rho r, ae_sin_ne_zero] with θ a b c d
    rw [← ang_lt_iff c, b] at d
    exact (isMax_potential_iff hC θ).2 (a d)

theorem isExtremal_of_lower (hr : IsDesign r) {γ : ℝ} (h0 : 0 < γ) (hγ : γ < 1) {h : ℝ → ℝ} {C : ℝ}
    (hi : IntervalIntegrable h volume (-1) 1)
    (hb : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), |h x| ≤ C * arcsine x)
    (hav : ExponentialWindow.cavg (ang h) = γ)
    (H : Upper (fun θ => -circRatio r θ) fun θ => -ang h θ) : IsExtremal r γ h := by
  have hC := isCirc_ang hi hb
  refine ⟨hi, ⟨C, hb⟩, by rw [integral_eq_cavg, hav], fun h1 => absurd h1 hγ.not_gt,
    fun _ => ⟨?_, ?_⟩, fun h1 => absurd h1 hγ.ne⟩
  · have h1 : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), 0 ≤ h x := by
      have h2 := ae_ang_le (h := fun _ => 0) (h' := h)
      refine h2.2 ?_
      filter_upwards [H.le_max hC.neg] with θ a
      rw [cavg_neg_fun, hav] at a
      have h3 : 0 ≤ circRatio r θ := hr.nonneg (cos_mem_Icc θ)
      have h4 : max (-circRatio r θ) (-γ) ≤ 0 := max_le (by linarith) (by linarith)
      simp only [ang, mul_zero] at a ⊢
      linarith
    have h2 : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), h x ≤ rho r x := by
      refine ae_ang_le.2 ?_
      filter_upwards [H.le, ang_rho r] with θ a b
      rw [b]
      exact neg_le_neg_iff.1 a
    filter_upwards [h1, h2] with x a b using ⟨a, b⟩
  · refine ae_cos_iff.2 ?_
    filter_upwards [H.isMax, ang_rho r, ae_sin_ne_zero] with θ a b c d
    rw [← ang_lt_iff c, b] at d
    refine (isMin_potential_iff hC θ).2 fun φ => ?_
    have := a (neg_lt_neg d) φ
    rwa [cpot_neg, cpot_neg, neg_le_neg_iff] at this

theorem isExtremal_one (hr : IsDesign r) : IsExtremal r 1 (rho r) := by
  refine ⟨hr.intervalIntegrable_rho, ⟨ratioMax r, ?_⟩, hr.mass, fun h => absurd h (lt_irrefl _),
    fun h => absurd h (lt_irrefl _), fun _ => Eventually.of_forall fun _ => rfl⟩
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun x hx => ?_
  rw [abs_of_pos (hr.rho_pos hx), rho]
  exact mul_le_mul_of_nonneg_right (hr.le_ratioMax (Set.Ioo_subset_Icc_self hx)) (arcsine_pos hx).le

/-- **Existence.** -/
theorem exists_isExtremal (hr : IsDesign r) {γ : ℝ} (hγ : 0 < γ) : ∃ h, IsExtremal r γ h := by
  rcases lt_trichotomy γ 1 with h1 | rfl | h1
  · obtain ⟨m, hm, hu, hav⟩ := exists_upper hr.isCirc.neg (γ := -γ) (by
      rw [cavg_neg_fun, hr.cavg_circRatio]; linarith)
    have he : ∀ᵐ θ : ℝ, m (-θ) = m θ := by
      refine Upper.unique hr.isCirc.neg hm.refl hm ?_ hu (cavg_neg hm.periodic)
      exact (hu.refl_neg hm).congr (Eventually.of_forall fun θ => by rw [circRatio_neg])
        (Eventually.of_forall fun _ => rfl)
    obtain ⟨h, hi, hb, hh⟩ := exists_ang hm.neg (he.mono fun θ h => by rw [h])
    have hh' : ∀ᵐ θ : ℝ, m θ = -ang h θ := hh.mono fun θ h => by rw [h, neg_neg]
    refine ⟨h, isExtremal_of_lower hr hγ h1 hi hb ?_ (hu.congr (Eventually.of_forall fun _ => rfl) hh')⟩
    rw [cavg_congr_ae hh, cavg_neg_fun, hav, neg_neg]
  · exact ⟨_, isExtremal_one hr⟩
  · obtain ⟨m, hm, hu, hav⟩ := exists_upper hr.isCirc (γ := γ) (by rw [hr.cavg_circRatio]; linarith)
    have he : ∀ᵐ θ : ℝ, m (-θ) = m θ := by
      refine Upper.unique hr.isCirc hm.refl hm ?_ hu (cavg_neg hm.periodic)
      exact (hu.refl_neg hm).congr (Eventually.of_forall fun θ => circRatio_neg r θ)
        (Eventually.of_forall fun _ => rfl)
    obtain ⟨h, hi, hb, hh⟩ := exists_ang hm he
    exact ⟨h, isExtremal_of_upper h1 hi hb (by rw [cavg_congr_ae hh, hav])
      (hu.congr (Eventually.of_forall fun _ => rfl) (hh.mono fun θ h => h.symm))⟩

theorem density_isExtremal (hr : IsDesign r) {γ : ℝ} (hγ : 0 < γ) : IsExtremal r γ (density r γ) :=
  Classical.epsilon_spec (exists_isExtremal hr hγ)

/-- The extremal density `h_γ` on the circle. -/
def dens (r : ℝ → ℝ) (γ : ℝ) : ℝ → ℝ := ang (density r γ)

theorem dens_upper (hr : IsDesign r) {γ : ℝ} (hγ : 1 ≤ γ) : Upper (circRatio r) (dens r γ) :=
  (density_isExtremal hr (by linarith)).upper hγ

theorem dens_lower (hr : IsDesign r) {γ : ℝ} (h0 : 0 < γ) (hγ : γ ≤ 1) :
    Upper (fun θ => -circRatio r θ) fun θ => -dens r γ θ :=
  (density_isExtremal hr h0).lower hγ

theorem cavg_dens (hr : IsDesign r) {γ : ℝ} (hγ : 0 < γ) : cavg (dens r γ) = γ :=
  (density_isExtremal hr hγ).cavg

/-- Lemma 1(c) of the written proof, for `γ ≥ 1`. -/
theorem dens_bounds_of_one_le (hr : IsDesign r) {γ : ℝ} (hγ : 1 ≤ γ) :
    ∀ᵐ θ : ℝ, circRatio r θ ≤ dens r γ θ ∧ dens r γ θ ≤ max (circRatio r θ) γ := by
  have H := density_isExtremal hr (show 0 < γ by linarith)
  obtain ⟨C, hC⟩ := H.isCirc
  filter_upwards [(H.upper hγ).le, (H.upper hγ).le_max hC] with θ a b
  rw [H.cavg] at b
  exact ⟨a, b⟩

/-- Lemma 1(c) of the written proof, for `γ ≤ 1`. -/
theorem dens_bounds_of_le_one (hr : IsDesign r) {γ : ℝ} (h0 : 0 < γ) (hγ : γ ≤ 1) :
    ∀ᵐ θ : ℝ, min (circRatio r θ) γ ≤ dens r γ θ ∧ dens r γ θ ≤ circRatio r θ := by
  have H := density_isExtremal hr h0
  obtain ⟨C, hC⟩ := H.isCirc
  filter_upwards [(H.lower hγ).le, (H.lower hγ).le_max hC.neg] with θ a b
  rw [cavg_neg_fun, H.cavg, max_neg_neg] at b
  exact ⟨neg_le_neg_iff.1 b, neg_le_neg_iff.1 a⟩

theorem dens_nonneg_le (hr : IsDesign r) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᵐ θ : ℝ, 0 ≤ dens r γ θ ∧ dens r γ θ ≤ max (circRatio r θ) γ := by
  rcases le_total γ 1 with h | h
  · filter_upwards [dens_bounds_of_le_one hr hγ h] with θ a
    exact ⟨(le_min (hr.nonneg (cos_mem_Icc θ)) hγ.le).trans a.1, a.2.trans (le_max_left _ _)⟩
  · filter_upwards [dens_bounds_of_one_le hr h] with θ a
    exact ⟨(hr.nonneg (cos_mem_Icc θ)).trans a.1, a.2⟩

theorem isCirc_dens (hr : IsDesign r) {γ : ℝ} (hγ : 0 < γ) :
    IsCirc (dens r γ) (max (ratioMax r) γ) := by
  obtain ⟨C, hC⟩ := (density_isExtremal hr hγ).isCirc
  refine ⟨hC.periodic, hC.aesm, ?_⟩
  filter_upwards [dens_nonneg_le hr hγ] with θ a
  rw [abs_of_nonneg a.1]
  exact a.2.trans (max_le_max_right _ (hr.le_ratioMax (cos_mem_Icc θ)))

/-- **Uniqueness.** -/
theorem IsExtremal.ae_eq (hr : IsDesign r) {γ : ℝ} {h h' : ℝ → ℝ} (H : IsExtremal r γ h)
    (H' : IsExtremal r γ h') : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), h x = h' x := by
  obtain ⟨C, hC⟩ := H.isCirc
  obtain ⟨C', hC'⟩ := H'.isCirc
  refine ae_ang_eq.2 ?_
  rcases le_total γ 1 with h1 | h1
  · have := Upper.unique hr.isCirc.neg hC.neg hC'.neg (H.lower h1) (H'.lower h1)
      (by rw [cavg_neg_fun, cavg_neg_fun, H.cavg, H'.cavg])
    exact this.mono fun θ h => neg_injective h
  · exact Upper.unique hr.isCirc hC hC' (H.upper h1) (H'.upper h1) (by rw [H.cavg, H'.cavg])

theorem dens_one (hr : IsDesign r) : ∀ᵐ θ : ℝ, dens r 1 θ = circRatio r θ := by
  filter_upwards [ae_ang_eq.1 ((density_isExtremal hr one_pos).at_one rfl), ang_rho r] with θ a b
  rw [dens, a, b, circRatio]

theorem dens_eq_of_ratioMax_le (hr : IsDesign r) {γ : ℝ} (hγ : ratioMax r ≤ γ) :
    ∀ᵐ θ : ℝ, dens r γ θ = γ := by
  have h1 : 1 ≤ γ := (ratio_bounds r hr).2.2.2.2.1.trans hγ
  exact Upper.unique hr.isCirc (isCirc_dens hr (by linarith)) (IsCirc.const γ) (dens_upper hr h1)
    (Upper.of_const (hr.ratioMax_le_iff.1 hγ)) (by rw [cavg_dens hr (by linarith), cavg_const])

theorem dens_eq_of_le_ratioMin (hr : IsDesign r) {γ : ℝ} (h0 : 0 < γ) (hγ : γ ≤ ratioMin r) :
    ∀ᵐ θ : ℝ, dens r γ θ = γ := by
  have h1 : γ ≤ 1 := hγ.trans (ratio_bounds r hr).2.2.2.1
  have := Upper.unique hr.isCirc.neg (isCirc_dens hr h0).neg (IsCirc.const (-γ))
    (dens_lower hr h0 h1)
    (Upper.of_const ((hr.le_ratioMin_iff.1 hγ).mono fun θ h => neg_le_neg h))
    (by rw [cavg_neg_fun, cavg_dens hr h0, cavg_const])
  exact this.mono fun θ h => neg_injective h

/-- **Monotonicity in `γ`.** -/
theorem dens_mono (hr : IsDesign r) {γ γ' : ℝ} (h0 : 0 < γ) (h : γ ≤ γ') :
    ∀ᵐ θ : ℝ, dens r γ θ ≤ dens r γ' θ := by
  rcases h.eq_or_lt with rfl | h
  · exact Eventually.of_forall fun _ => le_rfl
  have h0' : 0 < γ' := h0.trans h
  have key1 : ∀ {a b : ℝ}, 1 ≤ a → a < b → ∀ᵐ θ : ℝ, dens r a θ ≤ dens r b θ := fun {a b} ha hab =>
    Upper.mono (isCirc_dens hr (by linarith)) (isCirc_dens hr (by linarith)) (dens_upper hr ha)
      (dens_upper hr (by linarith)) (by rwa [cavg_dens hr (by linarith), cavg_dens hr (by linarith)])
  have key2 : ∀ {a b : ℝ}, 0 < a → a < b → b ≤ 1 → ∀ᵐ θ : ℝ, dens r a θ ≤ dens r b θ :=
    fun {a b} ha hab hb =>
    (Upper.mono (isCirc_dens hr (by linarith)).neg (isCirc_dens hr ha).neg
      (dens_lower hr (by linarith) hb) (dens_lower hr ha (by linarith))
      (by rw [cavg_neg_fun, cavg_neg_fun, cavg_dens hr (by linarith), cavg_dens hr ha]
          linarith)).mono fun θ h => neg_le_neg_iff.1 h
  rcases le_or_gt 1 γ with h1 | h1
  · exact key1 h1 h
  rcases le_or_gt γ' 1 with h2 | h2
  · exact key2 h0 h h2
  · filter_upwards [key2 h0 h1 le_rfl, key1 le_rfl h2] with θ a b using a.trans b

/-- **Part (0), the extremal densities.** Let `ρ = r η` be a design density. For every `γ > 0` there
is an extremal density, any two agree almost everywhere on `(-1, 1)`, and `h_γ = density r γ` is
one. If `0 < γ < γ'`, then `h_γ ≤ h_{γ'}` almost everywhere. If `0 < γ ≤ γ₋` or `γ ≥ γ₊`, then
`h_γ = γ η` almost everywhere. -/
theorem extremal_densities (r : ℝ → ℝ) (hr : IsDesign r) :
    (∀ γ : ℝ, 0 < γ → IsExtremal r γ (density r γ) ∧
      ∀ h h' : ℝ → ℝ, IsExtremal r γ h → IsExtremal r γ h' →
        ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), h x = h' x) ∧
      (∀ γ γ' : ℝ, 0 < γ → γ < γ' →
        ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), density r γ x ≤ density r γ' x) ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ ratioMin r ∨ ratioMax r ≤ γ →
        ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), density r γ x = γ * arcsine x := by
  refine ⟨fun γ hγ => ⟨density_isExtremal hr hγ, fun h h' H H' => H.ae_eq hr H'⟩,
    fun γ γ' h0 h => ae_ang_le.2 (dens_mono hr h0 h.le), fun γ h0 h => ?_⟩
  refine ae_ang_eq.2 ?_
  have h1 : ∀ᵐ θ : ℝ, dens r γ θ = γ :=
    h.elim (dens_eq_of_le_ratioMin hr h0) (dens_eq_of_ratioMax_le hr)
  filter_upwards [h1, ae_sin_ne_zero] with θ a b
  rw [ang_mul_arcsine (fun _ => γ) b]
  exact a

/-! ## The rate -/

theorem rate_eq (hr : IsDesign r) {γ : ℝ} (hγ : 0 < γ) : rate r γ = 4 * osc (dens r γ) := by
  rw [rate, osc_potential (isCirc_dens hr hγ), dens]
  ring

theorem cavg_abs_dens_sub (hr : IsDesign r) {γ γ' : ℝ} (h0 : 0 < γ) (h : γ ≤ γ') :
    cavg (fun θ => |dens r γ θ - dens r γ' θ|) = γ' - γ := by
  have h0' : 0 < γ' := h0.trans_le h
  rw [cavg_congr_ae (g := fun θ => dens r γ' θ - dens r γ θ) ((dens_mono hr h0 h).mono fun θ h => by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]),
    cavg_sub ((isCirc_dens hr h0').intervalIntegrable _ _)
      ((isCirc_dens hr h0).intervalIntegrable _ _), cavg_dens hr h0', cavg_dens hr h0]

/-- The potentials of the extremal densities depend continuously on `γ`, uniformly on the circle. -/
theorem exists_cpot_dens_bound (hr : IsDesign r) (G : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ γ γ' : ℝ, 0 < γ → 0 < γ' → γ ≤ G → γ' ≤ G → |γ - γ'| < δ →
      ∀ φ, |cpot 0 (dens r γ) φ - cpot 0 (dens r γ') φ| ≤ ε := by
  set B := max (ratioMax r) G + max (ratioMax r) G with hB
  obtain ⟨C, hC0, hC⟩ := exists_cpot_bound B (half_pos hε)
  refine ⟨ε / 2 / (C + 1), by positivity, fun γ γ' h0 h0' hG hG' hd φ => ?_⟩
  have h1 := (isCirc_dens hr h0).mono (max_le_max_left (ratioMax r) hG)
  have h2 := (isCirc_dens hr h0').mono (max_le_max_left (ratioMax r) hG')
  rw [← cpot_sub h1 h2]
  refine (hC _ (h1.sub h2) φ).trans ?_
  have h3 : cavg (fun θ => |dens r γ θ - dens r γ' θ|) = |γ - γ'| := by
    rcases le_total γ γ' with h | h
    · rw [cavg_abs_dens_sub hr h0 h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    · rw [abs_of_nonneg (sub_nonneg.2 h), ← cavg_abs_dens_sub hr h0' h]
      congr 1
      ext θ
      exact abs_sub_comm _ _
  rw [h3]
  have h4 : C * |γ - γ'| ≤ (C + 1) * (ε / 2 / (C + 1)) :=
    mul_le_mul (by linarith) hd.le (abs_nonneg _) (by linarith)
  rw [mul_div_cancel₀ _ (by linarith)] at h4
  linarith

theorem continuousOn_osc_dens (hr : IsDesign r) : ContinuousOn (fun γ => osc (dens r γ)) (Set.Ioi 0) := by
  intro γ hγ
  have hγ : 0 < γ := hγ
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := exists_cpot_dens_bound hr (γ + 1) (show 0 < ε / 4 by positivity)
  refine ⟨min δ 1, by positivity, fun γ' hγ' hd => ?_⟩
  rw [Real.dist_eq] at hd ⊢
  have h1 : γ' ≤ γ + 1 := by linarith [(abs_lt.1 (hd.trans_le (min_le_right _ _))).2]
  have := abs_osc_sub_le (isCirc_dens hr hγ') (isCirc_dens hr hγ)
    (h γ' γ hγ' hγ h1 (by linarith) (hd.trans_le (min_le_left _ _)))
  linarith

theorem osc_dens_nonneg (hr : IsDesign r) {γ : ℝ} (hγ : 0 < γ) : 0 ≤ osc (dens r γ) :=
  osc_nonneg (isCirc_dens hr hγ)

theorem osc_dens_pos_iff (hr : IsDesign r) {γ : ℝ} (hγ : 0 < γ) :
    0 < osc (dens r γ) ↔ ratioMin r < γ ∧ γ < ratioMax r := by
  have hconst : ∀ c : ℝ, osc (fun _ : ℝ => c) = 0 := fun c => by
    have := osc_affine (IsCirc.const (0 : ℝ)) le_rfl c
    simpa only [zero_mul, zero_add] using this
  constructor
  · intro h
    constructor <;> by_contra h1
    · rw [osc_congr (dens_eq_of_le_ratioMin hr hγ (not_lt.1 h1)), hconst] at h
      exact lt_irrefl _ h
    · rw [osc_congr (dens_eq_of_ratioMax_le hr (not_lt.1 h1)), hconst] at h
      exact lt_irrefl _ h
  · rintro ⟨h1, h2⟩
    refine lt_of_le_of_ne (osc_dens_nonneg hr hγ) fun h => ?_
    have h3 := eq_cavg_of_osc (isCirc_dens hr hγ) h.symm
    rw [cavg_dens hr hγ] at h3
    rcases le_total γ 1 with h4 | h4
    · refine h1.not_ge (hr.le_ratioMin_iff.2 ?_)
      filter_upwards [h3, dens_bounds_of_le_one hr hγ h4] with θ a b
      rw [a] at b
      exact b.2
    · refine h2.not_ge (hr.ratioMax_le_iff.2 ?_)
      filter_upwards [h3, dens_bounds_of_one_le hr h4] with θ a b
      rw [a] at b
      exact b.1

theorem IsDesign.eq_one_or (hr : IsDesign r) :
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, r x = 1) ∨ ratioMin r < 1 ∧ 1 < ratioMax r := by
  by_cases h : ∃ x ∈ Set.Icc (-1 : ℝ) 1, r x ≠ 1
  · exact Or.inr ((ratio_bounds r hr).2.2.2.2.2 h)
  · push Not at h
    exact Or.inl h

theorem osc_dens_strictAntiOn (hr : IsDesign r) :
    StrictAntiOn (fun γ => osc (dens r γ)) (Set.Icc 1 (ratioMax r)) := by
  intro γ₁ h1 γ₂ h2 h
  have p1 : 0 < γ₁ := by linarith [h1.1]
  have p2 : 0 < γ₂ := by linarith [h2.1]
  rcases (osc_dens_nonneg hr p2).eq_or_lt with h0 | h0
  · change osc (dens r γ₂) < osc (dens r γ₁)
    rw [← h0, osc_dens_pos_iff hr p1]
    refine ⟨?_, h.trans_le h2.2⟩
    rcases hr.eq_one_or with h3 | h3
    · obtain ⟨⟨x, hx, h4⟩, -⟩ := hr.isGreatest
      rw [h3 x hx] at h4
      linarith [h1.1, h2.2]
    · exact h3.1.trans_le h1.1
  · exact Upper.osc_lt (isCirc_dens hr p1) (isCirc_dens hr p2) (dens_upper hr h1.1)
      (dens_upper hr h2.1) (by rwa [cavg_dens hr p1, cavg_dens hr p2]) h0

theorem osc_dens_strictMonoOn (hr : IsDesign r) :
    StrictMonoOn (fun γ => osc (dens r γ)) (Set.Icc (ratioMin r) 1 ∩ Set.Ioc 0 1) := by
  intro γ₁ h1 γ₂ h2 h
  have p1 : 0 < γ₁ := h1.2.1
  have p2 : 0 < γ₂ := h2.2.1
  rcases (osc_dens_nonneg hr p1).eq_or_lt with h0 | h0
  · change osc (dens r γ₁) < osc (dens r γ₂)
    rw [← h0, osc_dens_pos_iff hr p2]
    refine ⟨h1.1.1.trans_lt h, ?_⟩
    rcases hr.eq_one_or with h3 | h3
    · obtain ⟨⟨x, hx, h4⟩, -⟩ := hr.isLeast
      rw [h3 x hx] at h4
      linarith [h1.1.1, h2.1.2]
    · exact h2.1.2.trans_lt h3.2
  · have := Upper.osc_lt (isCirc_dens hr p2).neg (isCirc_dens hr p1).neg (dens_lower hr p2 h2.1.2)
      (dens_lower hr p1 h1.1.2) (by
        rw [cavg_neg_fun, cavg_neg_fun, cavg_dens hr p1, cavg_dens hr p2]; linarith)
      (by rwa [osc_neg])
    rwa [osc_neg, osc_neg] at this

theorem osc_dens_le_one (hr : IsDesign r) {γ : ℝ} (hγ : 0 < γ) :
    osc (dens r γ) ≤ osc (dens r 1) := by
  rcases (osc_dens_nonneg hr hγ).eq_or_lt with h0 | h0
  · rw [← h0]
    exact osc_dens_nonneg hr one_pos
  · obtain ⟨h1, h2⟩ := (osc_dens_pos_iff hr hγ).1 h0
    have hb := ratio_bounds r hr
    rcases le_total γ 1 with h | h
    · exact (osc_dens_strictMonoOn hr).monotoneOn ⟨⟨h1.le, h⟩, hγ, h⟩
        ⟨⟨hb.2.2.2.1, le_rfl⟩, one_pos, le_rfl⟩ h
    · exact (osc_dens_strictAntiOn hr).antitoneOn ⟨le_rfl, hb.2.2.2.2.1⟩ ⟨h, h2.le⟩ h

/-- **Part (1), the window and the shape of the peak.** Let `ρ = r η` be a design density. The rate
`Λ` is continuous on `(0, ∞)`. For `γ > 0` it is nonnegative, and it is positive exactly if
`γ₋ < γ < γ₊`. It is strictly increasing on `[γ₋, 1] ∩ (0, 1]` and strictly decreasing on
`[1, γ₊]`. Its maximum over `(0, ∞)` is `Λ(1) = 2 (max U^ρ - min U^ρ)`, with the maximum and the
minimum over `[-1, 1]`. It is `0` for every `γ > 0` if and only if `r = 1` on `[-1, 1]`, that is
`ρ = η`. -/
theorem rate_shape (r : ℝ → ℝ) (hr : IsDesign r) :
    ContinuousOn (rate r) (Set.Ioi 0) ∧
      (∀ γ : ℝ, 0 < γ → 0 ≤ rate r γ ∧ (0 < rate r γ ↔ ratioMin r < γ ∧ γ < ratioMax r)) ∧
      StrictMonoOn (rate r) (Set.Icc (ratioMin r) 1 ∩ Set.Ioc 0 1) ∧
      StrictAntiOn (rate r) (Set.Icc 1 (ratioMax r)) ∧
      (∀ γ : ℝ, 0 < γ → rate r γ ≤ rate r 1) ∧
      rate r 1 = 2 * (sSup (potential (rho r) '' Set.Icc (-1) 1) -
        sInf (potential (rho r) '' Set.Icc (-1) 1)) ∧
      ((∀ γ : ℝ, 0 < γ → rate r γ = 0) ↔ ∀ x ∈ Set.Icc (-1 : ℝ) 1, r x = 1) := by
  have e := fun {γ : ℝ} (hγ : 0 < γ) => rate_eq hr hγ
  refine ⟨?_, fun γ hγ => ?_, ?_, ?_, fun γ hγ => ?_, ?_, ?_, ?_⟩
  · exact ((continuousOn_osc_dens hr).const_mul 4).congr fun γ hγ => e hγ
  · rw [e hγ, ← osc_dens_pos_iff hr hγ]
    exact ⟨by linarith [osc_dens_nonneg hr hγ], by constructor <;> intro h <;> linarith⟩
  · intro a ha b hb h
    rw [e ha.2.1, e hb.2.1]
    linarith [osc_dens_strictMonoOn hr ha hb h]
  · intro a ha b hb h
    rw [e (one_pos.trans_le ha.1), e (one_pos.trans_le hb.1)]
    linarith [osc_dens_strictAntiOn hr ha hb h]
  · rw [e hγ, e one_pos]
    linarith [osc_dens_le_one hr hγ]
  · rw [rate, potential_congr_ae ((density_isExtremal hr one_pos).at_one rfl)]
  · intro h
    rcases hr.eq_one_or with h1 | h1
    · exact h1
    · have h2 := h 1 one_pos
      rw [e one_pos] at h2
      linarith [(osc_dens_pos_iff hr one_pos).2 h1]
  · intro h γ hγ
    by_contra h1
    have h2 : 0 < osc (dens r γ) := lt_of_le_of_ne (osc_dens_nonneg hr hγ) fun h3 =>
      h1 (by rw [e hγ, ← h3, mul_zero])
    obtain ⟨h3, h4⟩ := (osc_dens_pos_iff hr hγ).1 h2
    obtain ⟨⟨x, hx, h5⟩, -⟩ := hr.isGreatest
    obtain ⟨⟨y, hy, h6⟩, -⟩ := hr.isLeast
    rw [h x hx] at h5
    rw [h y hy] at h6
    linarith

/-! ## Duality -/

theorem isDesign_dualRatio (hr : IsDesign r) {c₀ : ℝ} (hc : ratioMax r < c₀) :
    IsDesign (dualRatio c₀ r) := by
  have h1 : 1 < c₀ := (ratio_bounds r hr).2.2.2.2.1.trans_lt hc
  have h2 : 0 < c₀ - 1 := by linarith
  refine ⟨(continuousOn_const.sub hr.continuousOn).div_const _, fun x hx => ?_, ?_⟩
  · exact div_pos (by linarith [hr.le_ratioMax (Set.Ioo_subset_Icc_self hx)]) h2
  · have h3 : ∀ x, rho (dualRatio c₀ r) x = (c₀ - 1)⁻¹ * (c₀ * arcsine x - rho r x) := fun x => by
      rw [rho, dualRatio, rho]
      field_simp
    simp only [h3]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (intervalIntegrable_arcsine.const_mul _) hr.intervalIntegrable_rho,
      intervalIntegral.integral_const_mul, integral_arcsine, hr.mass, mul_one]
    exact inv_mul_cancel₀ h2.ne'

/-- The extremal densities of the two problems: `(c₀ - 1) h*_{γ*} = c₀ η - h_γ`. -/
theorem dens_dual (hr : IsDesign r) {c₀ : ℝ} (hc : ratioMax r < c₀) {γ : ℝ} (h0 : 0 < γ)
    (hγ : γ < c₀) : ∀ᵐ θ : ℝ, dens (dualRatio c₀ r) ((c₀ - γ) / (c₀ - 1)) θ =
      (c₀ - dens r γ θ) / (c₀ - 1) := by
  have h1 : 1 < c₀ := (ratio_bounds r hr).2.2.2.2.1.trans_lt hc
  have h2 : 0 < c₀ - 1 := by linarith
  have h2' : 0 < (c₀ - 1)⁻¹ := inv_pos.2 h2
  have hs := isDesign_dualRatio hr hc
  have hp : 0 < (c₀ - γ) / (c₀ - 1) := div_pos (by linarith) h2
  have hm := isCirc_dens hr h0
  rcases le_total γ 1 with h | h
  · have h3 : 1 ≤ (c₀ - γ) / (c₀ - 1) := (one_le_div h2).2 (by linarith)
    have H := (dens_lower hr h0 h).affine hm.neg h2' (c₀ / (c₀ - 1))
    have := Upper.unique hs.isCirc (isCirc_dens hs hp)
      ((hm.neg.const_mul (c₀ - 1)⁻¹).add (IsCirc.const (c₀ / (c₀ - 1)))) (dens_upper hs h3)
      (H.congr (Eventually.of_forall fun θ => by rw [circRatio, circRatio, dualRatio]; ring)
        (Eventually.of_forall fun _ => rfl)) (by
          rw [cavg_dens hs hp, cavg_add ((hm.neg.const_mul _).intervalIntegrable _ _)
            intervalIntegrable_const, cavg_const_mul, cavg_neg_fun, cavg_dens hr h0, cavg_const]
          ring)
    exact this.mono fun θ h => by rw [h]; ring
  · have h3 : (c₀ - γ) / (c₀ - 1) ≤ 1 := (div_le_one h2).2 (by linarith)
    have H := (dens_upper hr h).affine hm h2' (-(c₀ / (c₀ - 1)))
    have := Upper.unique hs.isCirc.neg (isCirc_dens hs hp).neg
      ((hm.const_mul (c₀ - 1)⁻¹).add (IsCirc.const (-(c₀ / (c₀ - 1))))) (dens_lower hs hp h3)
      (H.congr (Eventually.of_forall fun θ => by rw [circRatio, circRatio, dualRatio]; ring)
        (Eventually.of_forall fun _ => rfl)) (by
          rw [cavg_neg_fun, cavg_dens hs hp, cavg_add ((hm.const_mul _).intervalIntegrable _ _)
            intervalIntegrable_const, cavg_const_mul, cavg_dens hr h0, cavg_const]
          ring)
    exact this.mono fun θ h => by rw [← neg_neg (dens (dualRatio c₀ r) _ θ), h]; ring

/-- **Part (2), the duality of the two sides of the peak.** Let `ρ = r η` be a design density and
`c₀ > γ₊`. Then `ρ* = (c₀ η - ρ)/(c₀ - 1)` is a design density, with the ratio `dualRatio c₀ r`. For
`0 < γ < c₀` put `γ* = (c₀ - γ)/(c₀ - 1)`. Then `Λ_ρ(γ) = (c₀ - 1) Λ_{ρ*}(γ*)`, and `γ > 1`
exactly if `γ* < 1`. -/
theorem rate_duality (r : ℝ → ℝ) (hr : IsDesign r) (c₀ : ℝ) (hc : ratioMax r < c₀) :
    IsDesign (dualRatio c₀ r) ∧
      (∀ x : ℝ, rho (dualRatio c₀ r) x = (c₀ * arcsine x - rho r x) / (c₀ - 1)) ∧
      ∀ γ : ℝ, 0 < γ → γ < c₀ →
        rate r γ = (c₀ - 1) * rate (dualRatio c₀ r) ((c₀ - γ) / (c₀ - 1)) ∧
          (1 < γ ↔ (c₀ - γ) / (c₀ - 1) < 1) := by
  have h1 : 1 < c₀ := (ratio_bounds r hr).2.2.2.2.1.trans_lt hc
  have h2 : 0 < c₀ - 1 := by linarith
  refine ⟨isDesign_dualRatio hr hc, fun x => ?_, fun γ h0 hγ => ⟨?_, ?_⟩⟩
  · rw [rho, dualRatio, rho]
    ring
  · have hm := isCirc_dens hr h0
    rw [rate_eq hr h0, rate_eq (isDesign_dualRatio hr hc) (div_pos (by linarith) h2),
      osc_congr (dens_dual hr hc h0 hγ)]
    have h3 := osc_affine hm.neg (inv_pos.2 h2).le (c₀ / (c₀ - 1))
    rw [osc_neg] at h3
    have h4 : (fun θ => (c₀ - dens r γ θ) / (c₀ - 1)) =
        fun θ => (c₀ - 1)⁻¹ * -dens r γ θ + c₀ / (c₀ - 1) := by
      ext θ
      ring
    rw [h4, h3]
    field_simp
  · rw [div_lt_one h2]
    constructor <;> intro h <;> linarith

end ExponentialWindow
