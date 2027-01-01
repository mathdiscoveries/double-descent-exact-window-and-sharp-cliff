/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.CircleCompare
public import ExponentialWindowDoubleDescentPolynomialRegression.WeakLimit
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Extremal functions on the circle: existence

Let `R` be a bounded function on the circle. For every `γ` that is at least the average of `R` there is a function `m ≥ R` with
the average `γ` whose potential is maximal almost everywhere where `m > R`. It maximizes the energy among the functions between
`R` and a constant `C > γ`. The maximizer exists by weak compactness, and the maximum principle shows
that the upper bound `C` is not active.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-! ## Periodic extension -/

/-- The `2π`-periodic extension of the values on `[0, 2π)`. -/
def perExt (g : ℝ → ℝ) (θ : ℝ) : ℝ := g (2 * Real.pi * Int.fract (θ / (2 * Real.pi)))

theorem perExt_periodic (g : ℝ → ℝ) : Function.Periodic (perExt g) (2 * Real.pi) := fun θ => by
  have : (2 * Real.pi) ≠ 0 := by positivity
  rw [perExt, perExt, add_div, div_self this, Int.fract_add_one]

theorem perExt_eq (g : ℝ → ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) : perExt g θ = g θ := by
  have h : 0 < 2 * Real.pi := by positivity
  have : Int.fract (θ / (2 * Real.pi)) = θ / (2 * Real.pi) :=
    Int.fract_eq_self.2 ⟨div_nonneg hθ.1 h.le, (div_lt_one h).2 hθ.2⟩
  rw [perExt, this, mul_div_cancel₀ θ h.ne']

theorem measurable_perExt {g : ℝ → ℝ} (hg : Measurable g) : Measurable (perExt g) := by
  unfold perExt
  exact hg.comp ((measurable_id.div_const _).fract.const_mul _)

/-- A periodic property that holds almost everywhere in one period holds almost everywhere. -/
theorem ae_of_periodic {P : ℝ → Prop} (hP : ∀ θ, P (θ + 2 * Real.pi) ↔ P θ)
    (h : ∀ᵐ θ ∂volume.restrict (Set.Ioc 0 (2 * Real.pi)), P θ) : ∀ᵐ θ : ℝ, P θ := by
  have hpos : 0 < 2 * Real.pi := by positivity
  have hz : ∀ (k : ℤ) θ, P (θ + k * (2 * Real.pi)) ↔ P θ := fun k => by
    have hp : Function.Periodic P (2 * Real.pi) := fun θ => propext (hP θ)
    exact fun θ => iff_of_eq (hp.int_mul k θ)
  have h1 : ∀ᵐ θ : ℝ, ∀ k : ℤ, θ + k * (2 * Real.pi) ∈ Set.Ioc 0 (2 * Real.pi) →
      P (θ + k * (2 * Real.pi)) := by
    rw [ae_all_iff]
    intro k
    have := (ae_restrict_iff' measurableSet_Ioc).1 h
    exact (measurePreserving_add_right volume _).quasiMeasurePreserving.ae this
  filter_upwards [h1] with θ hθ
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc hpos θ 0
  rw [zero_add, zsmul_eq_mul] at hk
  exact (hz k θ).1 (hθ k hk)

/-! ## The energy -/

/-- The bilinear form `cavg (cpot 0 a * b)`. -/
def energy (a b : ℝ → ℝ) : ℝ := cavg fun φ => cpot 0 a φ * b φ

theorem intervalIntegrable_iff_Ioc {f : ℝ → ℝ} : IntervalIntegrable f volume 0 (2 * Real.pi) ↔
    Integrable f (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
  intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)

theorem cavg_eq_integral (f : ℝ → ℝ) :
    cavg f = (2 * Real.pi)⁻¹ * ∫ θ, f θ ∂volume.restrict (Set.Ioc 0 (2 * Real.pi)) := by
  rw [cavg, intervalIntegral.integral_of_le (by positivity)]

variable {a b c : ℝ → ℝ} {A B C : ℝ}

theorem energy_integrable (ha : IsCirc a A) (hb : IsCirc b B) :
    IntervalIntegrable (fun φ => cpot 0 a φ * b φ) volume 0 (2 * Real.pi) :=
  hb.mul_integrable ((continuous_cpot_zero ha).intervalIntegrable _ _)

theorem energy_comm (ha : IsCirc a A) (hb : IsCirc b B) : energy a b = energy b a := by
  set μ := volume.restrict (Set.Ioc 0 (2 * Real.pi)) with hμ
  have hlk : Integrable (lk 0) μ := intervalIntegrable_iff_Ioc.1 (intervalIntegrable_lk 0 _ _)
  -- the integrand on the square
  have hq : QuasiMeasurePreserving (fun p : ℝ × ℝ => p.1 + p.2) (μ.prod μ) volume := by
    have h1 : QuasiMeasurePreserving (fun p : ℝ × ℝ => p.1 + p.2)
        ((volume : Measure ℝ).prod volume) volume :=
      Measure.quasiMeasurePreserving_snd.comp (measurePreserving_prod_add volume volume).quasiMeasurePreserving
    exact h1.mono_left (Measure.AbsolutelyContinuous.prod Measure.restrict_le_self.absolutelyContinuous
      Measure.restrict_le_self.absolutelyContinuous)
  have hint : Integrable (fun p : ℝ × ℝ => lk 0 p.2 * a (p.1 + p.2) * b p.1) (μ.prod μ) := by
    have h1 : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * lk 0 p.2) (μ.prod μ) :=
      (integrable_const (1 : ℝ)).mul_prod hlk
    simp only [one_mul] at h1
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => a (p.1 + p.2)) (μ.prod μ) :=
      ha.aesm.comp_quasiMeasurePreserving hq
    have h3 : AEStronglyMeasurable (fun p : ℝ × ℝ => b p.1) (μ.prod μ) :=
      hb.aesm.restrict.comp_fst
    have h4 : ∀ᵐ p ∂μ.prod μ, ‖a (p.1 + p.2)‖ ≤ A := hq.ae ha.bdd
    have h5 : ∀ᵐ p ∂μ.prod μ, ‖b p.1‖ ≤ B :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae hb.bdd)
    exact (h1.mul_bdd (c := A) h2 h4).mul_bdd (c := B) h3 h5
  have e1 : energy a b = (2 * Real.pi)⁻¹ * ((2 * Real.pi)⁻¹ *
      ∫ φ, ∫ t, lk 0 t * a (φ + t) * b φ ∂μ ∂μ) := by
    rw [energy, cavg_eq_integral]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    simp only [cpot, cavg_eq_integral, integral_mul_const]
    ring
  have e2 : energy b a = (2 * Real.pi)⁻¹ * ((2 * Real.pi)⁻¹ *
      ∫ t, ∫ φ, lk 0 t * a (φ + t) * b φ ∂μ ∂μ) := by
    have h1 : energy b a = cavg fun t => lk 0 t * cavg fun φ => a (φ + t) * b φ := by
      have hint2 : Integrable (fun p : ℝ × ℝ => lk 0 p.2 * b (p.1 + p.2) * a p.1) (μ.prod μ) := by
        have h1 : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * lk 0 p.2) (μ.prod μ) :=
          (integrable_const (1 : ℝ)).mul_prod hlk
        simp only [one_mul] at h1
        exact (h1.mul_bdd (c := B) (hb.aesm.comp_quasiMeasurePreserving hq) (hq.ae hb.bdd)).mul_bdd
          (c := A) ha.aesm.restrict.comp_fst
          (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae ha.bdd))
      have h2 : energy b a = cavg fun t => cavg fun φ => lk 0 t * (b (φ + t) * a φ) := by
        rw [energy, cavg_eq_integral, cavg_eq_integral]
        congr 1
        simp only [cavg_eq_integral]
        rw [integral_const_mul]
        have h3 := integral_integral_swap (f := fun φ t => lk 0 t * b (φ + t) * a φ) hint2
        have h4 : ∫ φ, cpot 0 b φ * a φ ∂μ =
            (2 * Real.pi)⁻¹ * ∫ φ, ∫ t, lk 0 t * b (φ + t) * a φ ∂μ ∂μ := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
          simp only [cpot, cavg_eq_integral, integral_mul_const]
          ring
        rw [h4, h3]
        simp only [mul_assoc]
        rfl
      have hper : Function.Periodic (fun t => lk 0 t * cavg fun φ => b (φ + t) * a φ)
          (2 * Real.pi) := fun t => by
        simp only [lk_periodic 0 t, ← add_assoc, hb.periodic _]
      rw [h2]
      simp only [cavg_const_mul]
      rw [← cavg_neg hper]
      congr 1
      ext t
      rw [lk_neg]
      congr 1
      have h5 := cavg_shift (f := fun φ => b (φ + -t) * a φ) (fun φ => by
        simp only [ha.periodic φ]
        rw [add_right_comm, hb.periodic]) t
      rw [← h5]
      congr 1
      ext φ
      rw [mul_comm, show t + φ + -t = φ by ring, add_comm t φ]
    rw [h1, cavg_eq_integral]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [cavg_eq_integral, mul_assoc, integral_const_mul]
    ring
  rw [e1, e2, integral_integral_swap (f := fun φ t => lk 0 t * a (φ + t) * b φ) hint]

theorem energy_add_right (ha : IsCirc a A) (hb : IsCirc b B) (hc : IsCirc c C) :
    energy a (fun θ => b θ + c θ) = energy a b + energy a c := by
  rw [energy, energy, energy, ← cavg_add (energy_integrable ha hb) (energy_integrable ha hc)]
  congr 1
  ext φ
  ring

theorem energy_const_mul_right (t : ℝ) (a b : ℝ → ℝ) :
    energy a (fun θ => t * b θ) = t * energy a b := by
  rw [energy, energy, ← cavg_const_mul]
  congr 1
  ext φ
  ring

theorem energy_const_mul_left (t : ℝ) (a b : ℝ → ℝ) :
    energy (fun θ => t * a θ) b = t * energy a b := by
  rw [energy, energy, ← cavg_const_mul]
  congr 1
  ext φ
  rw [cpot_const_mul]
  ring

theorem abs_energy_le (ha : IsCirc a A) (hb : IsCirc b B) :
    |energy a b| ≤ B * (A * cavg fun t => |lk 0 t|) := by
  refine (abs_cavg_mul_le hb ((continuous_cpot_zero ha).intervalIntegrable _ _)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hb.bound_nonneg
  rw [← cavg_const (A * _)]
  exact cavg_mono_ae ((continuous_cpot_zero ha).intervalIntegrable _ _).abs intervalIntegrable_const
    (Eventually.of_forall fun φ => abs_cpot_zero_le ha φ)

/-! ## The maximizer -/

/-- The admissible functions between `R` and the constant `C`, with the average `γ`. -/
structure Adm (R : ℝ → ℝ) (C γ : ℝ) (m : ℝ → ℝ) : Prop where
  /-- A bounded function on the circle. -/
  circ : IsCirc m C
  /-- `R ≤ m`. -/
  le : ∀ᵐ θ : ℝ, R θ ≤ m θ
  /-- `m ≤ C`. -/
  ge : ∀ᵐ θ : ℝ, m θ ≤ C
  /-- The average is `γ`. -/
  avg : cavg m = γ

variable {R : ℝ → ℝ} {γ : ℝ}

/-- Weak limits of admissible functions, with convergence of the potentials at every point. -/
theorem Adm.exists_limit (hR : IsCirc R C) {f : ℕ → ℝ → ℝ} (hf : ∀ n, Adm R C γ (f n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m, Adm R C γ m ∧
      (∀ u : ℝ → ℝ, Continuous u →
        Tendsto (fun n => cavg fun θ => u θ * f (φ n) θ) atTop (𝓝 (cavg fun θ => u θ * m θ))) ∧
      ∀ θ, Tendsto (fun n => cpot 0 (f (φ n)) θ) atTop (𝓝 (cpot 0 m θ)) := by
  set μ := volume.restrict (Set.Ioc 0 (2 * Real.pi)) with hμ
  obtain ⟨φ, hφ, g, hgm, hgi, hg⟩ := exists_weak_fun (μ := μ) f C (fun n => (hf n).circ.aesm.restrict)
    fun n => ae_restrict_of_ae (hf n).circ.bdd
  have hfi : ∀ n, Integrable (f (φ n)) μ := fun n =>
    intervalIntegrable_iff_Ioc.1 ((hf _).circ.intervalIntegrable _ _)
  have hRi : Integrable R μ := intervalIntegrable_iff_Ioc.1 (hR.intervalIntegrable _ _)
  have b1 := le_weak_limit hfi hgi hRi (fun n => ae_restrict_of_ae (hf _).le) hg
  have b2 := weak_limit_le hfi hgi (integrable_const C) (fun n => ae_restrict_of_ae (hf _).ge) hg
  have b3 := le_weak_limit hfi hgi (integrable_const (-C)) (fun n =>
    ae_restrict_of_ae ((hf _).circ.bdd.mono fun θ h => (abs_le.1 h).1)) hg
  set m := perExt g with hm
  have hne : ∀ᵐ θ ∂μ, θ ∈ Set.Ico 0 (2 * Real.pi) := by
    have : ∀ᵐ θ ∂μ, θ ≠ 2 * Real.pi := ae_restrict_of_ae (by simp [ae_iff])
    filter_upwards [ae_restrict_mem measurableSet_Ioc, this] with θ h1 h2
    exact ⟨h1.1.le, lt_of_le_of_ne h1.2 h2⟩
  have hmg : ∀ᵐ θ ∂μ, m θ = g θ := hne.mono fun θ h => perExt_eq g h
  have hp := perExt_periodic g
  have c1 : ∀ᵐ θ : ℝ, R θ ≤ m θ := ae_of_periodic (fun θ => by rw [hR.periodic, hm, hp]) (by
    filter_upwards [b1, hmg] with θ h1 h2
    rwa [h2])
  have c2 : ∀ᵐ θ : ℝ, m θ ≤ C := ae_of_periodic (fun θ => by rw [hm, hp]) (by
    filter_upwards [b2, hmg] with θ h1 h2
    rwa [h2])
  have c3 : ∀ᵐ θ : ℝ, -C ≤ m θ := ae_of_periodic (fun θ => by rw [hm, hp]) (by
    filter_upwards [b3, hmg] with θ h1 h2
    rwa [h2])
  have hmc : IsCirc m C := ⟨hp, (measurable_perExt hgm.measurable).aestronglyMeasurable, by
    filter_upwards [c2, c3] with θ h1 h2
    exact abs_le.2 ⟨h2, h1⟩⟩
  have conv : ∀ u : ℝ → ℝ, Continuous u →
      Tendsto (fun n => cavg fun θ => u θ * f (φ n) θ) atTop (𝓝 (cavg fun θ => u θ * m θ)) := by
    intro u hu
    have hu2 : MemLp u 2 μ := by
      obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Set.Icc 0 (2 * Real.pi)) hu.continuousOn
      refine MemLp.of_bound hu.aestronglyMeasurable K ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      exact hK θ (Set.Ioc_subset_Icc_self hθ)
    have h1 := (hg u hu2).const_mul (2 * Real.pi)⁻¹
    have e : (cavg fun θ => u θ * m θ) = (2 * Real.pi)⁻¹ * ∫ θ, g θ * u θ ∂μ := by
      rw [cavg_eq_integral]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hmg] with θ hθ
      rw [hθ, mul_comm]
    rw [e]
    refine h1.congr fun n => ?_
    rw [cavg_eq_integral]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun θ => mul_comm _ _)
  have havg : cavg m = γ := by
    have h1 := conv (fun _ => 1) continuous_const
    simp only [one_mul, (hf _).avg] at h1
    exact (tendsto_nhds_unique h1 tendsto_const_nhds)
  refine ⟨φ, hφ, m, ⟨hmc, c1, c2, havg⟩, conv, fun θ => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hC := hmc.bound_nonneg
  set s := ε / (2 * (C + 1)) with hs
  have hs0 : 0 < s := by positivity
  have hsC : C * (s / 2) ≤ ε / 4 := by
    calc C * (s / 2) ≤ (C + 1) * (s / 2) := by gcongr; linarith
      _ = ε / 4 := by rw [hs]; field_simp; ring
  have hcont : Continuous fun t => lk s (θ - t) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    unfold lk
    have h1 : ContinuousAt (fun t => 2 * Real.cosh s - 2 * Real.cos (θ - t)) t := by fun_prop
    exact (h1.log (kernel_pos hs0.ne' _).ne').div_const 2
  have h1 := conv _ hcont
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h1 (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have h2 := hN n hn
  rw [Real.dist_eq, ← cpot_eq (hf _).circ, ← cpot_eq hmc] at h2
  have h3 := abs_cpot_sub_le (hf (φ n)).circ hs0.le θ
  have h4 := abs_cpot_sub_le hmc hs0.le θ
  rw [Real.dist_eq]
  rw [abs_lt] at h2 ⊢
  rw [abs_le] at h3 h4
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

theorem Adm.exists_maximizer (hR : IsCirc R C) (hne : ∃ m, Adm R C γ m) :
    ∃ m, Adm R C γ m ∧ ∀ m', Adm R C γ m' → energy m' m' ≤ energy m m := by
  set S : Set ℝ := {e | ∃ m, Adm R C γ m ∧ energy m m = e} with hS
  obtain ⟨m₀, h₀⟩ := hne
  have hSne : S.Nonempty := ⟨_, m₀, h₀, rfl⟩
  have hbdd : BddAbove S := ⟨C * (C * cavg fun t => |lk 0 t|), by
    rintro _ ⟨m, hm, rfl⟩
    exact (le_abs_self _).trans (abs_energy_le hm.circ hm.circ)⟩
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sSup hSne hbdd
  choose f hf hfu using huS
  obtain ⟨φ, hφ, m, hm, hconv, hpt⟩ := Adm.exists_limit hR hf
  refine ⟨m, hm, fun m' hm' => ?_⟩
  have hlim : Tendsto (fun n => energy (f (φ n)) (f (φ n))) atTop (𝓝 (energy m m)) := by
    have e : ∀ n, energy (f (φ n)) (f (φ n)) =
        (cavg fun θ => (cpot 0 (f (φ n)) θ - cpot 0 m θ) * f (φ n) θ) +
          cavg fun θ => cpot 0 m θ * f (φ n) θ := fun n => by
      have i1 := energy_integrable (hf (φ n)).circ (hf (φ n)).circ
      have i2 := energy_integrable hm.circ (hf (φ n)).circ
      rw [← cavg_add ?_ i2]
      · rw [energy]
        congr 1
        ext θ
        ring
      · refine (i1.sub i2).congr fun θ _ => ?_
        ring
    simp only [e]
    rw [show energy m m = 0 + energy m m by ring]
    refine Tendsto.add ?_ (hconv _ (continuous_cpot_zero hm.circ))
    have hD : Tendsto (fun n => C * cavg fun θ => |cpot 0 (f (φ n)) θ - cpot 0 m θ|) atTop
        (𝓝 0) := by
      have h1 : Tendsto (fun n => ∫ θ in (0 : ℝ)..2 * Real.pi,
          |cpot 0 (f (φ n)) θ - cpot 0 m θ|) atTop (𝓝 (∫ θ in (0 : ℝ)..2 * Real.pi, (0 : ℝ))) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ => 2 * (C * cavg fun t => |lk 0 t|)) ?_ ?_ intervalIntegrable_const ?_
        · refine Eventually.of_forall fun n => ?_
          exact ((continuous_cpot_zero (hf (φ n)).circ).sub
            (continuous_cpot_zero hm.circ)).abs.aestronglyMeasurable
        · refine Eventually.of_forall fun n => Eventually.of_forall fun θ _ => ?_
          rw [Real.norm_eq_abs, abs_abs]
          have h1 := abs_cpot_zero_le (hf (φ n)).circ θ
          have h2 := abs_cpot_zero_le hm.circ θ
          exact (abs_sub _ _).trans (by linarith)
        · refine Eventually.of_forall fun θ _ => ?_
          have := ((hpt θ).sub_const (cpot 0 m θ)).abs
          simpa using this
      simp only [intervalIntegral.integral_zero] at h1
      have := (h1.const_mul (2 * Real.pi)⁻¹).const_mul C
      simp only [mul_zero] at this
      exact this
    refine squeeze_zero_norm (fun n => ?_) hD
    exact abs_cavg_mul_le (hf (φ n)).circ
      (((continuous_cpot_zero (hf (φ n)).circ).sub
        (continuous_cpot_zero hm.circ)).intervalIntegrable _ _)
  have h1 : Tendsto (fun n => energy (f (φ n)) (f (φ n))) atTop (𝓝 (sSup S)) := by
    simp only [hfu]
    exact hu.comp hφ.tendsto_atTop
  rw [tendsto_nhds_unique hlim h1]
  exact le_csSup hbdd ⟨m', hm', rfl⟩

/-- The variational inequality at the maximizer. -/
theorem Adm.energy_sub_le {m m' : ℝ → ℝ} (hm : Adm R C γ m)
    (hmax : ∀ m', Adm R C γ m' → energy m' m' ≤ energy m m) (hm' : Adm R C γ m') :
    energy m (fun θ => m' θ - m θ) ≤ 0 := by
  set d := fun θ => m' θ - m θ with hd
  have hdc : IsCirc d (C + C) := hm'.circ.sub hm.circ
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → 2 * energy m d + t * energy d d ≤ 0 := by
    intro t h0 h1
    have htd := hdc.const_mul t
    have hadm : Adm R C γ fun θ => m θ + t * d θ := by
      have hle : ∀ᵐ θ : ℝ, m θ + t * d θ ≤ C ∧ -C ≤ m θ + t * d θ ∧ R θ ≤ m θ + t * d θ := by
        filter_upwards [hm.le, hm.ge, hm'.le, hm'.ge, hm.circ.bdd, hm'.circ.bdd]
          with θ a1 a2 a3 a4 a5 a6
        have e : m θ + t * d θ = (1 - t) * m θ + t * m' θ := by rw [hd]; ring
        have b5 := (abs_le.1 a5).1
        have b6 := (abs_le.1 a6).1
        rw [e]
        have h1' : 0 ≤ 1 - t := by linarith
        refine ⟨?_, ?_, ?_⟩
        · nlinarith [mul_le_mul_of_nonneg_left a2 h1', mul_le_mul_of_nonneg_left a4 h0.le]
        · nlinarith [mul_le_mul_of_nonneg_left b5 h1', mul_le_mul_of_nonneg_left b6 h0.le]
        · nlinarith [mul_le_mul_of_nonneg_left a1 h1', mul_le_mul_of_nonneg_left a3 h0.le]
      refine ⟨⟨(hm.circ.add htd).periodic, (hm.circ.add htd).aesm,
        hle.mono fun θ h => abs_le.2 ⟨h.2.1, h.1⟩⟩, hle.mono fun θ h => h.2.2,
        hle.mono fun θ h => h.1, ?_⟩
      rw [cavg_add (hm.circ.intervalIntegrable _ _) (htd.intervalIntegrable _ _), cavg_const_mul,
        hd, cavg_sub (hm'.circ.intervalIntegrable _ _) (hm.circ.intervalIntegrable _ _), hm.avg,
        hm'.avg]
      ring
    have h2 := hmax _ hadm
    have hsum := hm.circ.add htd
    rw [energy_add_right hsum hm.circ htd, energy_comm hsum hm.circ, energy_comm hsum htd,
      energy_add_right hm.circ hm.circ htd, energy_add_right htd hm.circ htd,
      energy_comm htd hm.circ, energy_const_mul_right, energy_const_mul_right,
      energy_const_mul_left] at h2
    have h3 : t * (2 * energy m d + t * energy d d) ≤ t * 0 := by linarith
    exact le_of_mul_le_mul_left h3 h0
  have hlim : Tendsto (fun t : ℝ => 2 * energy m d + t * energy d d) (𝓝[>] 0)
      (𝓝 (2 * energy m d)) := by
    have : Tendsto (fun t : ℝ => 2 * energy m d + t * energy d d) (𝓝 0)
        (𝓝 (2 * energy m d + 0 * energy d d)) := Continuous.tendsto (by fun_prop) 0
    rw [zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have := le_of_tendsto hlim (by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using key t ht.1 ht.2)
  linarith

/-! ## The constraint `m ≤ C` is not active -/

/-- Mass is not moved from a set with a small potential to one with a large potential. -/
theorem Adm.not_both {m : ℝ → ℝ} (hR : IsCirc R C) (hm : Adm R C γ m)
    (hmax : ∀ m', Adm R C γ m' → energy m' m' ≤ energy m m) {c c' : ℝ} (hc : c < c')
    (h1 : ¬ ∀ᵐ θ : ℝ, R θ < m θ → c ≤ cpot 0 m θ) :
    ∀ᵐ θ : ℝ, c' < cpot 0 m θ → m θ = C := by
  set μ := volume.restrict (Set.Ioc 0 (2 * Real.pi)) with hμ
  set U := cpot 0 m with hU
  have hUc : Continuous U := continuous_cpot_zero hm.circ
  have hUp : Function.Periodic U (2 * Real.pi) := cpot_periodic hm.circ 0
  have hmp := hm.circ.periodic
  have hRp := hR.periodic
  by_contra h2
  -- the two sets, with room for a change
  have hA : ∃ k : ℕ, μ {θ | R θ + 1 / ((k : ℝ) + 1) < m θ ∧ U θ < c} ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine h1 (ae_of_periodic (fun θ => by rw [hRp, hmp, hUp]) ?_)
    have : ∀ᵐ θ ∂μ, ∀ k : ℕ, ¬ (R θ + 1 / ((k : ℝ) + 1) < m θ ∧ U θ < c) :=
      ae_all_iff.2 fun k => measure_eq_zero_iff_ae_notMem.1 (hcon k)
    filter_upwards [this] with θ hθ hlt
    by_contra h3
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
    exact hθ k ⟨by linarith, not_le.1 h3⟩
  have hB : ∃ k : ℕ, μ {θ | m θ + 1 / ((k : ℝ) + 1) < C ∧ c' < U θ} ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine h2 (ae_of_periodic (fun θ => by rw [hmp, hUp]) ?_)
    have : ∀ᵐ θ ∂μ, ∀ k : ℕ, ¬ (m θ + 1 / ((k : ℝ) + 1) < C ∧ c' < U θ) :=
      ae_all_iff.2 fun k => measure_eq_zero_iff_ae_notMem.1 (hcon k)
    filter_upwards [this, ae_restrict_of_ae hm.ge] with θ hθ hle hlt
    by_contra h3
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 (lt_of_le_of_ne hle h3))
    exact hθ k ⟨by linarith, hlt⟩
  obtain ⟨k₁, hA⟩ := hA
  obtain ⟨k₂, hB⟩ := hB
  set e₁ := 1 / ((k₁ : ℝ) + 1) with he₁
  set e₂ := 1 / ((k₂ : ℝ) + 1) with he₂
  have he₁0 : 0 < e₁ := by positivity
  have he₂0 : 0 < e₂ := by positivity
  -- periodic indicator functions
  set PA : ℝ → Prop := fun θ => R θ + e₁ < m θ ∧ U θ < c with hPA
  set PB : ℝ → Prop := fun θ => m θ + e₂ < C ∧ c' < U θ with hPB
  classical
  set iA : ℝ → ℝ := {θ | PA θ}.indicator 1 with hiA
  set iB : ℝ → ℝ := {θ | PB θ}.indicator 1 with hiB
  have nA : NullMeasurableSet {θ | PA θ} volume :=
    (nullMeasurableSet_lt (hR.aesm.aemeasurable.add_const _) hm.circ.aesm.aemeasurable).inter
      (nullMeasurableSet_lt hUc.measurable.aemeasurable aemeasurable_const)
  have nB : NullMeasurableSet {θ | PB θ} volume :=
    (nullMeasurableSet_lt (hm.circ.aesm.aemeasurable.add_const _) aemeasurable_const).inter
      (nullMeasurableSet_lt aemeasurable_const hUc.measurable.aemeasurable)
  have circ_of : ∀ P : ℝ → Prop, (∀ θ, P (θ + 2 * Real.pi) ↔ P θ) →
      NullMeasurableSet {θ | P θ} volume → IsCirc ({θ | P θ}.indicator 1) 1 := fun P hP hn => by
    refine ⟨fun θ => ?_, aestronglyMeasurable_one.indicator₀ hn, Eventually.of_forall fun θ => ?_⟩
    · by_cases h : P θ
      · rw [Set.indicator_of_mem (show θ ∈ {θ | P θ} from h),
          Set.indicator_of_mem (show θ + 2 * Real.pi ∈ {θ | P θ} from (hP θ).2 h)]
        rfl
      · rw [Set.indicator_of_notMem (show θ ∉ {θ | P θ} from h),
          Set.indicator_of_notMem (show θ + 2 * Real.pi ∉ {θ | P θ} from fun h' => h ((hP θ).1 h'))]
    · by_cases h : θ ∈ {θ | P θ} <;> simp [h]
  have cA : IsCirc iA 1 := circ_of PA (fun θ => by simp only [hPA, hRp θ, hmp θ, hUp θ]) nA
  have cB : IsCirc iB 1 := circ_of PB (fun θ => by simp only [hPB, hmp θ, hUp θ]) nB
  have pos_of : ∀ P : ℝ → Prop, NullMeasurableSet {θ | P θ} volume → μ {θ | P θ} ≠ 0 →
      0 < cavg ({θ | P θ}.indicator 1) := fun P hn h0 => by
    rw [cavg_eq_integral]
    refine mul_pos (by positivity) ?_
    rw [integral_indicator₀ (hn.mono_ac Measure.restrict_le_self.absolutelyContinuous)]
    simp only [Pi.one_apply, integral_const, smul_eq_mul, mul_one]
    rw [measureReal_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos h0 (measure_ne_top _ _)
  set α := cavg iA with hα
  set β := cavg iB with hβ
  have hα0 : 0 < α := pos_of PA nA hA
  have hβ0 : 0 < β := pos_of PB nB hB
  set t := min (e₁ / β) (e₂ / α) with ht
  have ht0 : 0 < t := by positivity
  have t1 : t * β ≤ e₁ := by
    have := min_le_left (e₁ / β) (e₂ / α)
    rwa [← ht, le_div_iff₀ hβ0] at this
  have t2 : t * α ≤ e₂ := by
    have := min_le_right (e₁ / β) (e₂ / α)
    rwa [← ht, le_div_iff₀ hα0] at this
  set d : ℝ → ℝ := fun θ => t * α * iB θ - t * β * iA θ with hd
  have hdc := (cB.const_mul (t * α)).sub (cA.const_mul (t * β))
  have hAdm : Adm R C γ fun θ => m θ + d θ := by
    have hle : ∀ᵐ θ : ℝ, R θ ≤ m θ + d θ ∧ m θ + d θ ≤ C := by
      filter_upwards [hm.le, hm.ge] with θ a1 a2
      have hdisj : ¬ (PA θ ∧ PB θ) := fun h => by
        have h1 := h.1.2
        have h2 := h.2.2
        linarith
      by_cases hθ : PA θ
      · have hθ' : ¬ PB θ := fun h => hdisj ⟨hθ, h⟩
        have e1 : iA θ = 1 := Set.indicator_of_mem (show θ ∈ {θ | PA θ} from hθ) _
        have e2 : iB θ = 0 := Set.indicator_of_notMem (show θ ∉ {θ | PB θ} from hθ') _
        rw [hd]
        simp only [e1, e2]
        have := hθ.1
        have : 0 ≤ t * β := by positivity
        constructor <;> linarith
      · have e1 : iA θ = 0 := Set.indicator_of_notMem (show θ ∉ {θ | PA θ} from hθ) _
        by_cases hθ' : PB θ
        · have e2 : iB θ = 1 := Set.indicator_of_mem (show θ ∈ {θ | PB θ} from hθ') _
          rw [hd]
          simp only [e1, e2]
          have := hθ'.1
          have : 0 ≤ t * α := by positivity
          constructor <;> linarith
        · have e2 : iB θ = 0 := Set.indicator_of_notMem (show θ ∉ {θ | PB θ} from hθ') _
          rw [hd]
          simp only [e1, e2]
          constructor <;> linarith
    refine ⟨⟨(hm.circ.add hdc).periodic, (hm.circ.add hdc).aesm, ?_⟩, hle.mono fun θ h => h.1,
      hle.mono fun θ h => h.2, ?_⟩
    · filter_upwards [hle, hR.bdd] with θ h1 h2
      exact abs_le.2 ⟨(abs_le.1 h2).1.trans h1.1, h1.2⟩
    · rw [cavg_add (hm.circ.intervalIntegrable _ _) (hdc.intervalIntegrable _ _), hm.avg,
        cavg_sub ((cB.const_mul _).intervalIntegrable _ _) ((cA.const_mul _).intervalIntegrable _ _),
        cavg_const_mul, cavg_const_mul, ← hα, ← hβ]
      ring
  have h3 := hm.energy_sub_le hmax hAdm
  simp only [add_sub_cancel_left] at h3
  have iA' := energy_integrable hm.circ cA
  have iB' := energy_integrable hm.circ cB
  have h4 : energy m d = t * α * energy m iB - t * β * energy m iA := by
    have e1 : energy m d = cavg fun φ => t * α * (cpot 0 m φ * iB φ) - t * β * (cpot 0 m φ * iA φ) := by
      rw [energy]
      congr 1
      ext θ
      simp only [hd]
      ring
    rw [e1, cavg_sub (iB'.const_mul _) (iA'.const_mul _), cavg_const_mul, cavg_const_mul]
    rfl
  have h5 : c' * β ≤ energy m iB := by
    rw [hβ, ← cavg_const_mul]
    refine cavg_mono_ae ((cB.intervalIntegrable _ _).const_mul _) iB' (Eventually.of_forall fun θ => ?_)
    by_cases hθ : PB θ
    · have e2 : iB θ = 1 := Set.indicator_of_mem (show θ ∈ {θ | PB θ} from hθ) _
      rw [e2, mul_one, mul_one]
      exact hθ.2.le
    · have e2 : iB θ = 0 := Set.indicator_of_notMem (show θ ∉ {θ | PB θ} from hθ) _
      rw [e2, mul_zero, mul_zero]
  have h6 : energy m iA ≤ c * α := by
    rw [hα, ← cavg_const_mul]
    refine cavg_mono_ae iA' ((cA.intervalIntegrable _ _).const_mul _) (Eventually.of_forall fun θ => ?_)
    by_cases hθ : PA θ
    · have e2 : iA θ = 1 := Set.indicator_of_mem (show θ ∈ {θ | PA θ} from hθ) _
      rw [e2, mul_one, mul_one]
      exact hθ.2.le
    · have e2 : iA θ = 0 := Set.indicator_of_notMem (show θ ∉ {θ | PA θ} from hθ) _
      rw [e2, mul_zero, mul_zero]
  have h7 : 0 < t * α * β := by positivity
  rw [h4] at h3
  have h8 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ t * α)
  have h9 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ t * β)
  nlinarith

/-- **Existence.** For every `γ` that is at least the average of the bounded function `R` there
is an extremal function with the average `γ`. -/
theorem exists_upper (hR : IsCirc R B) (hγ : cavg R ≤ γ) :
    ∃ m, IsCirc m (max B (|γ| + 1)) ∧ Upper R m ∧ cavg m = γ := by
  set C := max B (|γ| + 1) with hC
  have hB0 := hR.bound_nonneg
  have hγC : γ < C := (le_abs_self γ).trans_lt ((lt_add_one _).trans_le (le_max_right _ _))
  have hC0 : 0 ≤ C := hB0.trans (le_max_left _ _)
  have hR' : IsCirc R C := hR.mono (le_max_left _ _)
  have hRle : ∀ᵐ θ : ℝ, R θ ≤ C := hR'.bdd.mono fun θ h => (abs_le.1 h).2
  have hRC : cavg R < C := hγ.trans_lt hγC
  -- an admissible function
  have hne : ∃ m, Adm R C γ m := by
    set t := (γ - cavg R) / (C - cavg R) with ht
    have h0 : 0 < C - cavg R := by linarith
    have t0 : 0 ≤ t := div_nonneg (by linarith) h0.le
    have t1 : t ≤ 1 := (div_le_one h0).2 (by linarith)
    have hc1 := hR'.const_mul (1 - t)
    have hc := hc1.add (IsCirc.const (t * C))
    have hb : ∀ᵐ θ : ℝ, R θ ≤ (1 - t) * R θ + t * C ∧ (1 - t) * R θ + t * C ≤ C := by
      filter_upwards [hRle] with θ h
      constructor <;> nlinarith
    refine ⟨fun θ => (1 - t) * R θ + t * C, ⟨hc.periodic, hc.aesm, ?_⟩, hb.mono fun θ h => h.1,
      hb.mono fun θ h => h.2, ?_⟩
    · filter_upwards [hb, hR'.bdd] with θ h1 h2
      exact abs_le.2 ⟨(abs_le.1 h2).1.trans h1.1, h1.2⟩
    · rw [cavg_add (hc1.intervalIntegrable _ _) intervalIntegrable_const, cavg_const_mul, cavg_const]
      have : t * (C - cavg R) = γ - cavg R := div_mul_cancel₀ _ h0.ne'
      linarith
  obtain ⟨m, hm, hmax⟩ := Adm.exists_maximizer hR' hne
  refine ⟨m, hm.circ, ⟨hm.le, ?_⟩, hm.avg⟩
  obtain ⟨φ₀, h0⟩ := exists_max_periodic (continuous_cpot_zero hm.circ) (cpot_periodic hm.circ 0)
  -- below the maximum almost nothing of `m > R` is left
  have key : ∀ c, c < cpot 0 m φ₀ → ∀ᵐ θ : ℝ, R θ < m θ → c ≤ cpot 0 m θ := by
    intro c hc
    by_contra hcon
    obtain ⟨c', h1, h2⟩ := exists_between hc
    have h3 := hm.not_both hR' hmax h1 hcon
    have h4 : ∀ᶠ θ in 𝓝 φ₀, c' < cpot 0 m θ :=
      ((continuous_cpot_zero hm.circ).tendsto φ₀).eventually (lt_mem_nhds h2)
    obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff.1 h4
    have h6 := le_cavg_of_near hm.circ hδ h0 (c := C) (by
      filter_upwards [ae_shift h3 φ₀] with t h6 ht
      exact (h6 (h5 (by rwa [Real.dist_eq, add_sub_cancel_left]))).ge)
    rw [hm.avg] at h6
    linarith
  have h7 : ∀ᵐ θ : ℝ, ∀ k : ℕ, R θ < m θ → cpot 0 m φ₀ - 1 / ((k : ℝ) + 1) ≤ cpot 0 m θ :=
    ae_all_iff.2 fun k => key _ (sub_lt_self _ (by positivity))
  filter_upwards [h7] with θ hθ hlt φ
  refine (h0 φ).trans (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  linarith [hθ k hlt]

/-- **Uniqueness.** -/
theorem Upper.unique {m₁ m₂ : ℝ → ℝ} {B₁ B₂ : ℝ} (hR : IsCirc R B) (hm₁ : IsCirc m₁ B₁)
    (hm₂ : IsCirc m₂ B₂) (h₁ : Upper R m₁) (h₂ : Upper R m₂) (he : cavg m₁ = cavg m₂) :
    ∀ᵐ θ : ℝ, m₁ θ = m₂ θ := by
  have hd := hm₁.sub hm₂
  have hRm : cavg R ≤ cavg m₁ :=
    cavg_mono_ae (hR.intervalIntegrable _ _) (hm₁.intervalIntegrable _ _) h₁.le
  have h0 : cavg (fun θ => |m₁ θ - m₂ θ|) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨m, hm, hup, havg⟩ := exists_upper hR (γ := cavg m₁ + ε / 2) (by linarith)
    have a1 := Upper.mono hm₁ hm h₁ hup (by rw [havg]; linarith)
    have a2 := Upper.mono hm₂ hm h₂ hup (by rw [havg, he]; linarith)
    have hi : IntervalIntegrable (fun θ => (m θ - m₁ θ) + (m θ - m₂ θ)) volume 0 (2 * Real.pi) :=
      ((hm.sub hm₁).add (hm.sub hm₂)).intervalIntegrable _ _
    refine (cavg_mono_ae (hd.intervalIntegrable _ _).abs hi ?_).trans ?_
    · filter_upwards [a1, a2] with θ b1 b2
      rw [abs_le]
      constructor <;> linarith
    · rw [cavg_add ((hm.sub hm₁).intervalIntegrable _ _) ((hm.sub hm₂).intervalIntegrable _ _),
        cavg_sub (hm.intervalIntegrable _ _) (hm₁.intervalIntegrable _ _),
        cavg_sub (hm.intervalIntegrable _ _) (hm₂.intervalIntegrable _ _), havg, he]
      linarith
  have h1 : ∫ θ, |m₁ θ - m₂ θ| ∂volume.restrict (Set.Ioc 0 (2 * Real.pi)) = 0 := by
    rw [cavg_eq_integral] at h0
    have h2 : 0 ≤ ∫ θ, |m₁ θ - m₂ θ| ∂volume.restrict (Set.Ioc 0 (2 * Real.pi)) :=
      integral_nonneg fun θ => abs_nonneg _
    have h3 : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
    nlinarith
  rw [integral_eq_zero_iff_of_nonneg (fun θ => abs_nonneg _)
    (intervalIntegrable_iff_Ioc.1 (hd.intervalIntegrable _ _).abs)] at h1
  refine ae_of_periodic (fun θ => by rw [hm₁.periodic, hm₂.periodic]) ?_
  filter_upwards [h1] with θ hθ
  exact sub_eq_zero.1 (abs_eq_zero.1 hθ)

end ExponentialWindow
