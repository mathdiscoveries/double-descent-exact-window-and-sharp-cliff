/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Weakly convergent subsequences

Bounded sequences in a separable Hilbert space have weakly convergent subsequences. For uniformly
bounded functions the bounds pass to the weak limit.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

open scoped InnerProductSpace

/-- A bounded sequence in a separable Hilbert space has a weakly convergent subsequence. -/
theorem exists_weak_subseq {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (x : ℕ → H) (C : ℝ)
    (h : ∀ n, ‖x n‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ y : H, ∀ z : H, Tendsto (fun n => ⟪x (φ n), z⟫_𝕜) atTop (𝓝 ⟪y, z⟫_𝕜) := by
  have hc := WeakDual.isSeqCompact_closedBall 𝕜 H (0 : StrongDual 𝕜 H) C
  obtain ⟨f, -, φ, hφ, hlim⟩ := hc
    (x := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual 𝕜 H (x n))) fun n => by
      simpa using h n
  refine ⟨φ, hφ, (InnerProductSpace.toDual 𝕜 H).symm (WeakDual.toStrongDual f), fun z => ?_⟩
  have h1 := ((WeakDual.eval_continuous z).tendsto f).comp hlim
  rw [InnerProductSpace.toDual_symm_apply]
  exact h1

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- Uniformly bounded functions have a weakly convergent subsequence. -/
theorem exists_weak_fun (f : ℕ → ℝ → ℝ) (C : ℝ) (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hC : ∀ n, ∀ᵐ x ∂μ, |f n x| ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℝ → ℝ, StronglyMeasurable g ∧ Integrable g μ ∧
      ∀ u : ℝ → ℝ, MemLp u 2 μ →
        Tendsto (fun n => ∫ x, f (φ n) x * u x ∂μ) atTop (𝓝 (∫ x, g x * u x ∂μ)) := by
  have hm : ∀ n, MemLp (f n) 2 μ := fun n => MemLp.of_bound (hf n) C (hC n)
  have : Fact ((1 : ENNReal) ≤ 2) := ⟨one_le_two⟩
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨φ, hφ, y, hy⟩ := exists_weak_subseq (𝕜 := ℝ) (fun n => (hm n).toLp (f n))
    ((measureUnivNNReal μ : ℝ) ^ (ENNReal.toReal 2)⁻¹ * |C|) fun n => by
      refine Lp.norm_le_of_ae_bound (abs_nonneg C) ?_
      filter_upwards [(hm n).coeFn_toLp, hC n] with x h1 h2
      rw [h1]
      exact h2.trans (le_abs_self C)
  refine ⟨φ, hφ, y, Lp.stronglyMeasurable y, (Lp.memLp y).integrable one_le_two,
    fun u hu => ?_⟩
  have h := hy (hu.toLp u)
  simp only [L2.inner_def] at h
  have e : ∀ {a b : ℝ → ℝ}, a =ᵐ[μ] b → ∫ x, a x * u x ∂μ = ∫ x, b x * u x ∂μ := fun hab =>
    integral_congr_ae (hab.mono fun x hx => by simp only [hx])
  have e1 : ∀ v : Lp ℝ 2 μ, ∫ x, ⟪v x, hu.toLp u x⟫_ℝ ∂μ = ∫ x, v x * u x ∂μ := fun v => by
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp] with x hx
    rw [hx, real_inner_eq_re_inner, RCLike.inner_apply]
    simp [mul_comm]
  simp only [e1] at h
  refine h.congr fun n => e (hm (φ n)).coeFn_toLp

omit [IsFiniteMeasure μ] in
theorem setIntegral_eq_mul_indicator (g : ℝ → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ x in s, g x ∂μ = ∫ x, g x * s.indicator 1 x ∂μ := by
  rw [← integral_indicator hs]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases h : x ∈ s <;> simp [h]

/-- An upper bound passes to a weak limit. -/
theorem weak_limit_le {f : ℕ → ℝ → ℝ} {g b : ℝ → ℝ} (hf : ∀ n, Integrable (f n) μ)
    (hg : Integrable g μ) (hb : Integrable b μ) (hle : ∀ n, ∀ᵐ x ∂μ, f n x ≤ b x)
    (h : ∀ u : ℝ → ℝ, MemLp u 2 μ →
      Tendsto (fun n => ∫ x, f n x * u x ∂μ) atTop (𝓝 (∫ x, g x * u x ∂μ))) :
    ∀ᵐ x ∂μ, g x ≤ b x := by
  refine ae_le_of_forall_setIntegral_le hg hb fun s hs _ => ?_
  have h1 := h (s.indicator 1) ((memLp_const (1 : ℝ)).indicator hs.nullMeasurableSet)
  rw [setIntegral_eq_mul_indicator g hs]
  refine le_of_tendsto h1 (Eventually.of_forall fun n => ?_)
  rw [← setIntegral_eq_mul_indicator (f n) hs]
  exact setIntegral_mono_ae (hf n).integrableOn hb.integrableOn (hle n)

theorem le_weak_limit {f : ℕ → ℝ → ℝ} {g b : ℝ → ℝ} (hf : ∀ n, Integrable (f n) μ)
    (hg : Integrable g μ) (hb : Integrable b μ) (hle : ∀ n, ∀ᵐ x ∂μ, b x ≤ f n x)
    (h : ∀ u : ℝ → ℝ, MemLp u 2 μ →
      Tendsto (fun n => ∫ x, f n x * u x ∂μ) atTop (𝓝 (∫ x, g x * u x ∂μ))) :
    ∀ᵐ x ∂μ, b x ≤ g x := by
  have := weak_limit_le (f := fun n x => -f n x) (g := fun x => -g x) (b := fun x => -b x)
    (fun n => (hf n).neg) hg.neg hb.neg (fun n => (hle n).mono fun x hx => neg_le_neg hx)
    fun u hu => by
      simp only [neg_mul, integral_neg]
      exact (h u hu).neg
  exact this.mono fun x hx => neg_le_neg_iff.1 hx

end ExponentialWindow
