/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Tools for square integrable functions

The Cauchy-Schwarz inequality for real and complex functions, and a density principle: a closed linear
condition on square integrable functions holds for a function that is orthogonal to every function that is
orthogonal to all functions with the condition.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

variable {X : Type*} {mX : MeasurableSpace X} {ν : Measure X}

theorem memLp_mul_integrable {f g : X → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    Integrable (fun x => f x * g x) ν := hf.integrable_mul hg

/-- The Cauchy-Schwarz inequality with the absolute value inside. -/
theorem integral_abs_mul_le {f g : X → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ∫ x, |f x * g x| ∂ν ≤ √(∫ x, f x ^ 2 ∂ν) * √(∫ x, g x ^ 2 ∂ν) := by
  have h1 := hf.integrable_sq
  have h2 := hg.integrable_sq
  set a := ∫ x, f x ^ 2 ∂ν with ha
  set b := ∫ x, g x ^ 2 ∂ν with hb
  have ha0 : 0 ≤ a := integral_nonneg fun _ => sq_nonneg _
  have hb0 : 0 ≤ b := integral_nonneg fun _ => sq_nonneg _
  have h3 : ∀ t : ℝ, 0 < t → ∫ x, |f x * g x| ∂ν ≤ t / 2 * a + 1 / (2 * t) * b := fun t ht => by
    rw [ha, hb, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (h1.const_mul _) (h2.const_mul _)]
    refine integral_mono (hf.integrable_mul hg).abs ((h1.const_mul _).add (h2.const_mul _)) fun x => ?_
    have h4 : t / 2 * f x ^ 2 + 1 / (2 * t) * g x ^ 2 - |f x| * |g x| = (t * |f x| - |g x|) ^ 2 / (2 * t) := by
      rw [← sq_abs (f x), ← sq_abs (g x)]
      field_simp
      ring
    have h5 : 0 ≤ (t * |f x| - |g x|) ^ 2 / (2 * t) := by positivity
    simp only [abs_mul]
    linarith
  refine le_of_forall_pos_le_add fun e he => ?_
  -- choose the parameter
  have hc : ∀ δ : ℝ, 0 < δ → ∫ x, |f x * g x| ∂ν ≤ √(a + δ) * √(b + δ) := fun δ hδ => by
    have p1 : 0 < √(a + δ) := Real.sqrt_pos.2 (by linarith)
    have p2 : 0 < √(b + δ) := Real.sqrt_pos.2 (by linarith)
    refine (h3 (√(b + δ) / √(a + δ)) (by positivity)).trans ?_
    have q1 : a ≤ √(a + δ) ^ 2 := by rw [Real.sq_sqrt (by linarith)]; linarith
    have q2 : b ≤ √(b + δ) ^ 2 := by rw [Real.sq_sqrt (by linarith)]; linarith
    calc _ ≤ √(b + δ) / √(a + δ) / 2 * √(a + δ) ^ 2 + 1 / (2 * (√(b + δ) / √(a + δ))) * √(b + δ) ^ 2 := by
          gcongr
      _ = _ := by
        field_simp
        ring
  have hlim : Tendsto (fun δ : ℝ => √(a + δ) * √(b + δ)) (𝓝[>] 0) (𝓝 (√(a + 0) * √(b + 0))) := by
    refine Tendsto.mono_left (Continuous.tendsto ?_ 0) nhdsWithin_le_nhds
    fun_prop
  rw [add_zero, add_zero] at hlim
  have := ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with δ hδ using hc δ hδ)
  linarith

/-- The Cauchy-Schwarz inequality for a product with a bounded complex factor. -/
theorem norm_integral_mul_le {f g : X → ℝ} {a : X → ℂ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) {C : ℝ}
    (hC : ∀ᵐ x ∂ν, ‖a x‖ ≤ C) (hC0 : 0 ≤ C) :
    ‖∫ x, ((f x * g x : ℝ) : ℂ) * a x ∂ν‖ ≤ C * (√(∫ x, f x ^ 2 ∂ν) * √(∫ x, g x ^ 2 ∂ν)) := by
  refine (norm_integral_le_of_norm_le (g := fun x => C * |f x * g x|) ((hf.integrable_mul hg).abs.const_mul C)
    ?_).trans ?_
  · filter_upwards [hC] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_abs_mul_le hf hg) hC0

theorem integrable_mul_bdd {f g : X → ℝ} {a : X → ℂ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    (ha : AEStronglyMeasurable a ν) {C : ℝ} (hC : ∀ᵐ x ∂ν, ‖a x‖ ≤ C) :
    Integrable (fun x => ((f x * g x : ℝ) : ℂ) * a x) ν := by
  have h := (hf.integrable_mul hg).ofReal (𝕜 := ℂ)
  have := h.bdd_mul (c := C) ha hC
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.mul_apply]
  exact mul_comm _ _

/-- **A density principle.** Let `P` be a linear condition on square integrable functions that is closed
under limits in the mean. If `ψ₀` is orthogonal to every function that is orthogonal to all functions with
`P`, then `ψ₀` has `P`. -/
theorem mem_of_orth {P : (X → ℝ) → Prop} (h0 : P fun _ => 0)
    (hadd : ∀ f g, MemLp f 2 ν → MemLp g 2 ν → P f → P g → P fun x => f x + g x)
    (hsmul : ∀ (c : ℝ) f, MemLp f 2 ν → P f → P fun x => c * f x)
    (hcl : ∀ f, MemLp f 2 ν → (∀ ε > 0, ∃ g, MemLp g 2 ν ∧ P g ∧ ∫ x, (f x - g x) ^ 2 ∂ν ≤ ε) → P f)
    {ψ₀ : X → ℝ} (hψ₀ : MemLp ψ₀ 2 ν)
    (H : ∀ g, MemLp g 2 ν → (∀ ψ, MemLp ψ 2 ν → P ψ → ∫ x, g x * ψ x ∂ν = 0) → ∫ x, g x * ψ₀ x ∂ν = 0) :
    P ψ₀ := by
  have hcongr : ∀ f g, MemLp f 2 ν → MemLp g 2 ν → P g → f =ᵐ[ν] g → P f := fun f g hf hg hP h =>
    hcl f hf fun ε hε => ⟨g, hg, hP, by
      have : ∫ x, (f x - g x) ^ 2 ∂ν = ∫ x, (0 : ℝ) ∂ν := integral_congr_ae (by
        filter_upwards [h] with x hx
        rw [hx, sub_self, zero_pow two_ne_zero])
      rw [this, integral_zero]
      exact hε.le⟩
  let M : Submodule ℝ (Lp ℝ 2 ν) :=
    { carrier := {f | P f}
      add_mem' := fun {f g} hf hg => hcongr _ _ (Lp.memLp _) ((Lp.memLp f).add (Lp.memLp g))
        (hadd _ _ (Lp.memLp f) (Lp.memLp g) hf hg) (Lp.coeFn_add f g)
      zero_mem' := hcongr _ _ (Lp.memLp _) MemLp.zero' h0 (Lp.coeFn_zero ℝ 2 ν)
      smul_mem' := fun c f hf => hcongr _ _ (Lp.memLp _) ((Lp.memLp f).const_mul c)
        (hsmul c _ (Lp.memLp f) hf) (Lp.coeFn_smul c f) }
  have hdist : ∀ f g : Lp ℝ 2 ν, ∫ x, (f x - g x) ^ 2 ∂ν = ‖f - g‖ ^ 2 := fun f g => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f g] with x hx
    rw [hx]
    simp [pow_two]
  have hMcl : IsClosed (M : Set (Lp ℝ 2 ν)) := by
    refine isClosed_of_closure_subset fun f hf => ?_
    refine hcl _ (Lp.memLp f) fun ε hε => ?_
    obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.1 hf (√ε) (Real.sqrt_pos.2 hε)
    refine ⟨g, Lp.memLp g, hg, ?_⟩
    rw [hdist, ← dist_eq_norm]
    calc dist f g ^ 2 ≤ √ε ^ 2 := pow_le_pow_left₀ dist_nonneg hd.le 2
      _ = ε := Real.sq_sqrt hε.le
  haveI : CompleteSpace M := hMcl.completeSpace_coe
  have hmem : hψ₀.toLp ψ₀ ∈ M := by
    rw [← Submodule.orthogonal_orthogonal M, Submodule.mem_orthogonal]
    intro g hg
    rw [L2.inner_def]
    have h1 := H g (Lp.memLp g) fun ψ hψ hP => by
      have h2 : hψ.toLp ψ ∈ M := hcongr _ _ (Lp.memLp _) hψ hP hψ.coeFn_toLp
      have h3 := (Submodule.mem_orthogonal M g).1 hg _ h2
      rw [L2.inner_def] at h3
      rw [← h3]
      refine integral_congr_ae ?_
      filter_upwards [hψ.coeFn_toLp] with x hx
      rw [hx]
      simp
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [hψ₀.coeFn_toLp] with x hx
    rw [hx]
    simp [mul_comm]
  exact hcongr _ _ hψ₀ (Lp.memLp _) hmem hψ₀.coeFn_toLp.symm

end

end ExponentialWindow
