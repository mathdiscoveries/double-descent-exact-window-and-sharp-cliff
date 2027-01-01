/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.LocalInterp
public import ExponentialWindowDoubleDescentPolynomialRegression.TrigBernstein
public import ExponentialWindowDoubleDescentPolynomialRegression.NullOrth
public import ExponentialWindowDoubleDescentPolynomialRegression.NullOrthLimit
public import ExponentialWindowDoubleDescentPolynomialRegression.SquareTools
public import ExponentialWindowDoubleDescentPolynomialRegression.Transfer

/-!
# The weight in the angle variable

The norm of a polynomial in `L²(w)` is written as an integral over the angle `θ` in `(0, π)`, with
the factor `ω(θ) = √(w/η)(cos θ)/√π`. This is the change of variables `x = cos θ` that is used for
all of section 5 of the written proof.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

/-- Lebesgue measure on `(0, π)`, the range of the angle `θ`. -/
def angM : Measure ℝ := volume.restrict (Set.Ioo 0 Real.pi)

instance : IsFiniteMeasure angM := by
  rw [angM]
  exact ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩

theorem integral_angM (f : ℝ → ℝ) : ∫ θ, f θ ∂angM = ∫ θ in (0 : ℝ)..Real.pi, f θ := by
  rw [angM, intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]

theorem ae_angM {P : ℝ → Prop} : (∀ᵐ θ ∂angM, P θ) ↔ ∀ᵐ θ : ℝ, θ ∈ Set.Ioo 0 Real.pi → P θ :=
  ae_restrict_iff' measurableSet_Ioo

theorem cos_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) : Real.cos θ ∈ Set.Ioo (-1 : ℝ) 1 := by
  constructor
  · rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2
  · rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1

/-- The factor `ω(θ) = √(w(cos θ)/(π η(cos θ)))`. -/
def omg (α β θ : ℝ) : ℝ := √(wq α β (Real.cos θ) / Real.pi)

/-- The function `û(θ) = ω(θ) u(cos θ)`, whose norm in `L²(0, π)` is the norm of `u` in `L²(w)`. -/
def hatf (α β : ℝ) (u : ℝ[X]) (θ : ℝ) : ℝ := omg α β θ * trv u θ

variable {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β)
include hα hβ

theorem omg_sq {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) : omg α β θ ^ 2 = wq α β (Real.cos θ) / Real.pi :=
  Real.sq_sqrt (div_nonneg ((exists_wq_bound hα hβ).2.1 _ (cos_mem_Ioo hθ)).le Real.pi_pos.le)

theorem omg_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) : 0 < omg α β θ :=
  Real.sqrt_pos.2 (div_pos ((exists_wq_bound hα hβ).2.1 _ (cos_mem_Ioo hθ)) Real.pi_pos)

theorem continuousOn_omg : ContinuousOn (omg α β) (Set.Ioo 0 Real.pi) :=
  (((exists_wq_bound hα hβ).1.comp Real.continuous_cos.continuousOn fun _ h => cos_mem_Ioo h).div_const
    _).sqrt

theorem exists_omg_le : ∃ G : ℝ, 0 ≤ G ∧ ∀ θ ∈ Set.Ioo 0 Real.pi, |omg α β θ| ≤ G := by
  obtain ⟨-, -, -, G, hG⟩ := exists_wq_bound hα hβ
  refine ⟨√(|G| / Real.pi), Real.sqrt_nonneg _, fun θ hθ => ?_⟩
  rw [omg, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    ((le_abs_self _).trans ((hG _ (cos_mem_Ioo hθ)).trans (le_abs_self _))) Real.pi_pos.le)

theorem aesm_omg : AEStronglyMeasurable (omg α β) angM :=
  (continuousOn_omg hα hβ).aestronglyMeasurable measurableSet_Ioo

theorem aesm_hatf (u : ℝ[X]) : AEStronglyMeasurable (hatf α β u) angM :=
  (aesm_omg hα hβ).mul (continuous_trv u).aestronglyMeasurable

theorem exists_hatf_le (u : ℝ[X]) : ∃ G : ℝ, 0 ≤ G ∧ ∀ θ ∈ Set.Ioo 0 Real.pi, |hatf α β u θ| ≤ G := by
  obtain ⟨G, hG0, hG⟩ := exists_omg_le hα hβ
  obtain ⟨C, hC0, hC⟩ := exists_abs_eval_le u
  refine ⟨G * C, mul_nonneg hG0 hC0, fun θ hθ => ?_⟩
  rw [hatf, abs_mul]
  exact mul_le_mul (hG θ hθ) (hC _ (cos_mem_Icc θ)) (abs_nonneg _) hG0

theorem memLp_hatf (u : ℝ[X]) : MemLp (hatf α β u) 2 angM := by
  obtain ⟨G, -, hG⟩ := exists_hatf_le hα hβ u
  exact MemLp.of_bound (aesm_hatf hα hβ u) G (ae_angM.2 (Eventually.of_forall hG))

theorem form_eq_integral (hw : IsWeight (jacobi α β)) (u v : ℝ[X]) :
    form (jacobi α β) hw u v = ∫ θ, hatf α β u θ * hatf α β v θ ∂angM := by
  have h1 : form (jacobi α β) hw u v = ∫ x in (-1 : ℝ)..1, (u.eval x * v.eval x * wq α β x) * arcsine x := by
    rw [form_apply]
    refine intervalIntegral.integral_congr_ae ?_
    have h2 : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [h2] with x hx hx'
    rw [Set.uIoc_of_le (by norm_num)] at hx'
    rw [← (exists_wq_bound hα hβ).2.2.1 x ⟨hx'.1, lt_of_le_of_ne hx'.2 hx⟩, eval_mul]
    ring
  rw [h1, integral_mul_arcsine, ← intervalIntegral.integral_const_mul, ← integral_angM]
  refine integral_congr_ae (ae_angM.2 (Eventually.of_forall fun θ hθ => ?_))
  have h3 := omg_sq hα hβ hθ
  simp only [hatf, trv]
  rw [show omg α β θ * u.eval (Real.cos θ) * (omg α β θ * v.eval (Real.cos θ)) =
    omg α β θ ^ 2 * (u.eval (Real.cos θ) * v.eval (Real.cos θ)) by ring, h3]
  ring

theorem normSq_eq_integral (u : ℝ[X]) : normSq (jacobi α β) u = ∫ θ, hatf α β u θ ^ 2 ∂angM := by
  rw [normSq_eq_form (isWeight_jacobi hα hβ), form_eq_integral hα hβ (isWeight_jacobi hα hβ) u u]
  exact integral_congr_ae (Eventually.of_forall fun θ => by ring)

end

end ExponentialWindow
