/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Orthonormal polynomials exist

For an integrable weight that is positive almost everywhere the form `∫ p q w` is positive definite
on polynomials, so `X^k` has an orthogonal projection to the polynomials of degree less than `k`.
Adapted from the Lean package of our earlier result on equispaced nodes.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-- A weight on `(-1, 1)`: integrable with integral `1`. -/
structure IsWeight (w : ℝ → ℝ) : Prop where
  /-- `w` is integrable on `(-1, 1)`. -/
  integrable : IntervalIntegrable w volume (-1) 1
  /-- `∫_{-1}^{1} w(x) dx = 1`. -/
  integral_eq_one : ∫ x in (-1 : ℝ)..1, w x = 1

/-- The weight is positive almost everywhere on `(-1, 1)`. -/
def IsPositive (w : ℝ → ℝ) : Prop := ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), 0 < w x

theorem intervalIntegrable_eval_mul {w : ℝ → ℝ} (hw : IsWeight w) (p : ℝ[X]) :
    IntervalIntegrable (fun x => p.eval x * w x) volume (-1) 1 :=
  hw.integrable.continuousOn_mul p.continuous.continuousOn

/-- The bilinear form `∫_{-1}^{1} p q w dx`. -/
def form (w : ℝ → ℝ) (hw : IsWeight w) : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q => ∫ x in (-1 : ℝ)..1, (p * q).eval x * w x)
    (fun p p' q => by
      simp only [add_mul, eval_add]
      exact intervalIntegral.integral_add (intervalIntegrable_eval_mul hw _)
        (intervalIntegrable_eval_mul hw _))
    (fun c p q => by
      rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [smul_eq_C_mul, eval_mul, eval_C]
      ring)
    (fun p q q' => by
      simp only [mul_add, add_mul, eval_add]
      exact intervalIntegral.integral_add (intervalIntegrable_eval_mul hw _)
        (intervalIntegrable_eval_mul hw _))
    (fun c p q => by
      rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [smul_eq_C_mul, eval_mul, eval_C]
      ring)

theorem form_apply {w : ℝ → ℝ} (hw : IsWeight w) (p q : ℝ[X]) :
    form w hw p q = ∫ x in (-1 : ℝ)..1, (p * q).eval x * w x := rfl

theorem form_comm {w : ℝ → ℝ} (hw : IsWeight w) (p q : ℝ[X]) : form w hw p q = form w hw q p := by
  rw [form_apply, form_apply, mul_comm]

theorem form_self_pos {w : ℝ → ℝ} (hw : IsWeight w) (h1 : IsPositive w) {p : ℝ[X]} (hp : p ≠ 0) :
    0 < form w hw p p := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hroot : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), p.eval x ≠ 0 := by
    refine ae_restrict_of_ae ?_
    have h0 : (volume : Measure ℝ) {x | p.IsRoot x} = 0 :=
      (finite_setOfPred_isRoot hp).measure_zero _
    exact measure_eq_zero_iff_ae_notMem.1 h0
  have hpos : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), 0 < (p * p).eval x * w x := by
    filter_upwards [hroot, h1] with x hx hwx
    rw [eval_mul]
    exact mul_pos (mul_self_pos.2 hx) hwx
  have hint : Integrable (fun x => (p * p).eval x * w x)
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).1 (intervalIntegrable_eval_mul hw (p * p))
  rw [form_apply, intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] fun x => (p * p).eval x * w x := by
    filter_upwards [hpos] with x hx using hx.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun h0 => ?_
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 h0.symm
  have hfalse : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), False := by
    filter_upwards [hz, hpos] with x hx hx'
    exact absurd hx hx'.ne'
  rw [ae_iff] at hfalse
  simp at hfalse
  norm_num at hfalse

/-- A polynomial of degree `k` that is orthogonal to all polynomials of smaller degree. -/
theorem exists_orthogonal {w : ℝ → ℝ} (hw : IsWeight w) (h1 : IsPositive w) (k : ℕ) :
    ∃ q : ℝ[X], q.degree = k ∧ ∀ r : ℝ[X], r.degree < k → form w hw q r = 0 := by
  let B : degreeLT ℝ k →ₗ[ℝ] Module.Dual ℝ (degreeLT ℝ k) :=
    (form w hw).domRestrict₁₂ (degreeLT ℝ k) (degreeLT ℝ k)
  have hB : Function.Injective B := by
    refine (injective_iff_map_eq_zero B).2 fun p hp => ?_
    by_contra hne
    have h := form_self_pos hw h1 (p := (p : ℝ[X])) (by simpa using hne)
    have h' : B p p = form w hw p p := rfl
    rw [← h', hp] at h
    simp at h
  have : FiniteDimensional ℝ (degreeLT ℝ k) :=
    Module.Finite.equiv (degreeLTEquiv ℝ k).symm
  have hS : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := degreeLT ℝ k)).symm).1 hB
  obtain ⟨r, hr⟩ := hS ((form w hw (X ^ k)).domRestrict (degreeLT ℝ k))
  have hrd : (r : ℝ[X]).degree < k := mem_degreeLT.1 r.2
  refine ⟨X ^ k - (r : ℝ[X]), ?_, fun q hq => ?_⟩
  · rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  · have h := LinearMap.congr_fun hr ⟨q, mem_degreeLT.2 hq⟩
    have h' : form w hw r q = form w hw (X ^ k) q := h
    rw [map_sub, LinearMap.sub_apply, h', sub_self]

/-- Used for the existence part of `orthonormal_polynomials`. -/
theorem exists_isOrthonormal {w : ℝ → ℝ} (hw : IsWeight w) (h1 : IsPositive w) :
    ∃ φ : ℕ → ℝ[X], IsOrthonormal w φ := by
  choose q hq hort using exists_orthogonal hw h1
  have hpos : ∀ k, 0 < form w hw (q k) (q k) := fun k => form_self_pos hw h1 fun h => by
    have := hq k
    rw [h, degree_zero] at this
    exact absurd this (by simp)
  have hne : ∀ k, (√(form w hw (q k) (q k)))⁻¹ ≠ 0 := fun k =>
    inv_ne_zero (Real.sqrt_pos.2 (hpos k)).ne'
  refine ⟨fun k => (√(form w hw (q k) (q k)))⁻¹ • q k, fun k => ?_, fun j k => ?_⟩
  · rw [degree_smul_of_smul_regular _ (IsSMulRegular.of_ne_zero (hne k)), hq k]
  · have h : ∫ x in (-1 : ℝ)..1, ((√(form w hw (q j) (q j)))⁻¹ • q j).eval x *
        ((√(form w hw (q k) (q k)))⁻¹ • q k).eval x * w x =
        form w hw ((√(form w hw (q j) (q j)))⁻¹ • q j) ((√(form w hw (q k) (q k)))⁻¹ • q k) := by
      simp only [form_apply, eval_mul]
    simp only [h, map_smul, LinearMap.smul_apply, smul_eq_mul]
    split_ifs with hjk
    · subst hjk
      have h2 := Real.mul_self_sqrt (hpos j).le
      have h3 := (Real.sqrt_pos.2 (hpos j)).ne'
      field_simp
      rw [sq, h2]
    · rcases lt_or_gt_of_ne hjk with hlt | hlt
      · rw [form_comm hw (q j) (q k), hort k (q j) (by rw [hq j]; exact_mod_cast hlt)]
        simp
      · rw [hort j (q k) (by rw [hq k]; exact_mod_cast hlt)]
        simp

end ExponentialWindow
