/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Defs
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Integrals over the boundary of a rectangle

The file defines the integral over the boundary of a rectangle that is symmetric about the real
axis. It proves Cauchy's formula for a point on the real axis, and the residue formula for `Φ /
(exp(i ψ) - 1)`, where `ψ(z) = π (n - 1) (z + 1)` and `Φ` is entire: inside the contour the
only possible poles are the equispaced points. It is used for the contour argument in Lemma 6 of the
written proof, after the phase is made linear. Adapted from the Lean package of our earlier result on equispaced nodes.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-- The integral of `f` over the boundary of `[L, R] × [-e, e]`, positively oriented. -/
def rectInt (f : ℂ → ℂ) (L R e : ℝ) : ℂ :=
  (∫ x : ℝ in L..R, f (x + ((-e : ℝ) : ℂ) * Complex.I)) -
    (∫ x : ℝ in L..R, f (x + (e : ℂ) * Complex.I)) +
    Complex.I * (∫ y : ℝ in (-e)..e, f (R + y * Complex.I)) -
    Complex.I * (∫ y : ℝ in (-e)..e, f (L + y * Complex.I))

/-- The closed rectangle `[L, R] × [-e, e]`. -/
def rect (L R e : ℝ) : Set ℂ := Set.Icc L R ×ℂ Set.Icc (-e) e

theorem rectInt_eq_zero {f : ℂ → ℂ} {L R e : ℝ} (hLR : L ≤ R) (he : 0 ≤ e)
    (h : DifferentiableOn ℂ f (rect L R e)) : rectInt f L R e = 0 := by
  have h1 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨L, -e⟩ ⟨R, e⟩ (by
    rw [Set.uIcc_of_le hLR, Set.uIcc_of_le (by linarith : -e ≤ e)]
    exact h)
  simpa only [rectInt, smul_eq_mul] using h1

theorem rect_mem_nhds {L R e c : ℝ} (hc : c ∈ Set.Ioo L R) (he : 0 < e) :
    rect L R e ∈ 𝓝 (c : ℂ) := by
  refine Filter.inter_mem (Complex.continuous_re.continuousAt.preimage_mem_nhds ?_)
    (Complex.continuous_im.continuousAt.preimage_mem_nhds ?_)
  · rw [Complex.ofReal_re]; exact Icc_mem_nhds hc.1 hc.2
  · rw [Complex.ofReal_im]; exact Icc_mem_nhds (by linarith) he

theorem add_mul_I_ne_zero {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) : (x : ℂ) + y * Complex.I ≠ 0 := by
  intro h0
  have h1 := congrArg Complex.re h0
  have h2 := congrArg Complex.im h0
  simp at h1 h2
  tauto

theorem inv_side {A y : ℝ} (h : A ≠ 0 ∨ y ≠ 0) : ((A : ℂ) + y * Complex.I)⁻¹ =
    ((A * (y ^ 2 + A ^ 2)⁻¹ : ℝ) : ℂ) - ((y * (y ^ 2 + A ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I := by
  have h3 : ((y : ℂ) ^ 2 + (A : ℂ) ^ 2) ≠ 0 := by
    have : y ^ 2 + A ^ 2 ≠ 0 := by
      rcases h with h | h <;> positivity
    exact_mod_cast this
  refine inv_eq_of_mul_eq_one_right ?_
  push_cast
  field_simp
  linear_combination (-(y : ℂ) ^ 2) * Complex.I_sq

theorem inv_sub_inv_add {x e : ℝ} (he : 0 < e) :
    ((x : ℂ) + ((-e : ℝ) : ℂ) * Complex.I)⁻¹ - ((x : ℂ) + (e : ℂ) * Complex.I)⁻¹ =
      ((2 * e * (x ^ 2 + e ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I := by
  rw [inv_side (Or.inr (neg_ne_zero.2 he.ne')), inv_side (Or.inr he.ne'), neg_sq,
    add_comm (x ^ 2)]
  push_cast
  ring

theorem integral_inv_side {A e : ℝ} (hA : A ≠ 0) :
    ∫ y : ℝ in (-e)..e, ((A : ℂ) + y * Complex.I)⁻¹ = ((2 * Real.arctan (e / A) : ℝ) : ℂ) := by
  have hne : ∀ y : ℝ, y ^ 2 + A ^ 2 ≠ 0 := fun y => by positivity
  have hodd : ∫ y : ℝ in (-e)..e, y * (y ^ 2 + A ^ 2)⁻¹ = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := -e) (b := e)
      (fun y : ℝ => y * (y ^ 2 + A ^ 2)⁻¹)
    simp only [neg_neg, neg_sq, neg_mul, intervalIntegral.integral_neg] at h
    linarith
  simp only [inv_side (Or.inl hA)]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hodd,
    intervalIntegral.integral_const_mul]
  simp only [add_comm _ (A ^ 2)]
  rw [integral_inv_sq_add_sq hA, neg_div, Real.arctan_neg]
  · have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA
    push_cast
    field_simp
    ring
  · refine Continuous.intervalIntegrable ?_ _ _
    exact Complex.continuous_ofReal.comp (continuous_const.mul
      (Continuous.inv₀ (by fun_prop) hne))
  · refine Continuous.intervalIntegrable ?_ _ _
    exact (Complex.continuous_ofReal.comp (continuous_id.mul
      (Continuous.inv₀ (by fun_prop) hne))).mul continuous_const

theorem arctan_div_add {A e : ℝ} (hA : 0 < A) (he : 0 < e) :
    Real.arctan (A / e) + Real.arctan (e / A) = Real.pi / 2 := by
  have h := Real.arctan_inv_of_pos (div_pos hA he)
  rw [inv_div] at h
  linarith

theorem rectInt_inv {L R e c : ℝ} (hc : c ∈ Set.Ioo L R) (he : 0 < e) :
    rectInt (fun z => (z - c)⁻¹) L R e = 2 * Real.pi * Complex.I := by
  have hA : 0 < R - c := sub_pos.2 hc.2
  have hB : 0 < c - L := sub_pos.2 hc.1
  have hhor : (∫ x : ℝ in L..R, ((x : ℂ) + ((-e : ℝ) : ℂ) * Complex.I - c)⁻¹) -
      (∫ x : ℝ in L..R, ((x : ℂ) + (e : ℂ) * Complex.I - c)⁻¹) =
      ((2 * (Real.arctan ((R - c) / e) + Real.arctan ((c - L) / e)) : ℝ) : ℂ) * Complex.I := by
    have hcont : ∀ t : ℝ, t ≠ 0 →
        Continuous fun x : ℝ => ((x : ℂ) + (t : ℂ) * Complex.I - c)⁻¹ := fun t ht => by
      refine Continuous.inv₀ (by fun_prop) fun x => ?_
      have := add_mul_I_ne_zero (x := x - c) (y := t) (Or.inr ht)
      push_cast at this
      intro h0
      exact this (by rw [← h0]; ring)
    rw [← intervalIntegral.integral_sub ((hcont _ (neg_ne_zero.2 he.ne')).intervalIntegrable _ _)
      ((hcont _ he.ne').intervalIntegrable _ _)]
    have e1 : ∀ x : ℝ, ((x : ℂ) + ((-e : ℝ) : ℂ) * Complex.I - c)⁻¹ -
        ((x : ℂ) + (e : ℂ) * Complex.I - c)⁻¹ =
        ((2 * e * ((x - c) ^ 2 + e ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I := fun x => by
      rw [← inv_sub_inv_add he]
      push_cast
      congr 2 <;> ring
    simp only [e1]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun x => (x ^ 2 + e ^ 2)⁻¹) c]
    simp only [add_comm _ (e ^ 2)]
    rw [integral_inv_sq_add_sq he.ne']
    congr 2
    rw [show (L - c) / e = -((c - L) / e) by ring, Real.arctan_neg]
    field_simp
    ring
  have hR : ∫ y : ℝ in (-e)..e, ((R : ℂ) + y * Complex.I - c)⁻¹ =
      ((2 * Real.arctan (e / (R - c)) : ℝ) : ℂ) := by
    rw [← integral_inv_side hA.ne']
    refine intervalIntegral.integral_congr fun y _ => ?_
    push_cast
    congr 1
    ring
  have hL : ∫ y : ℝ in (-e)..e, ((L : ℂ) + y * Complex.I - c)⁻¹ =
      -((2 * Real.arctan (e / (c - L)) : ℝ) : ℂ) := by
    have h := integral_inv_side (A := L - c) (e := e) (by linarith : L - c ≠ 0)
    rw [show e / (L - c) = -(e / (c - L)) by rw [← neg_sub c L, div_neg], Real.arctan_neg] at h
    rw [show (2 * -Real.arctan (e / (c - L)) : ℝ) = -(2 * Real.arctan (e / (c - L))) by ring,
      Complex.ofReal_neg] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun y _ => ?_
    push_cast
    congr 1
    ring
  have h1 := arctan_div_add hA he
  have h2 := arctan_div_add hB he
  rw [rectInt, hhor, hR, hL]
  have h3 : (2 * Real.pi : ℝ) = 2 * (Real.arctan ((R - c) / e) + Real.arctan ((c - L) / e)) +
      2 * Real.arctan (e / (R - c)) + 2 * Real.arctan (e / (c - L)) := by linarith
  have h4 := congrArg (fun t : ℝ => (t : ℂ)) h3
  push_cast at h4 ⊢
  rw [h4]
  ring

/-- The values of `f` on the boundary of the rectangle are integrable along each side. -/
def SideInt (f : ℂ → ℂ) (L R e : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + ((-e : ℝ) : ℂ) * Complex.I)) volume L R ∧
    IntervalIntegrable (fun x : ℝ => f (x + (e : ℂ) * Complex.I)) volume L R ∧
    IntervalIntegrable (fun y : ℝ => f (R + y * Complex.I)) volume (-e) e ∧
    IntervalIntegrable (fun y : ℝ => f (L + y * Complex.I)) volume (-e) e

/-- The boundary of the rectangle. -/
def bdry (L R e : ℝ) : Set ℂ :=
  {z | z ∈ rect L R e ∧ (z.im = -e ∨ z.im = e ∨ z.re = R ∨ z.re = L)}

theorem mem_rect {L R e : ℝ} {z : ℂ} :
    z ∈ rect L R e ↔ (L ≤ z.re ∧ z.re ≤ R) ∧ -e ≤ z.im ∧ z.im ≤ e := Iff.rfl

theorem sides_mem {L R e : ℝ} (hLR : L ≤ R) (he : 0 ≤ e) :
    (∀ x ∈ Set.Icc L R, (x : ℂ) + ((-e : ℝ) : ℂ) * Complex.I ∈ bdry L R e) ∧
      (∀ x ∈ Set.Icc L R, (x : ℂ) + (e : ℂ) * Complex.I ∈ bdry L R e) ∧
      (∀ y ∈ Set.Icc (-e) e, (R : ℂ) + y * Complex.I ∈ bdry L R e) ∧
      ∀ y ∈ Set.Icc (-e) e, (L : ℂ) + y * Complex.I ∈ bdry L R e := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;>
    simp only [bdry, Set.mem_ofPred_eq, mem_rect] <;> simp <;>
    simp only [Set.mem_Icc] at hx <;> grind

theorem sideInt_of_continuousOn {f : ℂ → ℂ} {L R e : ℝ} (hLR : L ≤ R) (he : 0 ≤ e)
    (h : ContinuousOn f (bdry L R e)) : SideInt f L R e := by
  obtain ⟨h1, h2, h3, h4⟩ := sides_mem hLR he
  have he' : -e ≤ e := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (h.comp (by fun_prop) h1).intervalIntegrable_of_Icc hLR
  · exact (h.comp (by fun_prop) h2).intervalIntegrable_of_Icc hLR
  · exact (h.comp (by fun_prop) h3).intervalIntegrable_of_Icc he'
  · exact (h.comp (by fun_prop) h4).intervalIntegrable_of_Icc he'

theorem rectInt_congr {f g : ℂ → ℂ} {L R e : ℝ} (hLR : L ≤ R) (he : 0 ≤ e)
    (h : ∀ z ∈ bdry L R e, f z = g z) : rectInt f L R e = rectInt g L R e := by
  obtain ⟨h1, h2, h3, h4⟩ := sides_mem hLR he
  have he' : -e ≤ e := by linarith
  unfold rectInt
  congr 1
  · congr 1
    · congr 1 <;> refine intervalIntegral.integral_congr fun x hx => ?_
      · rw [Set.uIcc_of_le hLR] at hx; exact h _ (h1 x hx)
      · rw [Set.uIcc_of_le hLR] at hx; exact h _ (h2 x hx)
    · congr 1
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le he'] at hx; exact h _ (h3 x hx)
  · congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le he'] at hx; exact h _ (h4 x hx)

theorem rectInt_add {f g : ℂ → ℂ} {L R e : ℝ} (hf : SideInt f L R e) (hg : SideInt g L R e) :
    rectInt (fun z => f z + g z) L R e = rectInt f L R e + rectInt g L R e := by
  unfold rectInt
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1,
    intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  ring

theorem rectInt_const_mul (c : ℂ) (f : ℂ → ℂ) (L R e : ℝ) :
    rectInt (fun z => c * f z) L R e = c * rectInt f L R e := by
  unfold rectInt
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem rectInt_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {L R e : ℝ}
    (hf : ∀ i ∈ s, SideInt (f i) L R e) :
    rectInt (fun z => ∑ i ∈ s, f i z) L R e = ∑ i ∈ s, rectInt (f i) L R e := by
  unfold rectInt
  rw [intervalIntegral.integral_finsetSum fun i hi => (hf i hi).1,
    intervalIntegral.integral_finsetSum fun i hi => (hf i hi).2.1,
    intervalIntegral.integral_finsetSum fun i hi => (hf i hi).2.2.1,
    intervalIntegral.integral_finsetSum fun i hi => (hf i hi).2.2.2,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.mul_sum]

/-- The integral is at most the length of the boundary times the supremum. -/
theorem norm_rectInt_le {f : ℂ → ℂ} {L R e C : ℝ} (hLR : L ≤ R) (he : 0 ≤ e)
    (h : ∀ z ∈ bdry L R e, ‖f z‖ ≤ C) : ‖rectInt f L R e‖ ≤ (2 * (R - L) + 4 * e) * C := by
  obtain ⟨h1, h2, h3, h4⟩ := sides_mem hLR he
  have he' : -e ≤ e := by linarith
  have b1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := L) (b := R)
    (f := fun x : ℝ => f (x + ((-e : ℝ) : ℂ) * Complex.I)) (C := C) fun x hx =>
      h _ (h1 x (by rw [Set.uIoc_of_le hLR] at hx; exact ⟨hx.1.le, hx.2⟩))
  have b2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := L) (b := R)
    (f := fun x : ℝ => f (x + (e : ℂ) * Complex.I)) (C := C) fun x hx =>
      h _ (h2 x (by rw [Set.uIoc_of_le hLR] at hx; exact ⟨hx.1.le, hx.2⟩))
  have b3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -e) (b := e)
    (f := fun y : ℝ => f (R + y * Complex.I)) (C := C) fun x hx =>
      h _ (h3 x (by rw [Set.uIoc_of_le he'] at hx; exact ⟨hx.1.le, hx.2⟩))
  have b4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -e) (b := e)
    (f := fun y : ℝ => f (L + y * Complex.I)) (C := C) fun x hx =>
      h _ (h4 x (by rw [Set.uIoc_of_le he'] at hx; exact ⟨hx.1.le, hx.2⟩))
  rw [abs_of_nonneg (sub_nonneg.2 hLR)] at b1 b2
  rw [abs_of_nonneg (by linarith : 0 ≤ e - -e)] at b3 b4
  unfold rectInt
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
  linarith

/-- Cauchy's formula for a point on the real axis. -/
theorem rectInt_cauchy {F : ℂ → ℂ} {L R e c : ℝ} (hc : c ∈ Set.Ioo L R) (he : 0 < e)
    (hF : DifferentiableOn ℂ F (rect L R e)) :
    rectInt (fun z => F z / (z - c)) L R e = 2 * Real.pi * Complex.I * F c := by
  have hLR := (hc.1.trans hc.2).le
  have hd := (Complex.differentiableOn_dslope (rect_mem_nhds hc he)).2 hF
  have hbd : ∀ z ∈ bdry L R e, z ≠ c := by
    rintro z ⟨-, hz⟩ rfl
    simp only [Complex.ofReal_im, Complex.ofReal_re] at hz
    rcases hz with h | h | h | h
    · linarith
    · linarith
    · exact absurd h hc.2.ne
    · exact absurd h hc.1.ne'
  have h1 : rectInt (fun z => F z / (z - c)) L R e =
      rectInt (fun z => dslope F c z + F c * (z - c)⁻¹) L R e := by
    refine rectInt_congr hLR he.le fun z hz => ?_
    have hz0 := sub_ne_zero.2 (hbd z hz)
    rw [dslope_of_ne _ (hbd z hz), slope_def_field]
    field_simp
    ring
  have hs : bdry L R e ⊆ rect L R e := fun z hz => hz.1
  rw [h1, rectInt_add (sideInt_of_continuousOn hLR he.le (hd.continuousOn.mono hs))
    (sideInt_of_continuousOn hLR he.le ?_), rectInt_eq_zero hLR he.le hd, rectInt_const_mul,
    rectInt_inv hc he]
  · ring
  · exact continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop)
      fun z hz => sub_ne_zero.2 (hbd z hz))

/-! ## The wave and the nodes -/

/-- The function `exp(i ξ π N (z + 1))`. For `N = n - 1` and `ξ = 1` it is `1` at the nodes. -/
def wv (N ξ : ℝ) (z : ℂ) : ℂ := Complex.exp (((Real.pi * N * ξ : ℝ) : ℂ) * (z + 1) * Complex.I)

theorem norm_wv (N ξ : ℝ) (z : ℂ) : ‖wv N ξ z‖ = Real.exp (-(Real.pi * N * ξ * z.im)) := by
  rw [wv, Complex.norm_exp]
  congr 1
  simp

theorem wv_add (N ξ ζ : ℝ) (z : ℂ) : wv N (ξ + ζ) z = wv N ξ z * wv N ζ z := by
  rw [wv, wv, wv, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem wv_zero (N : ℝ) (z : ℂ) : wv N 0 z = 1 := by simp [wv]

theorem differentiable_wv (N ξ : ℝ) : Differentiable ℂ (wv N ξ) := by
  unfold wv
  fun_prop

theorem continuous_wv (N ξ : ℝ) : Continuous (wv N ξ) := (differentiable_wv N ξ).continuous

theorem deriv_wv (N ξ : ℝ) (z : ℂ) :
    deriv (wv N ξ) z = ((Real.pi * N * ξ : ℝ) : ℂ) * Complex.I * wv N ξ z := by
  have h : HasDerivAt (wv N ξ) (Complex.exp (((Real.pi * N * ξ : ℝ) : ℂ) * (z + 1) * Complex.I) *
      (((Real.pi * N * ξ : ℝ) : ℂ) * 1 * Complex.I)) z :=
    ((((hasDerivAt_id z).add_const 1).const_mul _).mul_const _).cexp
  rw [h.deriv, wv]; ring

theorem wv_one_eq_one_iff {N : ℝ} (hN : 0 < N) {z : ℂ} :
    wv N 1 z = 1 ↔ ∃ k : ℤ, z = ((-1 + 2 * k / N : ℝ) : ℂ) := by
  rw [wv, Complex.exp_eq_one_iff]
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine exists_congr fun k => ?_
  constructor
  · intro h
    have h1 : ((Real.pi : ℂ) * Complex.I) * (N * (z + 1)) = (Real.pi * Complex.I) * (2 * k) := by
      push_cast at h
      linear_combination h
    have h2 := mul_left_cancel₀ (mul_ne_zero hpi Complex.I_ne_zero) h1
    push_cast
    field_simp
    linear_combination h2
  · rintro rfl
    push_cast
    field_simp
    ring

theorem wv_one_node {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : wv ((n : ℝ) - 1) 1 (equispaced n i : ℝ) = 1 := by
  have hN : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact (wv_one_eq_one_iff hN).2 ⟨((i : ℕ) : ℤ), by rw [equispaced]; push_cast; rfl⟩

theorem wv_nat_node {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (j : ℕ) :
    wv ((n : ℝ) - 1) j (equispaced n i : ℝ) = 1 := by
  induction j with
  | zero => rw [Nat.cast_zero, wv_zero]
  | succ j ih => rw [Nat.cast_succ, wv_add, ih, wv_one_node hn, one_mul]

/-- One node in one cell. -/
theorem rectInt_cell {n : ℕ} (hn : 2 ≤ n) (i : Fin n) {e : ℝ} (he : 0 < e) {Φ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) :
    rectInt (fun z => Φ z / (wv ((n : ℝ) - 1) 1 z - 1))
      (equispaced n i - 1 / ((n : ℝ) - 1)) (equispaced n i + 1 / ((n : ℝ) - 1)) e =
      2 / ((n : ℝ) - 1 : ℝ) * Φ (equispaced n i : ℝ) := by
  have hN : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set N := (n : ℝ) - 1 with hNdef
  set c := equispaced n i with hc
  have hcm : c ∈ Set.Ioo (c - 1 / N) (c + 1 / N) := by
    have : 0 < 1 / N := by positivity
    constructor <;> linarith
  set g := dslope (fun z => wv N 1 z - 1) (c : ℂ) with hg
  have hE : Differentiable ℂ fun z => wv N 1 z - 1 := (differentiable_wv N 1).sub_const 1
  have hgd : DifferentiableOn ℂ g (rect (c - 1 / N) (c + 1 / N) e) :=
    (Complex.differentiableOn_dslope (rect_mem_nhds hcm he)).2 hE.differentiableOn
  have hmul : ∀ z, wv N 1 z - 1 = (z - c) * g z := fun z => by
    have h := sub_smul_dslope (fun z => wv N 1 z - 1) (c : ℂ) z
    rw [wv_one_node hn i, sub_self, sub_zero] at h
    rw [hg, ← h, smul_eq_mul]
  have hgc : g c = ((Real.pi * N : ℝ) : ℂ) * Complex.I := by
    rw [hg, dslope_same, deriv_sub_const, deriv_wv, wv_one_node hn i]
    push_cast; ring
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hg0 : ∀ z ∈ rect (c - 1 / N) (c + 1 / N) e, g z ≠ 0 := by
    intro z hz h0
    by_cases hzc : z = c
    · rw [hzc, hgc] at h0
      push_cast at h0
      exact mul_ne_zero (mul_ne_zero hpi hN') Complex.I_ne_zero h0
    · have h1 : wv N 1 z = 1 := by
        rw [← sub_eq_zero, hmul, h0, mul_zero]
      obtain ⟨k, hk⟩ := (wv_one_eq_one_iff hN).1 h1
      have h2 := (mem_rect.1 hz).1
      rw [hk, Complex.ofReal_re, hc, equispaced, ← hNdef] at h2
      have h3 : (((i : ℕ) : ℤ) : ℝ) - 1 / 2 ≤ k := by
        have := h2.1
        rw [show -1 + 2 * ((i : ℕ) : ℝ) / N - 1 / N = -1 + (2 * ((i : ℕ) : ℝ) - 1) / N by ring,
          add_le_add_iff_left, div_le_div_iff_of_pos_right hN] at this
        push_cast; linarith
      have h4 : (k : ℝ) ≤ (((i : ℕ) : ℤ) : ℝ) + 1 / 2 := by
        have := h2.2
        rw [show -1 + 2 * ((i : ℕ) : ℝ) / N + 1 / N = -1 + (2 * ((i : ℕ) : ℝ) + 1) / N by ring,
          add_le_add_iff_left, div_le_div_iff_of_pos_right hN] at this
        push_cast; linarith
      have h5 : k = ((i : ℕ) : ℤ) := by
        have h6 : (k : ℝ) < ((((i : ℕ) : ℤ) + 1 : ℤ) : ℝ) := by push_cast at h4 ⊢; linarith
        have h7 : ((((i : ℕ) : ℤ) - 1 : ℤ) : ℝ) < k := by push_cast at h3 ⊢; linarith
        have h8 := Int.cast_lt.1 h6
        have h9 := Int.cast_lt.1 h7
        omega
      exact hzc (by rw [hk, h5, hc, equispaced, ← hNdef]; push_cast; rfl)
  have h1 : (fun z => Φ z / (wv N 1 z - 1)) = fun z => Φ z / g z / (z - c) := by
    funext z
    rw [hmul, div_div, mul_comm (g z)]
  have h2 := rectInt_cauchy (F := fun z => Φ z / g z) hcm he (hΦ.differentiableOn.div hgd hg0)
  rw [h1, h2, hgc]
  push_cast
  field_simp

/-- The residue formula for all nodes. -/
theorem rectInt_nodes {n : ℕ} (hn : 2 ≤ n) {e : ℝ} (he : 0 < e) {Φ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) :
    rectInt (fun z => Φ z / (wv ((n : ℝ) - 1) 1 z - 1))
      (-1 - 1 / ((n : ℝ) - 1)) (1 + 1 / ((n : ℝ) - 1)) e =
      2 / ((n : ℝ) - 1 : ℝ) * ∑ i, Φ (equispaced n i : ℝ) := by
  have hN : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set N := (n : ℝ) - 1 with hNdef
  set a : ℕ → ℝ := fun j => -1 - 1 / N + 2 * j / N with ha
  set f : ℂ → ℂ := fun z => Φ z / (wv N 1 z - 1) with hf
  have ha0 : a 0 = -1 - 1 / N := by simp [ha]
  have han : a n = 1 + 1 / N := by
    have : (n : ℝ) = N + 1 := by rw [hNdef]; ring
    simp only [ha]; rw [this]; field_simp; ring
  have hcont : ∀ t : ℝ, t ≠ 0 → Continuous fun x : ℝ => f (x + (t : ℂ) * Complex.I) :=
    fun t ht => by
      refine Continuous.div (hΦ.continuous.comp (by fun_prop))
        (((continuous_wv N 1).comp (by fun_prop)).sub continuous_const) fun x h0 => ?_
      obtain ⟨k, hk⟩ := (wv_one_eq_one_iff hN).1 (sub_eq_zero.1 h0)
      have := congrArg Complex.im hk
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
        Complex.I_im] at this
      exact ht (by linarith)
  have hcell : ∀ j : ℕ, ∀ hj : j < n, rectInt f (a j) (a (j + 1)) e =
      2 / (N : ℂ) * Φ (equispaced n ⟨j, hj⟩ : ℝ) := fun j hj => by
    rw [← rectInt_cell hn ⟨j, hj⟩ he hΦ]
    have e1 : a j = equispaced n ⟨j, hj⟩ - 1 / N := by simp only [ha, equispaced]; ring
    have e2 : a (j + 1) = equispaced n ⟨j, hj⟩ + 1 / N := by simp only [ha, equispaced]; push_cast; ring
    rw [e1, e2]
  have hsum : ∑ j ∈ Finset.range n, rectInt f (a j) (a (j + 1)) e = rectInt f (a 0) (a n) e := by
    unfold rectInt
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      intervalIntegral.sum_integral_adjacent_intervals fun j _ =>
        (hcont _ (neg_ne_zero.2 he.ne')).intervalIntegrable _ _,
      intervalIntegral.sum_integral_adjacent_intervals fun j _ =>
        (hcont _ he.ne').intervalIntegrable _ _]
    have := Finset.sum_range_sub
      (fun j => Complex.I * ∫ y : ℝ in (-e)..e, f ((a j : ℝ) + y * Complex.I)) n
    rw [Finset.sum_sub_distrib] at this
    linear_combination this
  rw [← ha0, ← han, ← hsum, Finset.sum_range, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => hcell j j.2

end ExponentialWindow
