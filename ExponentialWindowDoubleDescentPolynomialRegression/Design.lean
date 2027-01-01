/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Orthonormal
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Linear algebra of the regression

The coefficient norm of `∑_{k<p} c_k φ_k` is its norm in `L²(w)`, so at distinct nodes the design
matrix has full rank and the fit is described by polynomials alone. These are the facts behind (3.2)
of the written proof.
Adapted from the Lean package of our earlier result on equispaced nodes.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-! ## Polynomials and coefficient vectors -/

/-- The polynomial `∑_{k<p} c_k φ_k` as a linear function of the coefficients. -/
def comb (φ : ℕ → ℝ[X]) (p : ℕ) : (Fin p → ℝ) →ₗ[ℝ] ℝ[X] where
  toFun c := ∑ k : Fin p, C (c k) * φ k
  map_add' c d := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a c := by simp [Finset.smul_sum, smul_eq_C_mul, mul_assoc]

theorem comb_apply (φ : ℕ → ℝ[X]) (p : ℕ) (c : Fin p → ℝ) :
    comb φ p c = ∑ k : Fin p, C (c k) * φ k := rfl

/-- The squared norm `∫_{-1}^{1} q² w dx`. -/
def normSq (w : ℝ → ℝ) (q : ℝ[X]) : ℝ := ∫ x in (-1 : ℝ)..1, q.eval x ^ 2 * w x

theorem normSq_eq_form {w : ℝ → ℝ} (hw : IsWeight w) (q : ℝ[X]) :
    normSq w q = form w hw q q := by
  simp only [normSq, form_apply, eval_mul, sq]

section
variable {w : ℝ → ℝ} (hw : IsWeight w) {φ : ℕ → ℝ[X]} (hφ : IsOrthonormal w φ)
include hw hφ

theorem form_phi (j k : ℕ) : form w hw (φ j) (φ k) = if j = k then 1 else 0 := by
  rw [← hφ.2 j k, form_apply]
  simp only [eval_mul]

theorem form_comb {p : ℕ} (c d : Fin p → ℝ) :
    form w hw (comb φ p c) (comb φ p d) = ∑ k, c k * d k := by
  simp only [comb_apply, ← smul_eq_C_mul, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, form_phi hw hφ, smul_eq_mul, Fin.val_inj]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

theorem normSq_comb {p : ℕ} (c : Fin p → ℝ) : normSq w (comb φ p c) = ∑ k, c k ^ 2 := by
  rw [normSq_eq_form hw, form_comb hw hφ]
  simp only [sq]

theorem comb_injective (p : ℕ) : Function.Injective (comb φ p) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  have h := normSq_comb hw hφ c
  rw [hc] at h
  have h0 : ∑ k, c k ^ 2 = 0 := by rw [← h]; simp [normSq]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h0
  ext k
  simpa using h0 k (Finset.mem_univ k)

omit hw in
theorem degree_comb_lt {p : ℕ} (c : Fin p → ℝ) : (comb φ p c).degree < p := by
  rw [comb_apply, ← mem_degreeLT]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (mem_degreeLT.2 ?_)
  rw [hφ.1 k]
  exact_mod_cast k.2

theorem exists_comb {p : ℕ} {q : ℝ[X]} (hq : q.degree < p) : ∃ c, comb φ p c = q := by
  let L : (Fin p → ℝ) →ₗ[ℝ] degreeLT ℝ p :=
    (comb φ p).codRestrict _ fun c => mem_degreeLT.2 (degree_comb_lt hφ c)
  have hinj : Function.Injective L := fun c d h =>
    comb_injective hw hφ p (congrArg Subtype.val h)
  have : FiniteDimensional ℝ (degreeLT ℝ p) := Module.Finite.equiv (degreeLTEquiv ℝ p).symm
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (LinearEquiv.finrank_eq (degreeLTEquiv ℝ p)).symm).1 hinj
  obtain ⟨c, hc⟩ := hs ⟨q, mem_degreeLT.2 hq⟩
  exact ⟨c, congrArg Subtype.val hc⟩

end

theorem eval_comb (φ : ℕ → ℝ[X]) {n : ℕ} (x : Fin n → ℝ) (p : ℕ)
    (c : Fin p → ℝ) (i : Fin n) :
    (comb φ p c).eval (x i) = (design φ x p *ᵥ c) i := by
  simp only [comb_apply, eval_finsetSum, eval_mul, eval_C, mulVec, dotProduct, design, of_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-! ## The nodes -/

/-- A polynomial with at most as many coefficients as nodes that vanishes at all nodes is `0`. -/
theorem eq_zero_of_nodes {n p : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (hpn : p ≤ n) {q : ℝ[X]} (hq : q.degree < p)
    (h : ∀ i, q.eval (x i) = 0) : q = 0 := by
  refine eq_zero_of_degree_lt_of_eval_finset_eq_zero (Finset.univ.image x) ?_ ?_
  · rw [Finset.card_image_of_injective _ hx, Finset.card_fin]
    exact hq.trans_le (by exact_mod_cast hpn)
  · simpa using h

/-- Arbitrary values at the nodes are taken by a polynomial of degree less than `n`. -/
theorem exists_interp {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (y : Fin n → ℝ) :
    ∃ q : ℝ[X], q.degree < n ∧ ∀ i, q.eval (x i) = y i := by
  have hi : Set.InjOn x (Finset.univ : Finset (Fin n)) := hx.injOn
  refine ⟨Lagrange.interpolate Finset.univ x y, ?_, fun i => ?_⟩
  · simpa using Lagrange.degree_interpolate_lt y hi
  · exact Lagrange.eval_interpolate_at_node y hi (Finset.mem_univ i)

/-! ## The pseudoinverse -/

section
variable {w : ℝ → ℝ} (hw : IsWeight w) {φ : ℕ → ℝ[X]} (hφ : IsOrthonormal w φ)
include hw hφ

theorem design_mulVec_injective {n p : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (hpn : p ≤ n) :
    Function.Injective (design φ x p).mulVec := by
  refine (injective_iff_map_eq_zero (design φ x p).mulVecLin).2 fun c hc => ?_
  refine comb_injective hw hφ p ?_
  rw [map_zero]
  refine eq_zero_of_nodes hx hpn (degree_comb_lt hφ c) fun i => ?_
  rw [eval_comb]
  exact congrFun hc i

theorem design_transpose_mulVec_injective {n p : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (hnp : n ≤ p) :
    Function.Injective (design φ x p)ᵀ.mulVec := by
  refine (injective_iff_map_eq_zero (design φ x p)ᵀ.mulVecLin).2 fun y hy => ?_
  obtain ⟨q, hq, hqy⟩ := exists_interp hx y
  obtain ⟨c, hc⟩ := exists_comb hw hφ (p := p) (hq.trans_le (by exact_mod_cast hnp))
  have h1 : design φ x p *ᵥ c = y := by
    ext i
    rw [← eval_comb, hc, hqy]
  have h2 : y ⬝ᵥ y = 0 := by
    have hy' : (design φ x p)ᵀ *ᵥ y = 0 := hy
    nth_rw 2 [← h1]
    rw [dotProduct_mulVec, ← mulVec_transpose, hy', zero_dotProduct]
  exact dotProduct_self_eq_zero.1 h2

theorem pinv_mul_design {n p : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (hpn : p ≤ n) :
    pinv (design φ x p) * design φ x p = 1 := by
  set A := design φ x p with hA
  have hinj : Function.Injective (Aᵀ * A).mulVec := by
    refine (injective_iff_map_eq_zero (Aᵀ * A).mulVecLin).2 fun c hc => ?_
    have hc' : (Aᵀ * A) *ᵥ c = 0 := hc
    have h2 : (A *ᵥ c) ⬝ᵥ (A *ᵥ c) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hc', zero_dotProduct]
    refine design_mulVec_injective hw hφ hx hpn ?_
    rw [mulVec_zero]
    exact dotProduct_self_eq_zero.1 h2
  have hu := (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 hinj)
  rw [pinv, ite_eq_left hpn, Matrix.mul_assoc, nonsing_inv_mul _ hu]

theorem design_mul_pinv {n p : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (hnp : n ≤ p) :
    design φ x p * pinv (design φ x p) = 1 := by
  rcases hnp.eq_or_lt with h | h
  · subst h
    exact mul_eq_one_comm.1 (pinv_mul_design hw hφ hx le_rfl)
  set A := design φ x p with hA
  have hinj : Function.Injective (A * Aᵀ).mulVec := by
    refine (injective_iff_map_eq_zero (A * Aᵀ).mulVecLin).2 fun c hc => ?_
    have hc' : (A * Aᵀ) *ᵥ c = 0 := hc
    have h2 : (Aᵀ *ᵥ c) ⬝ᵥ (Aᵀ *ᵥ c) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec, hc',
        zero_dotProduct]
    refine design_transpose_mulVec_injective hw hφ hx hnp ?_
    rw [mulVec_zero]
    exact dotProduct_self_eq_zero.1 h2
  have hu := (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 hinj)
  rw [pinv, ite_eq_right (not_le.2 h), ← Matrix.mul_assoc, mul_nonsing_inv _ hu]

omit hw hφ in
theorem isSymm_mul_pinv {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) : (A * pinv A)ᵀ = A * pinv A := by
  unfold pinv
  split_ifs
  · simp only [transpose_mul, transpose_nonsing_inv, transpose_transpose, Matrix.mul_assoc]
  · simp only [transpose_mul, transpose_nonsing_inv, transpose_transpose]
    rw [← Matrix.mul_assoc]
    by_cases hu : IsUnit (A * Aᵀ).det
    · rw [mul_nonsing_inv _ hu, Matrix.mul_assoc, nonsing_inv_mul _ hu]
    · rw [nonsing_inv_apply_not_isUnit _ hu]; simp

omit hw hφ in
theorem isSymm_pinv_mul {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) : (pinv A * A)ᵀ = pinv A * A := by
  unfold pinv
  split_ifs
  · simp only [transpose_mul, transpose_nonsing_inv, transpose_transpose]
    rw [Matrix.mul_assoc]
    by_cases hu : IsUnit (Aᵀ * A).det
    · rw [← Matrix.mul_assoc, mul_nonsing_inv _ hu, nonsing_inv_mul _ hu]
    · rw [nonsing_inv_apply_not_isUnit _ hu]; simp
  · simp only [transpose_mul, transpose_nonsing_inv, transpose_transpose, Matrix.mul_assoc]

theorem pinv_penrose (n p : ℕ) (x : Fin n → ℝ) (hx : Function.Injective x) :
    (design φ x p * pinv (design φ x p) * design φ x p = design φ x p ∧
        pinv (design φ x p) * design φ x p * pinv (design φ x p) = pinv (design φ x p) ∧
        (design φ x p * pinv (design φ x p))ᵀ = design φ x p * pinv (design φ x p) ∧
        (pinv (design φ x p) * design φ x p)ᵀ = pinv (design φ x p) * design φ x p) ∧
      ∀ G : Matrix (Fin p) (Fin n) ℝ, design φ x p * G * design φ x p = design φ x p →
        G * design φ x p * G = G → (design φ x p * G)ᵀ = design φ x p * G →
        (G * design φ x p)ᵀ = G * design φ x p → G = pinv (design φ x p) := by
  set A := design φ x p with hA
  have h1 : A * pinv A * A = A := by
    rcases le_total p n with h | h
    · rw [Matrix.mul_assoc, pinv_mul_design hw hφ hx h, Matrix.mul_one]
    · rw [design_mul_pinv hw hφ hx h, Matrix.one_mul]
  have h2 : pinv A * A * pinv A = pinv A := by
    rcases le_total p n with h | h
    · rw [pinv_mul_design hw hφ hx h, Matrix.one_mul]
    · rw [Matrix.mul_assoc, design_mul_pinv hw hφ hx h, Matrix.mul_one]
  have h3 := isSymm_mul_pinv A
  have h4 := isSymm_pinv_mul A
  refine ⟨⟨h1, h2, h3, h4⟩, fun G g1 g2 g3 g4 => ?_⟩
  set H := pinv A
  have e1 : A * G = A * H := by
    calc A * G = (A * G)ᵀ := g3.symm
      _ = (A * H * (A * G))ᵀ := by rw [← Matrix.mul_assoc, h1]
      _ = (A * G)ᵀ * (A * H)ᵀ := transpose_mul _ _
      _ = A * G * (A * H) := by rw [g3, h3]
      _ = A * H := by rw [← Matrix.mul_assoc, g1]
  have e2 : G * A = H * A := by
    calc G * A = (G * A)ᵀ := g4.symm
      _ = (G * A * (H * A))ᵀ := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, h1]
      _ = (H * A)ᵀ * (G * A)ᵀ := transpose_mul _ _
      _ = H * A * (G * A) := by rw [g4, h4]
      _ = H * A := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, g1]
  calc G = G * A * G := g2.symm
    _ = H * A * H := by rw [e2, Matrix.mul_assoc, e1, ← Matrix.mul_assoc]
    _ = H := h2

end

end ExponentialWindow
