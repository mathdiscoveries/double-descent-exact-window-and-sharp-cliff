/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Localize
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# The eigenvectors of `A Aᵀ` and the interpolants

For `p ≥ n` and distinct nodes the matrix `(A⁺)ᵀ A⁺` is the inverse of `H = A Aᵀ`. In an orthonormal basis `v_k` of eigenvectors of `H`
with the eigenvalues `λ_k > 0` the squared norm of the fit to `y` is `∑ (v_k · y)²/λ_k`, and the variance is
`∑ 1/λ_k`. This replaces the spectral projection of the written section 6.4: the terms with large `λ_k` form a
quadratic form that `form_le_limit` bounds, and the terms with small `λ_k` are bounded by the interpolants of the
nodes on which these eigenvectors have half of their mass.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

/-- An orthonormal basis of eigenvectors of a real symmetric matrix, in coordinates. -/
theorem exists_eigen {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (hH : Hᵀ = H) : ∃ (l : Fin n → ℝ) (V : Matrix (Fin n) (Fin n) ℝ),
    V * Vᵀ = 1 ∧ Vᵀ * V = 1 ∧ H * V = V * Matrix.diagonal l := by
  have hh : H.IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hH]
  set V : Matrix (Fin n) (Fin n) ℝ := (hh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hV
  have h1 : V * Vᵀ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.1 hh.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have h2 : Vᵀ * V = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.1 hh.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  refine ⟨hh.eigenvalues, V, h1, h2, ?_⟩
  ext i j
  have h3 := congrFun (hh.mulVec_eigenvectorBasis j) i
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h3
  rw [hV]
  simp only [hh.eigenvectorUnitary_apply]
  rw [h3]
  ring

theorem gram_mul_pinv {n p : ℕ} {A : Matrix (Fin n) (Fin p) ℝ} (h : A * pinv A = 1) : A * Aᵀ * ((pinv A)ᵀ * pinv A) = 1 := by
  have h1 := isSymm_pinv_mul A
  rw [Matrix.transpose_mul] at h1
  calc A * Aᵀ * ((pinv A)ᵀ * pinv A) = A * (Aᵀ * (pinv A)ᵀ) * pinv A := by simp only [Matrix.mul_assoc]
    _ = A * (pinv A * A) * pinv A := by rw [h1]
    _ = (A * pinv A) * (A * pinv A) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h, Matrix.mul_one]

variable {w : ℝ → ℝ} (hw : IsWeight w) {φ : ℕ → ℝ[X]} (hφ : IsOrthonormal w φ)

/-- The data of the spectral decomposition: `l k` are the eigenvalues of `A Aᵀ` and `V i k` the entries of its
eigenvectors. -/
structure IsSpectral (φ : ℕ → ℝ[X]) {n : ℕ} (x : Fin n → ℝ) (p : ℕ) (l : Fin n → ℝ) (V : Matrix (Fin n) (Fin n) ℝ) : Prop where
  right : V * Vᵀ = 1
  left : Vᵀ * V = 1
  eigen : design φ x p * (design φ x p)ᵀ * V = V * Matrix.diagonal l

theorem exists_spectral (φ : ℕ → ℝ[X]) {n : ℕ} (x : Fin n → ℝ) (p : ℕ) : ∃ l V, IsSpectral φ x p l V := by
  obtain ⟨l, V, h1, h2, h3⟩ := exists_eigen (design φ x p * (design φ x p)ᵀ) (by rw [Matrix.transpose_mul, Matrix.transpose_transpose])
  exact ⟨l, V, h1, h2, h3⟩

theorem qf_eq_dot (φ : ℕ → ℝ[X]) {n : ℕ} (x : Fin n → ℝ) (p : ℕ) (c : Fin n → ℝ) :
    qf φ x p c = c ⬝ᵥ ((design φ x p * (design φ x p)ᵀ) *ᵥ c) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, qf, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sq, Matrix.mulVec, dotProduct]
  have : ∑ i, c i * (φ k).eval (x i) = ∑ i, (design φ x p)ᵀ k i * c i :=
    Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_apply, design, Matrix.of_apply, mul_comm]
  rw [this]

theorem IsSpectral.qf_col {φ : ℕ → ℝ[X]} {n : ℕ} {x : Fin n → ℝ} {p : ℕ} {l : Fin n → ℝ} {V : Matrix (Fin n) (Fin n) ℝ} (h : IsSpectral φ x p l V) (k : Fin n) :
    qf φ x p (fun i => V i k) = l k ∧ ∑ i, V i k ^ 2 = 1 := by
  have h1 : ∑ i, V i k ^ 2 = 1 := by
    have := congrFun (congrFun h.left k) k
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_apply, sq]
  refine ⟨?_, h1⟩
  have h2 : (design φ x p * (design φ x p)ᵀ) *ᵥ (fun i => V i k) = fun i => l k * V i k := by
    ext i
    have := congrFun (congrFun h.eigen i) k
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at this
    rw [Matrix.mulVec, dotProduct, this, mul_comm]
  rw [qf_eq_dot, h2, dotProduct]
  calc ∑ i, V i k * (l k * V i k) = l k * ∑ i, V i k ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = l k := by rw [h1, mul_one]

theorem IsSpectral.sum_sq {φ : ℕ → ℝ[X]} {n : ℕ} {x : Fin n → ℝ} {p : ℕ} {l : Fin n → ℝ} {V : Matrix (Fin n) (Fin n) ℝ} (h : IsSpectral φ x p l V)
    (y : Fin n → ℝ) : ∑ k, (∑ i, V i k * y i) ^ 2 = ∑ i, y i ^ 2 := by
  have h1 : (Vᵀ *ᵥ y) ⬝ᵥ (Vᵀ *ᵥ y) = y ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, h.right, Matrix.one_mulVec]
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply] at h1
  simp only [sq]
  exact h1

include hw hφ

theorem IsSpectral.normSq_fit {n : ℕ} {x : Fin n → ℝ} {p : ℕ} (hx : Function.Injective x) (hnp : n ≤ p) {l : Fin n → ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSpectral φ x p l V) : (∀ k, 0 < l k) ∧ ∀ y : Fin n → ℝ, normSq w (fit φ x p y) = ∑ k, (∑ i, V i k * y i) ^ 2 / l k := by
  set A := design φ x p with hA
  set G := (pinv A)ᵀ * pinv A with hG
  have hAG : A * Aᵀ * G = 1 := gram_mul_pinv (design_mul_pinv hw hφ hx hnp)
  -- the diagonal form of the inverse
  have h1 : Matrix.diagonal l * (Vᵀ * G * V) = 1 := by
    have h2 : V * Matrix.diagonal l = A * Aᵀ * V := h.eigen.symm
    calc Matrix.diagonal l * (Vᵀ * G * V) = (Vᵀ * V) * Matrix.diagonal l * (Vᵀ * G * V) := by rw [h.left, Matrix.one_mul]
      _ = Vᵀ * (V * Matrix.diagonal l) * (Vᵀ * G * V) := by simp only [Matrix.mul_assoc]
      _ = Vᵀ * (A * Aᵀ) * (V * Vᵀ) * G * V := by rw [h2]; simp only [Matrix.mul_assoc]
      _ = Vᵀ * (A * Aᵀ * G) * V := by rw [h.right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hAG, Matrix.mul_one, h.left]
  have h0 : ∀ k, l k ≠ 0 := fun k h0 => by
    have := congrFun (congrFun h1 k) k
    rw [Matrix.diagonal_mul, h0, zero_mul, Matrix.one_apply_eq] at this
    exact zero_ne_one this
  have hpos : ∀ k, 0 < l k := fun k => lt_of_le_of_ne (by rw [← (h.qf_col k).1]; exact qf_nonneg _ _ _ _) (h0 k).symm
  have h3 : Vᵀ * G * V = Matrix.diagonal fun k => 1 / l k := by
    ext i j
    have := congrFun (congrFun h1 i) j
    rw [Matrix.diagonal_mul] at this
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq] at this
      rw [Matrix.diagonal_apply_eq, eq_div_iff (h0 i), mul_comm]; exact this
    · rw [Matrix.one_apply_ne hij] at this
      rw [Matrix.diagonal_apply_ne _ hij]
      exact (mul_eq_zero.1 this).resolve_left (h0 i)
  refine ⟨hpos, fun y => ?_⟩
  have h4 : normSq w (fit φ x p y) = y ⬝ᵥ (G *ᵥ y) := by
    rw [fit_eq_comb, normSq_comb hw hφ, hG, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct]
    exact Finset.sum_congr rfl fun k _ => sq _
  have h5 : G = V * (Vᵀ * G * V) * Vᵀ := by
    calc G = (V * Vᵀ) * G * (V * Vᵀ) := by rw [h.right, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [h4, h5, h3, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  field_simp

/-- The variance is at most the part of the large eigenvalues plus twice the sum of the squared norms of the interpolants of the
central nodes, if every vector with a small quadratic form has half of its mass on these nodes. -/
theorem IsSpectral.variance_le {n : ℕ} {x : Fin n → ℝ} {p : ℕ} (hx : Function.Injective x) (hnp : n ≤ p) {l : Fin n → ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSpectral φ x p l V) {b : ℝ} (S : Finset (Fin n))
    (hS : ∀ c : Fin n → ℝ, qf φ x p c ≤ b * ∑ i, c i ^ 2 → ∑ i, c i ^ 2 ≤ 2 * ∑ i ∈ S, c i ^ 2) :
    variance φ x p ≤ ∑ i, ∑ k ∈ Finset.univ.filter (fun k => b < l k), (∑ j, V j k * (Pi.single i 1 : Fin n → ℝ) j) ^ 2 / l k +
      2 * ∑ i ∈ S, normSq w (fit φ x p (Pi.single i 1)) := by
  obtain ⟨hpos, hns⟩ := h.normSq_fit hw hφ hx hnp
  have hsing : ∀ i k, ∑ j, V j k * (Pi.single i 1 : Fin n → ℝ) j = V i k := fun i k => by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero]) (fun h => absurd (Finset.mem_univ i) h),
      Pi.single_eq_same, mul_one]
  rw [variance_eq_sum hw hφ]
  simp only [hns, hsing]
  have h1 : ∑ i, ∑ k, V i k ^ 2 / l k = ∑ i, ∑ k ∈ Finset.univ.filter (fun k => b < l k), V i k ^ 2 / l k +
      ∑ k ∈ Finset.univ.filter (fun k => ¬b < l k), ∑ i, V i k ^ 2 / l k := by
    rw [Finset.sum_comm (s := Finset.univ.filter fun k => ¬b < l k), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [h1]
  refine add_le_add le_rfl ?_
  calc ∑ k ∈ Finset.univ.filter (fun k => ¬b < l k), ∑ i, V i k ^ 2 / l k
      ≤ ∑ k ∈ Finset.univ.filter (fun k => ¬b < l k), 2 * ∑ i ∈ S, V i k ^ 2 / l k := Finset.sum_le_sum fun k hk => by
        have h2 := not_lt.1 (Finset.mem_filter.1 hk).2
        obtain ⟨h3, h4⟩ := h.qf_col k
        have h5 := hS (fun i => V i k) (by rw [h3, h4, mul_one]; exact h2)
        rw [← Finset.sum_div, ← Finset.sum_div, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right h5 (hpos k).le
    _ ≤ ∑ k, 2 * ∑ i ∈ S, V i k ^ 2 / l k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ =>
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hpos k).le)
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]

/-- The part of the large eigenvalues is a quadratic form that is at most the squared norm of the fit, and at most `1/b` times
the squared length of the data. -/
theorem IsSpectral.large_le {n : ℕ} {x : Fin n → ℝ} {p : ℕ} (hx : Function.Injective x) (hnp : n ≤ p) {l : Fin n → ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSpectral φ x p l V) {b : ℝ} (hb : 0 < b) (y : Fin n → ℝ) :
    ∑ k ∈ Finset.univ.filter (fun k => b < l k), (∑ j, V j k * y j) ^ 2 / l k ≤ normSq w (fit φ x p y) ∧
      ∑ k ∈ Finset.univ.filter (fun k => b < l k), (∑ j, V j k * y j) ^ 2 / l k ≤ 1 / b * ∑ i, y i ^ 2 := by
  obtain ⟨hpos, hns⟩ := h.normSq_fit hw hφ hx hnp
  constructor
  · rw [hns]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => div_nonneg (sq_nonneg _) (hpos k).le
  · rw [← h.sum_sq y, Finset.mul_sum]
    refine (Finset.sum_le_sum fun k hk => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => by positivity)
    have := (Finset.mem_filter.1 hk).2
    rw [div_eq_inv_mul, one_div]
    gcongr

end

end ExponentialWindow
