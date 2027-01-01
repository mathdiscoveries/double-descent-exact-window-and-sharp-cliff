/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Stability
public import ExponentialWindowDoubleDescentPolynomialRegression.UpperFrame

/-!
# Localisation of the quadratic form by polynomial factors

`qf φ x p c = |Aᵀ c|²` for the design matrix `A` with `p` columns. Lemma 11 of the written proof: if the squares
of polynomials `χ_j` have the sum at most `C₀` on `[-1, 1]`, then the forms with `p - deg χ_j` columns at the
vectors `χ_j c` have together at most `C₀` times the form with `p` columns at `c`. For the Chebyshev basis,
with lower bounds for the vectors supported in windows, this bounds the part of `c` that the windows cover (`mass_le`).
The form of the Chebyshev basis is at most a constant times the form of a Jacobi weight
with exponents at least `-1/2` (`exists_qf_cheb_le`).
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

def qf (φ : ℕ → ℝ[X]) {n : ℕ} (x : Fin n → ℝ) (p : ℕ) (c : Fin n → ℝ) : ℝ :=
  ∑ k : Fin p, (∑ i, c i * (φ k).eval (x i)) ^ 2

theorem qf_nonneg (φ : ℕ → ℝ[X]) {n : ℕ} (x : Fin n → ℝ) (p : ℕ) (c : Fin n → ℝ) : 0 ≤ qf φ x p c :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem qf_add_le (φ : ℕ → ℝ[X]) {n : ℕ} (x : Fin n → ℝ) (p : ℕ) (c d : Fin n → ℝ) :
    qf φ x p (fun i => c i - d i) ≤ 2 * qf φ x p c + 2 * qf φ x p d := by
  rw [qf, qf, qf, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h : ∑ i, (c i - d i) * (φ k).eval (x i) = ∑ i, c i * (φ k).eval (x i) - ∑ i, d i * (φ k).eval (x i) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  nlinarith [sq_nonneg (∑ i, c i * (φ k).eval (x i) + ∑ i, d i * (φ k).eval (x i))]

section

variable {w : ℝ → ℝ} (hw : IsWeight w) {φ : ℕ → ℝ[X]} (hφ : IsOrthonormal w φ)
include hw hφ

theorem normSq_nonneg_all (q : ℝ[X]) : 0 ≤ normSq w q :=
  normSq_nonneg_of_comb hw hφ (p := q.natDegree + 1)
    (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _))

theorem form_kerSum {n : ℕ} (x : Fin n → ℝ) (p : ℕ) (c : Fin n → ℝ) {u : ℝ[X]} (hu : u.degree < p) :
    form w hw (comb φ p fun k => ∑ i, c i * (φ k).eval (x i)) u = ∑ i, c i * u.eval (x i) := by
  obtain ⟨d, rfl⟩ := exists_comb hw hφ hu
  rw [form_comb hw hφ]
  simp only [comb_apply, eval_finsetSum, eval_mul, eval_C, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem form_bessel (G : ℝ[X]) (p : ℕ) : ∑ k : Fin p, form w hw G (φ k) ^ 2 ≤ normSq w G := by
  have h1 := normSq_nonneg_all hw hφ (G - comb φ p fun k => form w hw G (φ k))
  rw [normSq_sub hw, normSq_comb hw hφ] at h1
  have h2 : form w hw G (comb φ p fun k => form w hw G (φ k)) = ∑ k : Fin p, form w hw G (φ k) ^ 2 := by
    rw [comb_apply]
    simp only [← smul_eq_C_mul, map_sum, map_smul, smul_eq_mul, sq]
  rw [h2] at h1
  linarith

/-- Lemma 11 of the written proof: polynomial cut-offs split the quadratic form of `A Aᵀ`. -/
theorem sum_cut_le (hw0 : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w y) {ι : Type*} (W : Finset ι) (χ : ι → ℝ[X]) (p' : ι → ℕ) {p : ℕ}
    (h : ∀ j ∈ W, (χ j).natDegree + p' j ≤ p) {C₀ : ℝ} (hC : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, ∑ j ∈ W, (χ j).eval y ^ 2 ≤ C₀)
    {n : ℕ} (x : Fin n → ℝ) (c : Fin n → ℝ) :
    ∑ j ∈ W, qf φ x (p' j) (fun i => (χ j).eval (x i) * c i) ≤ C₀ * qf φ x p c := by
  set g : ℝ[X] := comb φ p fun k => ∑ i, c i * (φ k).eval (x i) with hg
  have hint : ∀ q : ℝ[X], IntervalIntegrable (fun y => q.eval y ^ 2 * w y) volume (-1) 1 := fun q =>
    hw.integrable.continuousOn_mul (by fun_prop)
  have h1 : ∀ j ∈ W, qf φ x (p' j) (fun i => (χ j).eval (x i) * c i) ≤ normSq w (χ j * g) := fun j hj => by
    refine le_trans (le_of_eq ?_) (form_bessel hw hφ (χ j * g) (p' j))
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 : form w hw (χ j * g) (φ k) = form w hw g (χ j * φ k) := by
      rw [form_apply, form_apply]
      congr 1
      ext y
      simp only [eval_mul]
      ring
    have h3 : (χ j * φ k).degree < p := by
      refine (degree_mul_le _ _).trans_lt ?_
      rw [hφ.1 k]
      calc (χ j).degree + ((k : ℕ) : WithBot ℕ) ≤ ((χ j).natDegree : WithBot ℕ) + ((k : ℕ) : WithBot ℕ) := by
            gcongr; exact degree_le_natDegree
        _ < p := by exact_mod_cast (by have := h j hj; have := k.2; omega : (χ j).natDegree + k < p)
    rw [h2, hg, form_kerSum hw hφ x p c h3]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_mul]; ring
  refine (Finset.sum_le_sum h1).trans ?_
  have h4 : qf φ x p c = normSq w g := by rw [hg, normSq_comb hw hφ, qf]
  rw [h4, normSq, ← intervalIntegral.integral_const_mul]
  simp only [normSq]
  rw [← intervalIntegral.integral_finsetSum fun j _ => hint _]
  refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) ?_ ((hint g).const_mul C₀) fun y hy => ?_
  · have := IntervalIntegrable.sum W fun j (_ : j ∈ W) => hint (χ j * g)
    simpa [Finset.sum_fn] using this
  · have h5 : ∑ j ∈ W, (χ j * g).eval y ^ 2 * w y = (∑ j ∈ W, (χ j).eval y ^ 2) * (g.eval y ^ 2 * w y) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [eval_mul]; ring
    rw [h5]
    exact mul_le_mul_of_nonneg_right (hC y hy) (mul_nonneg (sq_nonneg _) (hw0 y hy))

end

/-- The part of `c` in the windows is bounded by the form at `c` and a small multiple of `|c|²`. -/
theorem mass_le {ι : Type*} (W : Finset ι) (χ : ι → ℝ[X]) (p' : ι → ℕ) {p n : ℕ} (x : Fin n → ℝ) (I : ι → Finset (Fin n))
    (T : Finset (Fin n)) {c₁ U C₀ c₂ η : ℝ} (hc₁ : 0 ≤ c₁) (hU : 0 ≤ U)
    (hlow : ∀ j ∈ W, ∀ v : Fin n → ℝ, (∀ i ∉ I j, v i = 0) → c₁ * ∑ i, v i ^ 2 ≤ qf chebOrth x (p' j) v)
    (hup : ∀ j ∈ W, ∀ v : Fin n → ℝ, qf chebOrth x (p' j) v ≤ U * ∑ i, v i ^ 2)
    (hsum : ∀ c : Fin n → ℝ, ∑ j ∈ W, qf chebOrth x (p' j) (fun i => (χ j).eval (x i) * c i) ≤ C₀ * qf chebOrth x p c)
    (hT : ∀ i ∈ T, c₂ ≤ ∑ j ∈ W, (χ j).eval (x i) ^ 2) (hout : ∀ i, ∑ j ∈ W.filter (fun j => i ∉ I j), (χ j).eval (x i) ^ 2 ≤ η)
    (c : Fin n → ℝ) :
    c₁ * c₂ * ∑ i ∈ T, c i ^ 2 ≤ 2 * C₀ * qf chebOrth x p c + (2 * U + c₁) * η * ∑ i, c i ^ 2 := by
  classical
  set v : ι → Fin n → ℝ := fun j i => (χ j).eval (x i) * c i with hv
  set vi : ι → Fin n → ℝ := fun j i => if i ∈ I j then v j i else 0 with hvi
  set vo : ι → Fin n → ℝ := fun j i => if i ∈ I j then 0 else v j i with hvo
  have h1 : ∀ j ∈ W, c₁ * ∑ i, vi j i ^ 2 ≤ 2 * qf chebOrth x (p' j) (v j) + 2 * (U * ∑ i, vo j i ^ 2) := fun j hj => by
    have h2 := hlow j hj (vi j) fun i hi => ite_eq_right hi
    have h3 := qf_add_le chebOrth x (p' j) (v j) (vo j)
    have h4 : (fun i => v j i - vo j i) = vi j := by
      ext i
      simp only [hvi, hvo]
      split_ifs <;> ring
    rw [h4] at h3
    linarith [hup j hj (vo j)]
  have h5 : ∀ i, ∑ j ∈ W, vo j i ^ 2 ≤ η * c i ^ 2 := fun i => by
    have h6 : ∑ j ∈ W, vo j i ^ 2 = (∑ j ∈ W.filter (fun j => i ∉ I j), (χ j).eval (x i) ^ 2) * c i ^ 2 := by
      rw [Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hvo, hv]
      by_cases h : i ∈ I j <;> simp [h, mul_pow]
    rw [h6]
    exact mul_le_mul_of_nonneg_right (hout i) (sq_nonneg _)
  have h7 : ∀ i, ∑ j ∈ W, vi j i ^ 2 = (∑ j ∈ W, (χ j).eval (x i) ^ 2) * c i ^ 2 - ∑ j ∈ W, vo j i ^ 2 := fun i => by
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hvi, hvo, hv]
    split_ifs <;> ring
  have h8 : c₂ * ∑ i ∈ T, c i ^ 2 - η * ∑ i, c i ^ 2 ≤ ∑ j ∈ W, ∑ i, vi j i ^ 2 := by
    rw [Finset.sum_comm]
    simp only [h7]
    rw [Finset.sum_sub_distrib]
    refine sub_le_sub ?_ (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => h5 i)
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hT i hi) (sq_nonneg (c i))).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  have h9 : ∑ j ∈ W, ∑ i, vo j i ^ 2 ≤ η * ∑ i, c i ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => h5 i
  have h10 := Finset.sum_le_sum h1
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h10
  have h11 := mul_le_mul_of_nonneg_left h8 hc₁
  have h12 := mul_le_mul_of_nonneg_left h9 hU
  have h13 := hsum c
  nlinarith

/-- The form for the Chebyshev weight against the form for a Jacobi weight. -/
theorem exists_qf_cheb_le {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) : ∃ C : ℝ, 0 < C ∧ ∀ φ : ℕ → ℝ[X],
    IsOrthonormal (jacobi α β) φ → ∀ (n : ℕ) (x : Fin n → ℝ) (p : ℕ) (c : Fin n → ℝ),
      qf chebOrth x p c ≤ C * qf φ x p c := by
  obtain ⟨C, hC, hle⟩ := jacobi_le hα hβ
  refine ⟨C, hC, fun φ hφ n x p c => ?_⟩
  have hw := isWeight_jacobi hα hβ
  set g : ℝ[X] := comb chebOrth p fun k => ∑ i, c i * (chebOrth k).eval (x i) with hg
  have hgd : g.degree < p := degree_comb_lt isOrthonormal_chebOrth _
  have h1 : qf chebOrth x p c = normSq arcsine g := by rw [hg, normSq_comb isWeight_arcsine isOrthonormal_chebOrth, qf]
  have h2 : form arcsine isWeight_arcsine g g = ∑ i, c i * g.eval (x i) := form_kerSum isWeight_arcsine isOrthonormal_chebOrth x p c hgd
  rw [← normSq_eq_form] at h2
  have h3 := form_kerSum hw hφ x p c hgd
  obtain ⟨d, hd⟩ := exists_comb hw hφ hgd
  rw [← hd, form_comb hw hφ, hd] at h3
  have h4 : ∑ k, d k ^ 2 = normSq (jacobi α β) g := by rw [← hd, normSq_comb hw hφ]
  have h5 : normSq (jacobi α β) g ≤ C * normSq arcsine g := normSq_mono_weight hw isWeight_arcsine hle g
  have h6 : (∑ i, c i * g.eval (x i)) ^ 2 ≤ qf φ x p c * ∑ k, d k ^ 2 := by
    rw [← h3]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [← h2, h4] at h6
  rw [h1]
  set Q := normSq arcsine g with hQ
  have hQ0 : 0 ≤ Q := normSq_nonneg_all isWeight_arcsine isOrthonormal_chebOrth g
  have h7 := qf_nonneg φ x p c
  rcases eq_or_lt_of_le hQ0 with h | h
  · rw [← h]; positivity
  · refine le_of_mul_le_mul_right ?_ h
    calc Q * Q = Q ^ 2 := by ring
      _ ≤ qf φ x p c * normSq (jacobi α β) g := h6
      _ ≤ qf φ x p c * (C * Q) := by gcongr
      _ = _ := by ring

theorem qf_cheb_eq {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) (p : ℕ) (c : Fin n → ℝ) :
    qf chebOrth x p c = ∑ k ∈ Finset.range p, (if k = 0 then 1 else 2) * (∑ i, c i * Real.cos (k * Real.arccos (x i))) ^ 2 :=
  sum_chebOrth_sq hx Finset.univ p c

theorem qf_cheb_le {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) (p : ℕ) (c : Fin n → ℝ) :
    qf chebOrth x p c ≤ ∑ k ∈ Finset.range p, (if k = 0 then 1 else 2) * expSq Finset.univ c (fun i => Real.arccos (x i)) k := by
  rw [qf_cheb_eq hx]
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> norm_num)
  rw [expSq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem qf_mono (φ : ℕ → ℝ[X]) {n : ℕ} (x : Fin n → ℝ) {p p' : ℕ} (h : p ≤ p') (c : Fin n → ℝ) : qf φ x p c ≤ qf φ x p' c := by
  have e : ∀ p, qf φ x p c = ∑ k ∈ Finset.range p, (∑ i, c i * (φ k).eval (x i)) ^ 2 := fun p => by
    rw [qf, Finset.sum_range]
  rw [e, e]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => sq_nonneg _

/-- The form at a vector supported in a set. -/
theorem qf_cheb_of_support {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) (p : ℕ) {S : Finset (Fin n)}
    {v : Fin n → ℝ} (hv : ∀ i ∉ S, v i = 0) :
    qf chebOrth x p v = ∑ k ∈ Finset.range p, (if k = 0 then 1 else 2) * (∑ i ∈ S, v i * Real.cos (k * Real.arccos (x i))) ^ 2 ∧
      ∑ i, v i ^ 2 = ∑ i ∈ S, v i ^ 2 := by
  constructor
  · rw [qf_cheb_eq hx]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by rw [hv i hi, zero_mul]]
  · exact (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by rw [hv i hi, zero_pow two_ne_zero]).symm

end

end ExponentialWindow
