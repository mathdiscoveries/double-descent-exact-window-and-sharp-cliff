/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.CutPoly
public import Mathlib.LinearAlgebra.Lagrange

/-!
# The interpolation formula for the lower bound

Let `Q` have degree less than `p` and the values `δ_{ij}` at the nodes `x_j`. The quotient of `Q` by `∏_{j≠i} (X - x_j)`, times
the cut-off `cutP m K` centred at `x_i`, is interpolated at `P - n` distinct points `y_k` that are not nodes, where
`p + 2 (m - 1) K < P`. In the application they are zeros of the excess density. The value at `x_i` bounds a weighted
sum of the `|Q(y_k)|` from below. This replaces the harmonic measure in the written section 6.5.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

/-- Section 6.5 of the written proof: a polynomial that is `1` at the node `x_i` and `0` at the
other nodes cannot be small at all points `y_k`. The proof interpolates at the nodes and the points
`y_k` together, which replaces the argument with harmonic measure and Jensen's inequality. -/
theorem lagrange_lower {n p P m K : ℕ} (hm : 1 ≤ m) (hnp : n ≤ p) (hdeg : p + 2 * (m - 1) * K < P) {x : Fin n → ℝ} (hx : Function.Injective x) (i : Fin n)
    {y : Fin (P - n) → ℝ} (hy : Function.Injective y) (hxy : ∀ k j, y k ≠ x j) {Q : ℝ[X]} (hQ : Q.degree < p)
    (hQ1 : ∀ j, Q.eval (x j) = if j = i then 1 else 0) :
    (4 / Real.pi ^ 2) ^ K ≤ ∑ k, |Q.eval (y k)| * |(cutP m K).eval (y k - x i)| *
      ((∏ l ∈ Finset.univ.erase i, |x i - x l|) / ∏ l ∈ Finset.univ.erase i, |y k - x l|) *
        ((∏ l ∈ Finset.univ.erase k, |x i - y l|) / ∏ l ∈ Finset.univ.erase k, |y k - y l|) := by
  have hn := i.2
  set A : ℝ[X] := ∏ l ∈ Finset.univ.erase i, (X - C (x l)) with hA
  have hAe : ∀ z, |A.eval z| = ∏ l ∈ Finset.univ.erase i, |z - x l| := fun z => by rw [hA, eval_prod, Finset.abs_prod]; simp
  obtain ⟨R, hR⟩ : A ∣ Q := Finset.prod_dvd_of_coprime (fun a _ b _ hab => pairwise_coprime_X_sub_C hx hab) fun l hl =>
    dvd_iff_isRoot.2 (by rw [IsRoot, hQ1, ite_eq_right (Finset.ne_of_mem_erase hl)])
  have hAxi : 0 < |A.eval (x i)| := by
    rw [hAe]; exact Finset.prod_pos fun l hl => abs_pos.2 (sub_ne_zero.2 fun h => Finset.ne_of_mem_erase hl (hx h).symm)
  have hAy : ∀ k, 0 < |A.eval (y k)| := fun k => by
    rw [hAe]; exact Finset.prod_pos fun l _ => abs_pos.2 (sub_ne_zero.2 (hxy k l))
  have hR1 : A.eval (x i) * R.eval (x i) = 1 := by rw [← eval_mul, ← hR, hQ1, ite_eq_left rfl]
  have hR0 : R ≠ 0 := fun h => by rw [h, eval_zero, mul_zero] at hR1; exact zero_ne_one hR1
  have hmon : A.Monic := monic_prod_of_monic _ _ fun l _ => monic_X_sub_C _
  have hQ0 : Q ≠ 0 := by rw [hR]; exact mul_ne_zero hmon.ne_zero hR0
  have hRd : R.natDegree ≤ p - n := by
    have h1 : Q.natDegree = (n - 1) + R.natDegree := by
      rw [hR, hmon.natDegree_mul' hR0, hA, natDegree_prod_of_monic _ _ fun l _ => monic_X_sub_C _]
      simp [Finset.card_erase_of_mem]
    have h2 : Q.natDegree < p := (natDegree_lt_iff_degree_lt hQ0).2 hQ
    omega
  set D : ℝ[X] := (cutP m K).comp (X - C (x i)) with hD
  have hDe : ∀ z, D.eval z = (cutP m K).eval (z - x i) := fun z => by rw [hD]; simp
  have hDn : D.natDegree ≤ 2 * (m - 1) * K := by
    rw [hD]; refine natDegree_comp_le.trans ?_
    rw [natDegree_X_sub_C, mul_one]; exact natDegree_cutP hm
  have hpi := Real.pi_pos
  have hD1 : (4 / Real.pi ^ 2) ^ K ≤ D.eval (x i) := by
    rw [hDe, sub_self]; exact le_cutP hm K (by rw [abs_zero]; positivity)
  have hdF : (R * D).degree < (Finset.univ : Finset (Fin (P - n))).card := by
    refine degree_le_natDegree.trans_lt ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (natDegree_mul_le.trans (add_le_add hRd hDn)).trans_lt (by omega)
  have h1 := congrArg (fun F : ℝ[X] => F.eval (x i)) (Lagrange.eq_interpolate (s := Finset.univ) (v := y) (fun a _ b _ h => hy h) hdF)
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, Lagrange.basis, eval_prod, Lagrange.basisDivisor, eval_sub, eval_X] at h1
  have hRi : |R.eval (x i)| = 1 / |A.eval (x i)| := by
    rw [eq_div_iff hAxi.ne', ← abs_mul, mul_comm, hR1, abs_one]
  have h2 : (4 / Real.pi ^ 2) ^ K * (1 / |A.eval (x i)|) ≤ ∑ k, |R.eval (y k)| * |D.eval (y k)| *
      ((∏ l ∈ Finset.univ.erase k, |x i - y l|) / ∏ l ∈ Finset.univ.erase k, |y k - y l|) := by
    calc _ ≤ D.eval (x i) * |R.eval (x i)| := by rw [hRi]; gcongr
      _ ≤ |R.eval (x i) * D.eval (x i)| := by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
      _ ≤ _ := by
        rw [h1]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => le_of_eq ?_)
        rw [abs_mul, abs_mul, Finset.abs_prod, Finset.prod_congr rfl fun l _ => (by rw [abs_mul, abs_inv, mul_comm, ← div_eq_mul_inv] :
          |(y k - y l)⁻¹ * (x i - y l)| = |x i - y l| / |y k - y l|), Finset.prod_div_distrib]
  have h3 := mul_le_mul_of_nonneg_left h2 hAxi.le
  have e : |A.eval (x i)| * ((4 / Real.pi ^ 2) ^ K * (1 / |A.eval (x i)|)) = (4 / Real.pi ^ 2) ^ K := by field_simp
  rw [e, Finset.mul_sum] at h3
  refine h3.trans (Finset.sum_le_sum fun k _ => le_of_eq ?_)
  have h4 : |Q.eval (y k)| = |A.eval (y k)| * |R.eval (y k)| := by rw [← abs_mul, ← eval_mul, ← hR]
  rw [h4, ← hAe, ← hAe, hDe]
  have := (hAy k).ne'
  field_simp

end

end ExponentialWindow
