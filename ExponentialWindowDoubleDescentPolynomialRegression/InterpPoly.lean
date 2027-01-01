/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.CutPoly
public import ExponentialWindowDoubleDescentPolynomialRegression.ProdRatio
public import ExponentialWindowDoubleDescentPolynomialRegression.Fit

/-!
# The interpolant of one node

The polynomial `q_i` of the written section 6.4 for one node: a cut-off about the node times the product over the other
nodes and the product over the zeros of the excess density, normalised at the node. Its norm is bounded from
pointwise bounds near and far from the centre.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

theorem exists_interp_poly {n p P m K : ℕ} (hnP : n ≤ P) (hm : 1 ≤ m) (hdeg : P + 2 * (m - 1) * K ≤ p) {x : Fin n → ℝ} (hx : Function.Injective x) (i : Fin n)
    (y : Fin (P - n) → ℝ) (hy : ∀ j, y j ≠ x i) : ∃ Q : ℝ[X], Q.degree < p ∧ (∀ j, Q.eval (x j) = if j = i then 1 else 0) ∧
      ∀ z, |z - x i| ≤ 2 → |Q.eval z| * ((∏ l ∈ Finset.univ.erase i, |x i - x l|) * ∏ j, |x i - y j|) * (4 / Real.pi ^ 2) ^ K ≤
        (cutP m K).eval (z - x i) * ((∏ l ∈ Finset.univ.erase i, |z - x l|) * ∏ j, |z - y j|) := by
  set A : ℝ[X] := ∏ l ∈ Finset.univ.erase i, (X - C (x l)) with hA
  set B : ℝ[X] := ∏ j, (X - C (y j)) with hB
  set D : ℝ[X] := (cutP m K).comp (X - C (x i)) with hD
  have hAe : ∀ z, A.eval z = ∏ l ∈ Finset.univ.erase i, (z - x l) := fun z => by rw [hA, eval_prod]; simp
  have hBe : ∀ z, B.eval z = ∏ j, (z - y j) := fun z => by rw [hB, eval_prod]; simp
  have hDe : ∀ z, D.eval z = (cutP m K).eval (z - x i) := fun z => by rw [hD]; simp
  have hA0 : A.eval (x i) ≠ 0 := by
    rw [hAe]; exact Finset.prod_ne_zero_iff.2 fun l hl => sub_ne_zero.2 fun h => Finset.ne_of_mem_erase hl (hx h).symm
  have hB0 : B.eval (x i) ≠ 0 := by rw [hBe]; exact Finset.prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 (hy j).symm
  have hpi := Real.pi_pos
  have hD1 : (4 / Real.pi ^ 2) ^ K ≤ D.eval (x i) := by
    rw [hDe, sub_self]; exact le_cutP hm K (by rw [abs_zero]; positivity)
  have hv : 0 < (4 / Real.pi ^ 2) ^ K := by positivity
  have hD0 : 0 < D.eval (x i) := hv.trans_le hD1
  set c := 1 / (D.eval (x i) * (A.eval (x i) * B.eval (x i))) with hc
  refine ⟨C c * (D * (A * B)), ?_, fun j => ?_, fun z hz => ?_⟩
  · have hAn : A.natDegree ≤ n - 1 := by
      rw [hA]
      refine (natDegree_prod_le _ _).trans ?_
      simp [Finset.card_erase_of_mem]
    have hBn : B.natDegree ≤ P - n := by
      rw [hB]
      refine (natDegree_prod_le _ _).trans ?_
      simp
    have hDn : D.natDegree ≤ 2 * (m - 1) * K := by
      rw [hD]
      refine natDegree_comp_le.trans ?_
      rw [natDegree_X_sub_C, mul_one]; exact natDegree_cutP hm
    have h1 : (C c * (D * (A * B))).natDegree ≤ 2 * (m - 1) * K + ((n - 1) + (P - n)) := by
      refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (add_le_add hDn (natDegree_mul_le.trans (add_le_add hAn hBn))))
    have hn := i.2
    refine (degree_le_natDegree).trans_lt ?_
    exact_mod_cast lt_of_le_of_lt h1 (by omega)
  · rw [eval_mul, eval_mul, eval_mul, eval_C]
    split_ifs with h
    · rw [h, hc]; exact one_div_mul_cancel (mul_ne_zero hD0.ne' (mul_ne_zero hA0 hB0))
    · have : A.eval (x j) = 0 := by rw [hAe]; exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h, Finset.mem_univ j⟩) (sub_self _)
      rw [this]; ring
  · have e1 : ∀ z, ∏ l ∈ Finset.univ.erase i, |z - x l| = |A.eval z| := fun z => by rw [hAe, Finset.abs_prod]
    have e2 : ∀ z, ∏ j, |z - y j| = |B.eval z| := fun z => by rw [hBe, Finset.abs_prod]
    rw [e1, e2, e1, e2, ← hDe, eval_mul, eval_mul, eval_mul, eval_C, abs_mul, abs_mul, abs_mul]
    have hDz : 0 ≤ D.eval z := by rw [hDe]; exact (cutP_mem hm K hz).1
    rw [abs_of_nonneg hDz, hc, abs_div, abs_one, abs_mul, abs_mul, abs_of_pos hD0]
    have a0 := abs_pos.2 hA0
    have b0 := abs_pos.2 hB0
    have e3 : 1 / (D.eval (x i) * (|A.eval (x i)| * |B.eval (x i)|)) * (D.eval z * (|A.eval z| * |B.eval z|)) * (|A.eval (x i)| * |B.eval (x i)|) * (4 / Real.pi ^ 2) ^ K =
        D.eval z * (|A.eval z| * |B.eval z|) * ((4 / Real.pi ^ 2) ^ K / D.eval (x i)) := by field_simp
    rw [e3]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hD0).2 hD1)

/-- The integral of `1/max(|z - x₀|, a)²` over the interval is at most `2π/a`. -/
theorem integral_inv_max_sq {a : ℝ} (ha : 0 < a) (x₀ : ℝ) :
    IntegrableOn (fun z => 1 / max |z - x₀| a ^ 2) (Set.Ioo (-1 : ℝ) 1) ∧ ∫ z in Set.Ioo (-1 : ℝ) 1, 1 / max |z - x₀| a ^ 2 ≤ 2 * Real.pi / a := by
  set W : ℝ → ℝ := fun v => 2 / a ^ 2 * (1 + ((v - x₀) / a) ^ 2)⁻¹ with hW
  have hWi : Integrable W := ((integrable_inv_one_add_sq.comp_div ha.ne').comp_sub_right x₀).const_mul _
  have hWv : ∫ v, W v = 2 * Real.pi / a := by
    rw [hW, integral_const_mul, integral_sub_right_eq_self (fun v => (1 + (v / a) ^ 2)⁻¹) x₀,
      Measure.integral_comp_div (fun u => (1 + u ^ 2)⁻¹) a, integral_univ_inv_one_add_sq, abs_of_pos ha, smul_eq_mul]
    field_simp
  have hle : ∀ z, 1 / max |z - x₀| a ^ 2 ≤ W z := fun z => by
    have h1 : 0 < max |z - x₀| a := lt_max_of_lt_right ha
    have h2 : (z - x₀) ^ 2 ≤ max |z - x₀| a ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
    have h3 : a ^ 2 ≤ max |z - x₀| a ^ 2 := pow_le_pow_left₀ ha.le (le_max_right _ _) 2
    have e : W z = 2 / (a ^ 2 + (z - x₀) ^ 2) := by rw [hW]; field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hm : AEStronglyMeasurable (fun z => 1 / max |z - x₀| a ^ 2) (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
    refine Continuous.aestronglyMeasurable (Continuous.div continuous_const (by fun_prop) fun z => ?_)
    have : 0 < max |z - x₀| a := lt_max_of_lt_right ha
    positivity
  have hi : IntegrableOn (fun z => 1 / max |z - x₀| a ^ 2) (Set.Ioo (-1 : ℝ) 1) :=
    hWi.integrableOn.mono' hm (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hle z)
  refine ⟨hi, (setIntegral_mono hi hWi.integrableOn hle).trans ((setIntegral_le_integral hWi (Eventually.of_forall fun v => ?_)).trans hWv.le)⟩
  simp only [Pi.zero_apply, hW]; positivity

theorem normSq_le_of_bounds {w : ℝ → ℝ} (hw : IntervalIntegrable w volume (-1) 1) (hw1 : ∫ z in (-1 : ℝ)..1, w z = 1) (hw0 : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ w z)
    {Q : ℝ[X]} {x₀ T W A₁ A₂ a₁ a₂ F : ℝ} (hW : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, |z| ≤ T → w z ≤ W) (hW0 : 0 ≤ W) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hF : 0 ≤ F)
    (h1 : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, |z| ≤ T → Q.eval z ^ 2 ≤ A₁ * (1 / max |z - x₀| a₁ ^ 2) + A₂ * (1 / max |z - x₀| a₂ ^ 2))
    (h2 : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, T < |z| → Q.eval z ^ 2 ≤ F) : normSq w Q ≤ W * (A₁ * (2 * Real.pi / a₁) + A₂ * (2 * Real.pi / a₂)) + F := by
  have h11 : (-1 : ℝ) ≤ 1 := by norm_num
  have hwi := (intervalIntegrable_iff_integrableOn_Ioo_of_le h11).1 hw
  obtain ⟨i1, e1⟩ := integral_inv_max_sq ha₁ x₀
  obtain ⟨i2, e2⟩ := integral_inv_max_sq ha₂ x₀
  rw [intervalIntegral.integral_of_le h11, integral_Ioc_eq_integral_Ioo] at hw1
  rw [normSq, intervalIntegral.integral_of_le h11, integral_Ioc_eq_integral_Ioo]
  have hQ : IntegrableOn (fun z => Q.eval z ^ 2 * w z) (Set.Ioo (-1 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le h11).1 (hw.continuousOn_mul (by fun_prop))
  have i3 : IntegrableOn (fun z => A₁ * (1 / max |z - x₀| a₁ ^ 2) + A₂ * (1 / max |z - x₀| a₂ ^ 2)) (Set.Ioo (-1 : ℝ) 1) := (i1.const_mul A₁).add (i2.const_mul A₂)
  have i4 : IntegrableOn (fun z => W * (A₁ * (1 / max |z - x₀| a₁ ^ 2) + A₂ * (1 / max |z - x₀| a₂ ^ 2)) + F * w z) (Set.Ioo (-1 : ℝ) 1) := (i3.const_mul W).add (hwi.const_mul F)
  refine (setIntegral_mono_on hQ i4 measurableSet_Ioo fun z hz => ?_).trans ?_
  · have hwz := hw0 z hz
    have hk : 0 ≤ A₁ * (1 / max |z - x₀| a₁ ^ 2) + A₂ * (1 / max |z - x₀| a₂ ^ 2) := by positivity
    by_cases h : |z| ≤ T
    · have := mul_le_mul (h1 z hz h) (hW z hz h) hwz hk
      have := mul_nonneg hF hwz
      linarith
    · have := mul_le_mul_of_nonneg_right (h2 z hz (not_le.1 h)) hwz
      have := mul_nonneg hW0 hk
      linarith
  · have e3 : ∫ z in Set.Ioo (-1 : ℝ) 1, (W * (A₁ * (1 / max |z - x₀| a₁ ^ 2) + A₂ * (1 / max |z - x₀| a₂ ^ 2)) + F * w z) =
        W * (A₁ * (∫ z in Set.Ioo (-1 : ℝ) 1, 1 / max |z - x₀| a₁ ^ 2) + A₂ * ∫ z in Set.Ioo (-1 : ℝ) 1, 1 / max |z - x₀| a₂ ^ 2) + F := by
      rw [integral_add (i3.const_mul W) (hwi.const_mul F), integral_const_mul, integral_const_mul, integral_add (i1.const_mul A₁) (i2.const_mul A₂), integral_const_mul, integral_const_mul, hw1, mul_one]
    rw [e3]
    gcongr

end

end ExponentialWindow
