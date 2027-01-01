/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.LowerTerms
public import ExponentialWindowDoubleDescentPolynomialRegression.CentralBound

/-!
# The lower bound for one node

Tools for `exists_lower_node` in `LowerNode.lean`, which bounds the norm of an interpolant `Q` of the unit vector `e_i` from
below, for a node `x_i` near the centre: a lower bound for the weight near the centre, the integral of `Q²` there, and the
factor from the zeros of `exists_good_zeros` in `[-T, T]`. The written section 6.5 has the harmonic measure of the support in
place of the zeros.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

/-- A lower bound for the weight near the centre. -/
theorem exists_weight_lower {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) : ∃ W : ℝ, 0 < W ∧ ∀ z : ℝ, |z| ≤ 1 / 4 → W ≤ jacobi α β z := by
  obtain ⟨c, hc, h⟩ := jacobi_ge hα hβ
  refine ⟨c * (1 / 2) ^ (max 0 (max α β)), by positivity, fun z hz => ?_⟩
  obtain ⟨a, b⟩ := abs_le.1 hz
  refine le_trans ?_ (h z ⟨by linarith, by linarith⟩)
  have h1 : (1 / 2 : ℝ) ≤ 1 - z ^ 2 := by nlinarith
  have := Real.rpow_le_rpow (by norm_num) h1 (le_max_left 0 (max α β))
  gcongr

theorem normSq_nonneg_of_weight {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) (Q : ℝ[X]) : 0 ≤ normSq (jacobi α β) Q := by
  rw [normSq, intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  exact setIntegral_nonneg measurableSet_Ioo fun t ht => mul_nonneg (sq_nonneg _) (jacobi_pos hα hβ ht).le

theorem two_exp_one_le : 2 * Real.exp 1 ≤ Real.exp 2 := by
  have h := Real.add_one_le_exp (1 : ℝ)
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  gcongr
  

/-- The integral of the square near the centre. -/
theorem integral_sq_le {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) {W : ℝ} (hW : 0 < W) (h : ∀ z : ℝ, |z| ≤ 1 / 4 → W ≤ jacobi α β z) (Q : ℝ[X])
    {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1 / 8) : ∫ t in Set.Icc (-(2 * T)) (2 * T), Q.eval t ^ 2 ≤ normSq (jacobi α β) Q / W := by
  have hw := isWeight_jacobi hα hβ
  have hi : IntervalIntegrable (fun t => Q.eval t ^ 2 * jacobi α β t) volume (-1) 1 := hw.integrable.continuousOn_mul (by fun_prop)
  have hi2 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1 hi
  have hsub : Set.Icc (-(2 * T)) (2 * T) ⊆ Set.Ioo (-1 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h0 : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ Q.eval t ^ 2 * jacobi α β t := fun t ht => mul_nonneg (sq_nonneg _) (jacobi_pos hα hβ ht).le
  rw [le_div_iff₀ hW, normSq, intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo, ← integral_mul_const]
  refine le_trans (setIntegral_mono_on ?_ (hi2.mono_set hsub) measurableSet_Icc fun t ht => ?_)
    (setIntegral_mono_set hi2 ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall h0)) (Eventually.of_forall hsub))
  · exact (by fun_prop : Continuous fun t => Q.eval t ^ 2 * W).continuousOn.integrableOn_Icc
  · exact mul_le_mul_of_nonneg_left (h t ((abs_le.2 ht).trans (by linarith))) (sq_nonneg _)

variable {r : ℝ → ℝ} {q : ℝ} (hr : IsDesign r) (hq : 0 < q)
include hr hq

/-- The quotient of the products over the other zeros at a central point and at a central zero, and the number of central zeros. -/
theorem central_zeros_facts {S₀ : ℝ} (hS₀ : 0 < S₀) (hexc : ∀ γ ∈ Set.Ioo 0 (r 0), ∀ᵐ t ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), |t| ≤ 1 / 4 → excess r γ t ≤ S₀ * |t| ^ q)
    {n P : ℕ} (hn : 2 ≤ n) (hnP : n < P) (hP : (P : ℝ) < r 0 * n) {T δ : ℝ} (hδ : 0 < δ) (hδT : δ < T) (hT : T ≤ 1 / 8) (hsmall : 4 * n * δ * (S₀ * (2 * T) ^ q) ≤ 1)
    {y : Fin (P - n) → ℝ} (hyI : ∀ k, y k ∈ Set.Icc (-1 : ℝ) 1) (hd : Disc Finset.univ y n (excess r ((P : ℝ) / n)) 1) :
    (∀ k, |y k| ≤ T → (∀ j, j ≠ k → δ ≤ |y k - y j|) → ∀ z, |z| ≤ T → ∏ l ∈ Finset.univ.erase k, |z - y l| ≤ (∏ l ∈ Finset.univ.erase k, |y k - y l|) *
        Real.exp (n * (potential (excess r ((P : ℝ) / n)) z - potential (excess r ((P : ℝ) / n)) (y k)) + (5 / 2 + 8 * Real.log (3 * T / δ) + 20 * Real.pi))) ∧
      ((Finset.univ.filter fun k => |y k| ≤ T).card : ℝ) ≤ 3 * T / δ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hT0 : 0 < T := hδ.trans hδT
  set γ := (P : ℝ) / n with hγ
  have hγ1 : 1 ≤ γ := (one_le_div hn0).2 (by exact_mod_cast hnP.le)
  have hγ0 : γ ∈ Set.Ioo 0 (r 0) := ⟨by linarith, (div_lt_iff₀ hn0).2 hP⟩
  have hae := hexc γ hγ0
  set S := S₀ * (2 * T) ^ q with hS
  have hS0 : 0 < S := by positivity
  have hloc : ∀ᵐ t ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), |t| ≤ 2 * T → excess r γ t ≤ S := by
    filter_upwards [hae] with t a1 h6
    refine (a1 (by linarith)).trans ?_
    rw [hS]
    have := Real.rpow_le_rpow (abs_nonneg t) h6 hq.le
    gcongr
  have hi := excess_integrable hr hγ0.1
  constructor
  · intro k hk hsep z hz
    have hps := potential_spec (excess r γ) hi _ (ang_bound (isCirc_excess hr hγ0.1))
    refine (prod_ratio_le (hd.erase k) hn0.le (fun j _ => hyI j) hi hps.1 (excess_nonneg hr hγ1) hδ hδT (by linarith) hz hk hS0.le
      (by
        filter_upwards [hloc] with t a1 a2
        exact a1 (by have := abs_sub_abs_le_abs_sub t z; rw [abs_sub_comm] at this; linarith))
      fun j hj => hsep j (Finset.ne_of_mem_erase hj)).trans ?_
    have h10 : 0 ≤ ∏ l ∈ Finset.univ.erase k, |y k - y l| := Finset.prod_nonneg fun _ _ => abs_nonneg _
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h10
    linarith
  · have h1 := (abs_le.1 (hd.interval (fun i _ => hyI i) hi (show -(2 * T) < 2 * T by linarith))).2
    have e2 : Set.Ioo (-1 : ℝ) 1 ∩ Set.Ioo (-(2 * T)) (2 * T) = Set.Ioo (-(2 * T)) (2 * T) :=
      Set.inter_eq_right.2 fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
    rw [e2] at h1
    have hsub : Set.Ioo (-(2 * T)) (2 * T) ⊆ Set.Ioo (-1 : ℝ) 1 := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have h2 : ∫ t in Set.Ioo (-(2 * T)) (2 * T), excess r γ t ≤ S * (4 * T) := by
      have h3 : ∫ t in Set.Ioo (-(2 * T)) (2 * T), excess r γ t ≤ ∫ _ in Set.Ioo (-(2 * T)) (2 * T), S := by
        refine setIntegral_mono_ae_restrict (((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1 hi).mono_set hsub)
          (integrableOn_const (by simp)) ?_
        filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hloc, ae_restrict_mem measurableSet_Ioo] with t a1 a2
        exact a1 (abs_le.2 ⟨a2.1.le, a2.2.le⟩)
      rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul] at h3
      linarith
    have h3 : ((Finset.univ.filter fun k => |y k| ≤ T).card : ℝ) ≤ (Finset.univ.filter fun k => y k ∈ Set.Ioo (-(2 * T)) (2 * T)).card := by
      exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ fun k _ hk => by
        obtain ⟨a, b⟩ := abs_le.1 hk
        exact ⟨by linarith, by linarith⟩)
    have h4 := mul_le_mul_of_nonneg_left h2 hn0.le
    rw [le_div_iff₀ hδ]
    have h5 : ((Finset.univ.filter fun k => |y k| ≤ T).card : ℝ) ≤ n * (S * (4 * T)) + 2 := by linarith
    calc _ ≤ (n * (S * (4 * T)) + 2) * δ := by gcongr
      _ = (4 * n * δ * S) * T + 2 * δ := by ring
      _ ≤ 1 * T + 2 * T := by gcongr
      _ = _ := by ring

end

end ExponentialWindow
