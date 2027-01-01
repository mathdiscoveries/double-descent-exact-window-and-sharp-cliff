/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Labels
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The means of the wave combinations

By (5.3) of the written proof, integrals against products of the waves `e_k` tend to the integral of the
constant term. For `ξ` admissible at almost every point this is applied on each set of points with the same `KK_ξ`, and summed over these
countably many sets. Let `v_ξ` be `vmul` of `Labels.lean` with `m = h_γ/ρ`: it is
`e_ξ - J_ξ^{-1} ∑_{k ∈ KK_ξ} e_{ξ+k}` where `|ξ| < m/2`, and `0` elsewhere. For integrable `G` and `γ ≥ 1`
this gives the limits of `∫ G |v_ξ|²` and of `∫ G e_{-ξ} v_ξ`, both equal to `∫ G d_ξ`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

theorem wave_zero_left (s : ℝ) : wave 0 s = 1 := by simp [wave]

theorem wave_neg_mul (ξ s : ℝ) : wave (-ξ) s * wave ξ s = 1 := by
  rw [← wave_add_left, neg_add_cancel, wave_zero_left]

theorem conj_wave (ξ s : ℝ) : (starRingEnd ℂ) (wave ξ s) = wave (-ξ) s := by
  rw [wave, wave, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- The combination `1 - J^{-1} ∑_{k = K}^{K+J-1} e_k`. -/
def dwave (K : ℤ) (J : ℕ) (s : ℝ) : ℂ := 1 - (1 / (J : ℂ)) * ∑ j ∈ Finset.range J, wave ((K + j : ℤ) : ℝ) s

theorem norm_dwave_le (K : ℤ) (J : ℕ) (s : ℝ) : ‖dwave K J s‖ ≤ 2 := by
  have h : ‖(1 / (J : ℂ)) * ∑ j ∈ Finset.range J, wave ((K + j : ℤ) : ℝ) s‖ ≤ 1 := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos J with h | h
    · rw [h]; simp
    · have h1 : (0 : ℝ) < J := by exact_mod_cast h
      have h2 : ‖∑ j ∈ Finset.range J, wave ((K + j : ℤ) : ℝ) s‖ ≤ J := by
        refine (norm_sum_le _ _).trans ?_
        simp [norm_wave]
      calc 1 / (J : ℝ) * _ ≤ 1 / (J : ℝ) * J := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 1 := by field_simp
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  linarith

theorem continuous_dwave (K : ℤ) (J : ℕ) : Continuous (dwave K J) :=
  continuous_const.sub (continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_wave _))

theorem vmul_eq {ξ m : ℝ} (h : |ξ| < m / 2) (s : ℝ) :
    vmul ξ m s = wave ξ s * dwave (labLo ξ m) (labN ξ m) s := by
  rw [vmul, amul, ite_eq_left h, dwave, wsum, mul_sub, mul_one, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show ξ + (labLo ξ m : ℝ) + (j : ℝ) = ξ + ((labLo ξ m + j : ℤ) : ℝ) by push_cast; ring, wave_add_left]
  ring

theorem vmul_far {ξ m : ℝ} (h : ¬|ξ| < m / 2) (s : ℝ) : vmul ξ m s = 0 := by
  rw [vmul, amul, ite_eq_right h, sub_self]

variable {r : ℝ → ℝ} (hr : IsDesign r)
include hr

/-- The limit of the integral against one wave with an integer frequency. -/
theorem tendsto_wave_int (G : ℝ → ℂ) (k : ℤ) (closed : Bool) :
    Tendsto (fun n : ℕ => ∫ θ, G θ * wave k (phs r closed n θ) ∂angM) atTop
      (𝓝 (if k = 0 then ∫ θ, G θ ∂angM else 0)) := by
  split_ifs with h
  · simp only [h, Int.cast_zero, wave_zero_left, mul_one]
    exact tendsto_const_nhds
  · exact tendsto_integral_wave hr (by exact_mod_cast h) closed

theorem integrable_mul_wave {G : ℝ → ℂ} (hG : Integrable G angM) (ξ : ℝ) (closed : Bool) (n : ℕ) :
    Integrable (fun θ => G θ * wave ξ (phs r closed n θ)) angM :=
  hG.mul_bdd (c := 1) ((continuous_wave ξ).comp (continuous_phs hr closed n)).aestronglyMeasurable
    (Eventually.of_forall fun θ => (norm_wave _ _).le)

theorem tendsto_dwave {G : ℝ → ℂ} (hG : Integrable G angM) {K : ℤ} {J : ℕ} (h : K ≤ 0 ∧ 0 < K + (J : ℤ))
    (closed : Bool) : Tendsto (fun n : ℕ => ∫ θ, G θ * dwave K J (phs r closed n θ) ∂angM) atTop
      (𝓝 ((1 - 1 / (J : ℂ)) * ∫ θ, G θ ∂angM)) := by
  have h1 : ∀ n : ℕ, ∫ θ, G θ * dwave K J (phs r closed n θ) ∂angM = ∫ θ, G θ ∂angM -
      (1 / (J : ℂ)) * ∑ j ∈ Finset.range J, ∫ θ, G θ * wave ((K + j : ℤ) : ℝ) (phs r closed n θ) ∂angM :=
    fun n => by
      rw [← integral_finsetSum _ fun j _ => integrable_mul_wave hr hG _ closed n, ← integral_const_mul,
        ← integral_sub hG ((integrable_finsetSum _ fun j _ => integrable_mul_wave hr hG _ closed n).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
      beta_reduce
      rw [dwave, ← Finset.mul_sum]
      ring
  simp only [h1]
  have h2 := (tendsto_finsetSum (Finset.range J) fun j _ =>
    tendsto_wave_int hr G (K + j) closed).const_mul (1 / (J : ℂ))
  have h3 : ∑ j ∈ Finset.range J, (if K + (j : ℤ) = 0 then ∫ θ, G θ ∂angM else 0) = ∫ θ, G θ ∂angM := by
    rw [Finset.sum_eq_single (-K).toNat]
    · rw [ite_eq_left (by lia)]
    · intro j _ hj
      rw [ite_eq_right (by lia)]
    · intro hj
      exact absurd (Finset.mem_range.2 (by lia)) hj
  rw [h3] at h2
  refine (h2.const_sub (∫ θ, G θ ∂angM)).congr_dist ?_ |>.trans (le_of_eq ?_)
  · simp
  · congr 1
    ring

theorem tendsto_dwave_sq {G : ℝ → ℂ} (hG : Integrable G angM) {K : ℤ} {J : ℕ}
    (h : K ≤ 0 ∧ 0 < K + (J : ℤ)) (closed : Bool) :
    Tendsto (fun n : ℕ => ∫ θ, G θ * ((‖dwave K J (phs r closed n θ)‖ ^ 2 : ℝ) : ℂ) ∂angM) atTop
      (𝓝 ((1 - 1 / (J : ℂ)) * ∫ θ, G θ ∂angM)) := by
  have hJ : (J : ℂ) ≠ 0 := by
    have : J ≠ 0 := by lia
    exact_mod_cast this
  have h0 : ∀ s : ℝ, ((‖dwave K J s‖ ^ 2 : ℝ) : ℂ) = dwave K J s -
      (1 / (J : ℂ)) * ∑ i ∈ Finset.range J, (wave ((-(K + i) : ℤ) : ℝ) s -
        (1 / (J : ℂ)) * ∑ j ∈ Finset.range J, wave (((j : ℤ) - i : ℤ) : ℝ) s) := fun s => by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', dwave]
    simp only [map_sub, map_one, map_mul, map_div₀, map_natCast, map_sum, conj_wave]
    set A := ∑ j ∈ Finset.range J, wave ((K + j : ℤ) : ℝ) s with hA
    have e1 : ∀ i : ℕ, ∑ j ∈ Finset.range J, wave (((j : ℤ) - i : ℤ) : ℝ) s =
        wave (-((K + i : ℤ) : ℝ)) s * A := fun i => by
      rw [hA, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← wave_add_left]
      congr 1
      push_cast
      ring
    simp only [e1, Int.cast_neg]
    have e2 : ∑ i ∈ Finset.range J, (wave (-((K + i : ℤ) : ℝ)) s -
        1 / (J : ℂ) * (wave (-((K + i : ℤ) : ℝ)) s * A)) =
        (∑ i ∈ Finset.range J, wave (-((K + i : ℤ) : ℝ)) s) * (1 - 1 / (J : ℂ) * A) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e2]
    ring
  have hW : ∀ (k : ℤ) (n : ℕ), Integrable (fun θ => G θ * wave k (phs r closed n θ)) angM :=
    fun k n => integrable_mul_wave hr hG _ closed n
  have hD : ∀ n : ℕ, Integrable (fun θ => G θ * dwave K J (phs r closed n θ)) angM := fun n =>
    hG.mul_bdd (c := 2) ((continuous_dwave K J).comp (continuous_phs hr closed n)).aestronglyMeasurable
      (Eventually.of_forall fun θ => norm_dwave_le _ _ _)
  have hI : ∀ (i : ℕ) (n : ℕ), Integrable (fun θ => G θ * wave ((-(K + i) : ℤ) : ℝ) (phs r closed n θ) -
      (1 / (J : ℂ)) * ∑ j ∈ Finset.range J, G θ * wave (((j : ℤ) - i : ℤ) : ℝ) (phs r closed n θ)) angM :=
    fun i n => (hW _ n).sub ((integrable_finsetSum _ fun j _ => hW _ n).const_mul _)
  have h1 : ∀ n : ℕ, ∫ θ, G θ * ((‖dwave K J (phs r closed n θ)‖ ^ 2 : ℝ) : ℂ) ∂angM =
      ∫ θ, G θ * dwave K J (phs r closed n θ) ∂angM - (1 / (J : ℂ)) * ∑ i ∈ Finset.range J,
        (∫ θ, G θ * wave ((-(K + i) : ℤ) : ℝ) (phs r closed n θ) ∂angM - (1 / (J : ℂ)) *
          ∑ j ∈ Finset.range J, ∫ θ, G θ * wave (((j : ℤ) - i : ℤ) : ℝ) (phs r closed n θ) ∂angM) :=
    fun n => by
      have e1 : ∀ i : ℕ, ∫ θ, G θ * wave ((-(K + i) : ℤ) : ℝ) (phs r closed n θ) ∂angM - (1 / (J : ℂ)) *
          ∑ j ∈ Finset.range J, ∫ θ, G θ * wave (((j : ℤ) - i : ℤ) : ℝ) (phs r closed n θ) ∂angM =
          ∫ θ, (G θ * wave ((-(K + i) : ℤ) : ℝ) (phs r closed n θ) -
      (1 / (J : ℂ)) * ∑ j ∈ Finset.range J, G θ * wave (((j : ℤ) - i : ℤ) : ℝ) (phs r closed n θ)) ∂angM :=
        fun i => by
          rw [integral_sub (hW _ n) ((integrable_finsetSum _ fun j _ => hW _ n).const_mul _),
            integral_const_mul, integral_finsetSum _ fun j _ => hW _ n]
      simp only [e1]
      rw [← integral_finsetSum _ fun i _ => hI i n, ← integral_const_mul,
        ← integral_sub (hD n) ((integrable_finsetSum _ fun i _ => hI i n).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
      beta_reduce
      rw [h0, mul_sub]
      congr 1
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum]
      ring
  simp only [h1]
  have h2 : Tendsto (fun n : ℕ => (1 / (J : ℂ)) * ∑ i ∈ Finset.range J,
        (∫ θ, G θ * wave ((-(K + i) : ℤ) : ℝ) (phs r closed n θ) ∂angM - (1 / (J : ℂ)) *
          ∑ j ∈ Finset.range J, ∫ θ, G θ * wave (((j : ℤ) - i : ℤ) : ℝ) (phs r closed n θ) ∂angM)) atTop
      (𝓝 ((1 / (J : ℂ)) * ∑ i ∈ Finset.range J, ((if -(K + (i : ℤ)) = 0 then ∫ θ, G θ ∂angM else 0) -
        (1 / (J : ℂ)) * ∑ j ∈ Finset.range J, if (j : ℤ) - i = 0 then ∫ θ, G θ ∂angM else 0))) :=
    (tendsto_finsetSum _ fun i _ => (tendsto_wave_int hr G _ closed).sub
      ((tendsto_finsetSum _ fun j _ => tendsto_wave_int hr G _ closed).const_mul _)).const_mul _
  have h3 : ∑ i ∈ Finset.range J, ((if -(K + (i : ℤ)) = 0 then ∫ θ, G θ ∂angM else 0) -
        (1 / (J : ℂ)) * ∑ j ∈ Finset.range J, if (j : ℤ) - i = 0 then ∫ θ, G θ ∂angM else 0) = 0 := by
    have e1 : ∀ i ∈ Finset.range J, ∑ j ∈ Finset.range J, (if (j : ℤ) - i = 0 then ∫ θ, G θ ∂angM else 0) =
        ∫ θ, G θ ∂angM := fun i hi => by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        rw [ite_eq_right (by lia)]
      · intro hj
        exact absurd hi hj
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_congr rfl e1, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Finset.sum_eq_single (-K).toNat]
    · rw [ite_eq_left (by lia)]
      field_simp
      ring
    · intro j _ hj
      rw [ite_eq_right (by lia)]
    · intro hj
      exact absurd (Finset.mem_range.2 (by lia)) hj
  rw [h3, mul_zero] at h2
  have h4 := (tendsto_dwave hr hG h closed).sub h2
  rwa [sub_zero] at h4

/-- A bounded function of the label and the phase whose integrals converge on every set of points with
the same label. -/
theorem tendsto_of_lab {ξ : ℝ} {m : ℝ → ℝ} (hm : AEStronglyMeasurable m angM) {G : ℝ → ℝ}
    (hG : Integrable G angM) {q : ℕ → ℝ → ℂ} {d : ℝ → ℂ} {C : ℝ} (hq : ∀ n, AEStronglyMeasurable (q n) angM)
    (hC : ∀ n θ, ‖q n θ‖ ≤ C) (hd : AEStronglyMeasurable d angM) (hdC : ∀ θ, ‖d θ‖ ≤ C)
    (h : ∀ c : ℤ × ℕ, Tendsto (fun n => ∫ θ, {θ | lab ξ (m θ) = c}.indicator (fun θ => (G θ : ℂ) * q n θ) θ ∂angM)
      atTop (𝓝 (∫ θ, {θ | lab ξ (m θ) = c}.indicator (fun θ => (G θ : ℂ) * d θ) θ ∂angM))) :
    Tendsto (fun n => ∫ θ, (G θ : ℂ) * q n θ ∂angM) atTop (𝓝 (∫ θ, (G θ : ℂ) * d θ ∂angM)) := by
  have hGc : Integrable (fun θ => (G θ : ℂ)) angM := hG.ofReal
  have i1 : ∀ n, Integrable (fun θ => (G θ : ℂ) * q n θ) angM := fun n =>
    hGc.mul_bdd (hq n) (Eventually.of_forall (hC n))
  have i2 : Integrable (fun θ => (G θ : ℂ) * d θ) angM := hGc.mul_bdd hd (Eventually.of_forall hdC)
  have s1 := fun n => (hasSum_lab ξ hm (i1 n)).tsum_eq
  have s2 := (hasSum_lab ξ hm i2).tsum_eq
  simp only [← s1, ← s2]
  have s3 := (hasSum_lab ξ hm (hG.norm.const_mul C)).summable
  refine tendsto_tsum_of_dominated_convergence s3 h (Eventually.of_forall fun n c => ?_)
  refine norm_integral_le_of_norm_le ((hG.norm.const_mul C).indicator₀ (nullMeasurableSet_lab ξ hm c))
    (Eventually.of_forall fun θ => ?_)
  rw [Set.indicator_apply, Set.indicator_apply]
  split_ifs
  · rw [norm_mul, Complex.norm_real, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC n θ) (norm_nonneg _)
  · rw [norm_zero]

variable {γ : ℝ} (hγ : 1 ≤ γ)
include hγ

/-- The integral of the constant term of `e_{-ξ} vmul`. -/
theorem tendsto_vmul {ξ : ℝ} (hξ : ∀ᵐ θ ∂angM, AdmF ξ (mrat r γ θ)) {G : ℝ → ℝ} (hG : Integrable G angM)
    (closed : Bool) : Tendsto (fun n : ℕ => ∫ θ, (G θ : ℂ) * (wave (-ξ) (phs r closed n θ) *
      vmul ξ (mrat r γ θ) (phs r closed n θ)) ∂angM) atTop
      (𝓝 (∫ θ, (G θ : ℂ) * (dfac ξ (mrat r γ θ) : ℂ) ∂angM)) := by
  obtain ⟨hm, hm1⟩ := mrat_facts hr hγ
  refine tendsto_of_lab hr (ξ := ξ) hm hG (C := 2)
    (fun n => (((continuous_wave _).comp (continuous_phs hr closed n)).aestronglyMeasurable).mul
      (aesm_vmul ξ hm (continuous_phs hr closed n)))
    (fun n θ => by rw [norm_mul, norm_wave, one_mul]; exact norm_vmul_le _ _ _)
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (aesm_dfac ξ hm))
    (fun θ => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dfac_mem _ _).1]
      linarith [(dfac_mem ξ (mrat r γ θ)).2]) ?_
  rintro ⟨K, J⟩
  set S := {θ | lab ξ (mrat r γ θ) = (K, J)} with hSdef
  have hSm := nullMeasurableSet_lab ξ hm (K, J)
  have hmem : ∀ θ ∈ S, labLo ξ (mrat r γ θ) = K ∧ labN ξ (mrat r γ θ) = J := fun θ h => by
    have h3 : lab ξ (mrat r γ θ) = (K, J) := h
    rwa [lab, Prod.mk.injEq] at h3
  have hGS : Integrable (S.indicator fun θ => (G θ : ℂ)) angM := (hG.ofReal (𝕜 := ℂ)).indicator₀ hSm
  by_cases hc : K ≤ 0 ∧ 0 < K + (J : ℤ)
  · have h1 := tendsto_dwave hr hGS hc closed
    refine (h1.congr' (Eventually.of_forall fun n => ?_)).trans (le_of_eq ?_)
    · refine integral_congr_ae ?_
      filter_upwards [hξ, hm1] with θ a1 a2
      by_cases hθ : θ ∈ S
      · obtain ⟨b1, b2⟩ := hmem θ hθ
        rw [Set.indicator_of_mem hθ, Set.indicator_of_mem hθ,
          vmul_eq ((a1.abs_lt_iff a2).2 (by rw [b1, b2]; exact hc)), b1, b2, ← mul_assoc (wave _ _),
          wave_neg_mul, one_mul]
      · rw [Set.indicator_of_notMem hθ, Set.indicator_of_notMem hθ, zero_mul]
    · congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hξ, hm1] with θ a1 a2
      by_cases hθ : θ ∈ S
      · obtain ⟨b1, b2⟩ := hmem θ hθ
        rw [Set.indicator_of_mem hθ, Set.indicator_of_mem hθ, dfac,
          ite_eq_left ((a1.abs_lt_iff a2).2 (by rw [b1, b2]; exact hc)), b2]
        push_cast
        ring
      · rw [Set.indicator_of_notMem hθ, Set.indicator_of_notMem hθ, mul_zero]
  · refine (tendsto_const_nhds (x := (0 : ℂ))).congr' (Eventually.of_forall fun n => ?_) |>.trans (le_of_eq ?_)
    · refine (integral_eq_zero_of_ae ?_).symm
      filter_upwards [hξ, hm1] with θ a1 a2
      by_cases hθ : θ ∈ S
      · obtain ⟨b1, b2⟩ := hmem θ hθ
        rw [Set.indicator_of_mem hθ, vmul_far (by rw [a1.abs_lt_iff a2, b1, b2]; exact hc), mul_zero, mul_zero]
        rfl
      · rw [Set.indicator_of_notMem hθ]
        rfl
    · congr 1
      refine (integral_eq_zero_of_ae ?_).symm
      filter_upwards [hξ, hm1] with θ a1 a2
      by_cases hθ : θ ∈ S
      · obtain ⟨b1, b2⟩ := hmem θ hθ
        rw [Set.indicator_of_mem hθ, dfac, ite_eq_right (by rw [a1.abs_lt_iff a2, b1, b2]; exact hc)]
        simp
      · rw [Set.indicator_of_notMem hθ]
        rfl

/-- The integral of the constant term of `|vmul|²`. -/
theorem tendsto_vmul_sq {ξ : ℝ} (hξ : ∀ᵐ θ ∂angM, AdmF ξ (mrat r γ θ)) {G : ℝ → ℝ} (hG : Integrable G angM)
    (closed : Bool) : Tendsto (fun n : ℕ => ∫ θ, G θ * ‖vmul ξ (mrat r γ θ) (phs r closed n θ)‖ ^ 2 ∂angM) atTop
      (𝓝 (∫ θ, G θ * dfac ξ (mrat r γ θ) ∂angM)) := by
  obtain ⟨hm, hm1⟩ := mrat_facts hr hγ
  have key : Tendsto (fun n : ℕ => ∫ θ, (G θ : ℂ) *
      ((‖vmul ξ (mrat r γ θ) (phs r closed n θ)‖ ^ 2 : ℝ) : ℂ) ∂angM) atTop
      (𝓝 (∫ θ, (G θ : ℂ) * (dfac ξ (mrat r γ θ) : ℂ) ∂angM)) := by
    refine tendsto_of_lab hr (ξ := ξ) hm hG (C := 4)
      (fun n => Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((aesm_vmul ξ hm (continuous_phs hr closed n)).norm.pow 2))
      (fun n θ => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [norm_vmul_le ξ (mrat r γ θ) (phs r closed n θ),
          norm_nonneg (vmul ξ (mrat r γ θ) (phs r closed n θ))])
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (aesm_dfac ξ hm))
      (fun θ => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dfac_mem _ _).1]
        linarith [(dfac_mem ξ (mrat r γ θ)).2]) ?_
    rintro ⟨K, J⟩
    set S := {θ | lab ξ (mrat r γ θ) = (K, J)} with hSdef
    have hSm := nullMeasurableSet_lab ξ hm (K, J)
    have hmem : ∀ θ ∈ S, labLo ξ (mrat r γ θ) = K ∧ labN ξ (mrat r γ θ) = J := fun θ h => by
      have h3 : lab ξ (mrat r γ θ) = (K, J) := h
      rwa [lab, Prod.mk.injEq] at h3
    have hGS : Integrable (S.indicator fun θ => (G θ : ℂ)) angM := (hG.ofReal (𝕜 := ℂ)).indicator₀ hSm
    by_cases hc : K ≤ 0 ∧ 0 < K + (J : ℤ)
    · have h1 := tendsto_dwave_sq hr hGS hc closed
      refine (h1.congr' (Eventually.of_forall fun n => ?_)).trans (le_of_eq ?_)
      · refine integral_congr_ae ?_
        filter_upwards [hξ, hm1] with θ a1 a2
        by_cases hθ : θ ∈ S
        · obtain ⟨b1, b2⟩ := hmem θ hθ
          rw [Set.indicator_of_mem hθ, Set.indicator_of_mem hθ,
            vmul_eq ((a1.abs_lt_iff a2).2 (by rw [b1, b2]; exact hc)), b1, b2, norm_mul, norm_wave, one_mul]
        · rw [Set.indicator_of_notMem hθ, Set.indicator_of_notMem hθ, zero_mul]
      · congr 1
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hξ, hm1] with θ a1 a2
        by_cases hθ : θ ∈ S
        · obtain ⟨b1, b2⟩ := hmem θ hθ
          rw [Set.indicator_of_mem hθ, Set.indicator_of_mem hθ, dfac,
            ite_eq_left ((a1.abs_lt_iff a2).2 (by rw [b1, b2]; exact hc)), b2]
          push_cast
          ring
        · rw [Set.indicator_of_notMem hθ, Set.indicator_of_notMem hθ, mul_zero]
    · refine (tendsto_const_nhds (x := (0 : ℂ))).congr' (Eventually.of_forall fun n => ?_) |>.trans (le_of_eq ?_)
      · refine (integral_eq_zero_of_ae ?_).symm
        filter_upwards [hξ, hm1] with θ a1 a2
        by_cases hθ : θ ∈ S
        · obtain ⟨b1, b2⟩ := hmem θ hθ
          rw [Set.indicator_of_mem hθ, vmul_far (by rw [a1.abs_lt_iff a2, b1, b2]; exact hc)]
          simp
        · rw [Set.indicator_of_notMem hθ]
          rfl
      · congr 1
        refine (integral_eq_zero_of_ae ?_).symm
        filter_upwards [hξ, hm1] with θ a1 a2
        by_cases hθ : θ ∈ S
        · obtain ⟨b1, b2⟩ := hmem θ hθ
          rw [Set.indicator_of_mem hθ, dfac, ite_eq_right (by rw [a1.abs_lt_iff a2, b1, b2]; exact hc)]
          simp
        · rw [Set.indicator_of_notMem hθ]
          rfl
  have h2 := (Complex.continuous_re.tendsto _).comp key
  have h3 : ∀ f : ℝ → ℝ, (∫ θ, (G θ : ℂ) * (f θ : ℂ) ∂angM).re = ∫ θ, G θ * f θ ∂angM := fun f => by
    have : ∫ θ, (G θ : ℂ) * (f θ : ℂ) ∂angM = ((∫ θ, G θ * f θ ∂angM : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      push_cast
      rfl
    rw [this, Complex.ofReal_re]
  rw [h3] at h2
  exact h2.congr fun n => h3 _

end

end ExponentialWindow
