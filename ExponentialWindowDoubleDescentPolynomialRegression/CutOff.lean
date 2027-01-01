/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.NullBasis
public import ExponentialWindowDoubleDescentPolynomialRegression.DfacMass
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# Smooth factors and the tails in the frequency

For the trace identity the factor `(ρ/w)^{1/2}` of Lemma 8 of the written proof, in the angle the square
root of the density `A = r(cos θ)/π`, is approximated from below by `ψ = χ sin^{2k} A/ω` with a smooth
`χ` of compact support in `(0, π)`. The derivative of the phase is `N A`, so one integration by parts
gives the decay in the frequency, without a derivative of `r`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

/-- `ψ = χ sin^{2k} A/ω` on `(0, π)`, with `0 ≤ ψ² ≤ A` and a continuously differentiable `χ` that is `0`
outside `[a, b] ⊆ (0, π)`. -/
structure IsCut (r : ℝ → ℝ) (α β : ℝ) (k : ℕ) (ψ χ χ' : ℝ → ℝ) (a b : ℝ) : Prop where
  ha : 0 < a
  hab : a ≤ b
  hb : b < Real.pi
  deriv : ∀ θ, HasDerivAt χ (χ' θ) θ
  cont : Continuous χ'
  off : ∀ θ, θ ∉ Set.Icc a b → χ θ = 0 ∧ χ' θ = 0
  eq : ∀ θ ∈ Set.Ioo 0 Real.pi, ψ θ = χ θ * Real.sin θ ^ (2 * k) * adens r θ / omg α β θ
  nonneg : ∀ θ ∈ Set.Ioo 0 Real.pi, 0 ≤ ψ θ
  sq_le : ∀ θ ∈ Set.Ioo 0 Real.pi, ψ θ ^ 2 ≤ adens r θ

variable {r : ℝ → ℝ} {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) (hr : IsDesign r)
include hα hβ hr

theorem exists_adens_le : ∃ G : ℝ, 0 < G ∧ ∀ θ, adens r θ ≤ G := by
  refine ⟨ratioMax r / Real.pi, div_pos (zero_lt_one.trans_le hr.one_le_ratioMax) Real.pi_pos, fun θ => ?_⟩
  exact div_le_div_of_nonneg_right ((ratio_bounds r hr).2.1.2 ⟨_, cos_mem_Icc θ, rfl⟩) Real.pi_pos.le

theorem IsCut.memLp {k : ℕ} {ψ χ χ' : ℝ → ℝ} {a b : ℝ} (h : IsCut r α β k ψ χ χ' a b) : MemLp ψ 2 angM := by
  obtain ⟨G, hG0, hG⟩ := exists_adens_le hα hβ hr
  have h1 : AEStronglyMeasurable ψ angM := by
    have hχ : Continuous χ := continuous_iff_continuousAt.2 fun θ => (h.deriv θ).continuousAt
    have h2 : AEStronglyMeasurable (fun θ => χ θ * Real.sin θ ^ (2 * k) * adens r θ / omg α β θ) angM :=
      (((hχ.mul (Real.continuous_sin.pow _)).mul (continuous_adens hr)).aestronglyMeasurable).div₀ (aesm_omg hα hβ)
    exact h2.congr (ae_angM.2 (Eventually.of_forall fun θ hθ => (h.eq θ hθ).symm))
  refine MemLp.of_bound h1 √G (ae_angM.2 (Eventually.of_forall fun θ hθ => ?_))
  rw [Real.norm_eq_abs]
  exact Real.abs_le_sqrt ((h.sq_le θ hθ).trans (hG θ))

theorem exists_cut (k : ℕ) {η : ℝ} (hη : 0 < η) : ∃ (ψ χ χ' : ℝ → ℝ) (a b : ℝ), IsCut r α β k ψ χ χ' a b ∧
    ∫ θ, (1 - ψ θ ^ 2 / adens r θ) ∂angM ≤ η ∧ ∫ θ, (√(adens r θ) - ψ θ) ^ 2 ∂angM ≤ η := by
  have hpi := Real.pi_gt_three
  obtain ⟨G, hG0, hG⟩ := exists_adens_le hα hβ hr
  set η' := min 1 (η / (1 + G)) with hη'
  have hη0 : 0 < η' := by positivity
  have hη1 : η' ≤ 1 := min_le_left _ _
  have hη2 : (1 + G) * η' ≤ η := by
    have := min_le_right 1 (η / (1 + G))
    calc (1 + G) * η' ≤ (1 + G) * (η / (1 + G)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = η := by field_simp
  set δ := η' / 4 with hδ
  set e := η' / 32 with he
  have hδ0 : 0 < δ := by positivity
  have he0 : 0 < e := by positivity
  set H := fun θ => omg α β θ / (Real.sin θ ^ (2 * k) * √(adens r θ)) with hH
  have hHpos : ∀ θ ∈ Set.Ioo 0 Real.pi, 0 < H θ := fun θ hθ =>
    div_pos (omg_pos hα hβ hθ) (mul_pos (pow_pos (Real.sin_pos_of_mem_Ioo hθ) _) (Real.sqrt_pos.2 (adens_pos hr hθ)))
  have hHcont : ContinuousOn H (Set.Ioo 0 Real.pi) :=
    (continuousOn_omg hα hβ).div ((Real.continuous_sin.pow _).mul (continuous_adens hr).sqrt).continuousOn
      fun θ hθ => (mul_pos (pow_pos (Real.sin_pos_of_mem_Ioo hθ) _) (Real.sqrt_pos.2 (adens_pos hr hθ))).ne'
  set a := δ / 2 with ha
  set b := Real.pi - δ / 2 with hb
  have ha0 : 0 < a := by positivity
  have hab : a ≤ b := by rw [ha, hb]; linarith
  have hb1 : b < Real.pi := by rw [hb]; linarith
  have hK : Set.Icc a b ⊆ Set.Ioo 0 Real.pi := fun t ht => ⟨ha0.trans_le ht.1, ht.2.trans_lt hb1⟩
  obtain ⟨θm, hθm, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hab) (hHcont.mono hK)
  set μ := H θm with hμ
  have hμ0 : 0 < μ := hHpos _ (hK hθm)
  have hμle : ∀ θ ∈ Set.Icc a b, μ ≤ H θ := fun θ hθ => hmin hθ
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn a b H (hHcont.mono hK) (e * μ) (by positivity)
  -- the cut-off
  let f : ContDiffBump (Real.pi / 2) := ⟨Real.pi / 2 - δ, Real.pi / 2 - δ / 2, by linarith, by linarith⟩
  have hf1 : ∀ θ ∈ Set.Icc δ (Real.pi - δ), f θ = 1 := fun θ hθ => by
    refine f.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -(Real.pi / 2 - δ) ≤ _ ∧ _ ≤ Real.pi / 2 - δ
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hf0 : ∀ θ, θ ∉ Set.Icc a b → f θ = 0 := fun θ hθ => by
    refine f.zero_of_le_dist ?_
    change Real.pi / 2 - δ / 2 ≤ dist θ (Real.pi / 2)
    rw [Real.dist_eq, le_abs]
    by_contra h
    push Not at h
    exact hθ ⟨by rw [ha]; linarith, by rw [hb]; linarith⟩
  have hfd : ContDiff ℝ 1 f := f.contDiff
  set χ := fun θ => f θ * (q.eval θ - e * μ) with hχ
  have hχd : ContDiff ℝ 1 χ := by
    have h1 : ContDiff ℝ 1 fun θ : ℝ => q.eval θ := by
      have h2 := Polynomial.contDiff_aeval (𝕜 := ℝ) q 1
      simpa [Polynomial.coe_aeval_eq_eval] using h2
    exact hfd.mul (h1.sub contDiff_const)
  have hqb : ∀ θ ∈ Set.Icc a b, (1 - 2 * e) * H θ ≤ q.eval θ - e * μ ∧ q.eval θ - e * μ ≤ H θ := fun θ hθ => by
    have h1 := abs_lt.1 (hq θ hθ)
    have h2 := mul_le_mul_of_nonneg_left (hμle θ hθ) he0.le
    exact ⟨by linarith, by linarith⟩
  have he1 : 0 ≤ 1 - 2 * e := by rw [he]; linarith
  have hχb : ∀ θ ∈ Set.Ioo 0 Real.pi, 0 ≤ χ θ ∧ χ θ ≤ H θ := fun θ hθ => by
    by_cases hθ' : θ ∈ Set.Icc a b
    · obtain ⟨h1, h2⟩ := hqb θ hθ'
      have h3 : 0 ≤ q.eval θ - e * μ := (mul_nonneg he1 (hHpos θ hθ).le).trans h1
      exact ⟨mul_nonneg f.nonneg h3, (mul_le_of_le_one_left h3 f.le_one).trans h2⟩
    · simp only [hχ, hf0 θ hθ', zero_mul]
      exact ⟨le_rfl, (hHpos θ hθ).le⟩
  set ψ := fun θ => χ θ * Real.sin θ ^ (2 * k) * adens r θ / omg α β θ with hψ
  -- `ψ = (χ/H) √A`
  have hψ' : ∀ θ ∈ Set.Ioo 0 Real.pi, ψ θ = χ θ / H θ * √(adens r θ) := fun θ hθ => by
    have h1 := omg_pos hα hβ hθ
    have h2 := pow_pos (Real.sin_pos_of_mem_Ioo hθ) (2 * k)
    have h3 := Real.sqrt_pos.2 (adens_pos hr hθ)
    have h4 := Real.sq_sqrt (adens_pos hr hθ).le
    simp only [hψ, hH]
    field_simp
    rw [h4]
  have hratio : ∀ θ ∈ Set.Ioo 0 Real.pi, 0 ≤ χ θ / H θ ∧ χ θ / H θ ≤ 1 := fun θ hθ =>
    ⟨div_nonneg (hχb θ hθ).1 (hHpos θ hθ).le, (div_le_one (hHpos θ hθ)).2 (hχb θ hθ).2⟩
  have hcut : IsCut r α β k ψ χ (_root_.deriv χ) a b := by
    refine ⟨ha0, hab, hb1, fun θ => ((hχd.differentiable one_ne_zero) θ).hasDerivAt, hχd.continuous_deriv le_rfl,
      fun θ hθ => ?_, fun θ _ => rfl, fun θ hθ => ?_, fun θ hθ => ?_⟩
    · have h1 : χ θ = 0 := by simp only [hχ, hf0 θ hθ, zero_mul]
      refine ⟨h1, ?_⟩
      have h2 : χ =ᶠ[𝓝 θ] fun _ => 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hθ] with t ht
        simp only [hχ, hf0 t ht, zero_mul]
      rw [h2.deriv_eq, deriv_const]
    · rw [hψ' θ hθ]
      exact mul_nonneg (hratio θ hθ).1 (Real.sqrt_nonneg _)
    · rw [hψ' θ hθ, mul_pow, Real.sq_sqrt (adens_pos hr hθ).le]
      exact mul_le_of_le_one_left (adens_pos hr hθ).le (pow_le_one₀ (hratio θ hθ).1 (hratio θ hθ).2)
  -- the loss
  have hloss : ∫ θ, (1 - ψ θ ^ 2 / adens r θ) ∂angM ≤ η' := by
    have h1 : ∀ θ ∈ Set.Ioo 0 Real.pi, 1 - ψ θ ^ 2 / adens r θ = 1 - (χ θ / H θ) ^ 2 := fun θ hθ => by
      rw [hψ' θ hθ, mul_pow, Real.sq_sqrt (adens_pos hr hθ).le, mul_div_assoc, div_self (adens_pos hr hθ).ne', mul_one]
    have h2 : ∀ θ ∈ Set.Ioo 0 Real.pi, 1 - (χ θ / H θ) ^ 2 ≤
        (Set.Iio δ ∪ Set.Ioi (Real.pi - δ)).indicator 1 θ + 4 * e := fun θ hθ => by
      by_cases hθ' : θ ∈ Set.Icc δ (Real.pi - δ)
      · have h3 : θ ∈ Set.Icc a b := ⟨by rw [ha]; linarith [hθ'.1], by rw [hb]; linarith [hθ'.2]⟩
        have h4 : 1 - 2 * e ≤ χ θ / H θ := by
          rw [le_div_iff₀ (hHpos θ hθ)]
          simp only [hχ, hf1 θ hθ', one_mul]
          exact (hqb θ h3).1
        have h5 := pow_le_pow_left₀ he1 h4 2
        rw [Set.indicator_of_notMem (by
          rintro (h | h)
          · exact absurd hθ'.1 (not_le.2 h)
          · exact absurd hθ'.2 (not_le.2 h))]
        nlinarith [sq_nonneg e]
      · rw [Set.indicator_of_mem (by
          by_contra h
          rw [Set.mem_union, not_or] at h
          exact hθ' ⟨not_lt.1 h.1, not_lt.1 h.2⟩), Pi.one_apply]
        linarith [sq_nonneg (χ θ / H θ)]
    have hmS : MeasurableSet (Set.Iio δ ∪ Set.Ioi (Real.pi - δ)) := measurableSet_Iio.union measurableSet_Ioi
    have h3 : Integrable (fun θ => (Set.Iio δ ∪ Set.Ioi (Real.pi - δ)).indicator (1 : ℝ → ℝ) θ + 4 * e) angM :=
      ((integrable_const (1 : ℝ)).indicator hmS).add (integrable_const _)
    have h4 : angM.real Set.univ = Real.pi := by
      rw [angM, measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le (by linarith), sub_zero]
    have h5 : angM.real (Set.Iio δ ∪ Set.Ioi (Real.pi - δ)) ≤ 2 * δ := by
      refine (measureReal_union_le _ _).trans ?_
      have a1 : angM.real (Set.Iio δ) = δ := by
        rw [angM, measureReal_restrict_apply measurableSet_Iio,
          show Set.Iio δ ∩ Set.Ioo 0 Real.pi = Set.Ioo 0 δ by
            ext t; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
            exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, by linarith [h.2]⟩⟩,
          Real.volume_real_Ioo_of_le hδ0.le, sub_zero]
      have a2 : angM.real (Set.Ioi (Real.pi - δ)) = δ := by
        rw [angM, measureReal_restrict_apply measurableSet_Ioi,
          show Set.Ioi (Real.pi - δ) ∩ Set.Ioo 0 Real.pi = Set.Ioo (Real.pi - δ) Real.pi by
            ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
            exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by linarith [h.1], h.2⟩⟩,
          Real.volume_real_Ioo_of_le (by linarith)]
        ring
      rw [a1, a2]
      linarith
    have h6 : ∫ θ, (1 - ψ θ ^ 2 / adens r θ) ∂angM ≤
        ∫ θ, ((Set.Iio δ ∪ Set.Ioi (Real.pi - δ)).indicator (1 : ℝ → ℝ) θ + 4 * e) ∂angM := by
      refine integral_mono_of_nonneg (ae_angM.2 (Eventually.of_forall fun θ hθ => ?_)) h3
        (ae_angM.2 (Eventually.of_forall fun θ hθ => ?_))
      · beta_reduce
        rw [h1 θ hθ]
        have := pow_le_one₀ (n := 2) (hratio θ hθ).1 (hratio θ hθ).2
        exact sub_nonneg.2 this
      · beta_reduce
        rw [h1 θ hθ]
        exact h2 θ hθ
    refine h6.trans ?_
    have h8 : Integrable ((Set.Iio δ ∪ Set.Ioi (Real.pi - δ)).indicator (1 : ℝ → ℝ)) angM :=
      (integrable_const (1 : ℝ)).indicator hmS
    rw [integral_add h8 (integrable_const _), integral_indicator_one hmS,
      integral_const, h4, smul_eq_mul]
    have h7 : Real.pi * (4 * e) ≤ η' / 2 := by
      rw [he]
      nlinarith [Real.pi_lt_four]
    rw [hδ] at h5
    linarith
  have hint : Integrable (fun θ => 1 - ψ θ ^ 2 / adens r θ) angM := by
    have hm1 : AEStronglyMeasurable (fun θ => 1 - ψ θ ^ 2 / adens r θ) angM :=
      aestronglyMeasurable_const.sub (((hcut.memLp hα hβ hr).aestronglyMeasurable.pow 2).div₀
        (continuous_adens hr).aestronglyMeasurable)
    refine Integrable.of_bound hm1 1 (ae_angM.2 (Eventually.of_forall fun θ hθ => ?_))
    have h1 := hcut.sq_le θ hθ
    have h2 := adens_pos hr hθ
    have h3 : 0 ≤ ψ θ ^ 2 / adens r θ := by positivity
    have h4 : ψ θ ^ 2 / adens r θ ≤ 1 := (div_le_one h2).2 h1
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  refine ⟨ψ, χ, _, a, b, hcut, hloss.trans ?_, ?_⟩
  · nlinarith
  · have h1 : ∫ θ, (√(adens r θ) - ψ θ) ^ 2 ∂angM ≤ ∫ θ, G * (1 - ψ θ ^ 2 / adens r θ) ∂angM := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun θ => sq_nonneg _) (hint.const_mul G)
        (ae_angM.2 (Eventually.of_forall fun θ hθ => ?_))
      have h2 := adens_pos hr hθ
      have h3 := Real.sq_sqrt h2.le
      obtain ⟨h4, h5⟩ := hratio θ hθ
      set s := χ θ / H θ with hs
      have h9 : ψ θ = s * √(adens r θ) := hψ' θ hθ
      change (√(adens r θ) - ψ θ) ^ 2 ≤ G * (1 - ψ θ ^ 2 / adens r θ)
      rw [h9, mul_pow, h3, mul_div_cancel_right₀ _ h2.ne']
      have h6 : (√(adens r θ) - s * √(adens r θ)) ^ 2 = adens r θ * (1 - s) ^ 2 := by
        rw [show √(adens r θ) - s * √(adens r θ) = √(adens r θ) * (1 - s) by ring, mul_pow, h3]
      rw [h6]
      have h7 : (1 - s) ^ 2 ≤ 1 - s ^ 2 := by nlinarith
      have h8 : 0 ≤ 1 - s ^ 2 := by nlinarith
      exact mul_le_mul (hG θ) h7 (sq_nonneg _) hG0.le
    rw [integral_const_mul] at h1
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left hloss hG0.le
    linarith

end

end ExponentialWindow
