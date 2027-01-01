/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.LocalWindow
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Null polynomials against waves on an interval

The bound of `LocalWindow` is averaged over the centres `x` of the window in an interval `[a, b]`. The
result bounds the integral of `g(cos θ)` against a sum of consecutive waves over `[a, b]`. This is the
end of the proof of Lemma 6 (i) of the written proof.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

theorem integral_swap_of_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} (hf : Continuous (Function.uncurry f)) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ x in a..b, ∫ t in c..d, f x t = ∫ t in c..d, ∫ x in a..b, f x t := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

theorem integral_gwin_ge {τ W : ℝ} (hτ : 0 < τ) (hW : τ ≤ W) : τ / 3 ≤ ∫ t in (-W)..W, gwin τ t := by
  have h1 : ∫ t in (0 : ℝ)..τ, (1 / 3 : ℝ) ≤ ∫ t in (0 : ℝ)..τ, gwin τ t := by
    refine intervalIntegral.integral_mono_on hτ.le (by simp) ((continuous_gwin τ).intervalIntegrable _ _)
      fun t ht => ?_
    have h2 : t ^ 2 / τ ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact pow_le_pow_left₀ ht.1 ht.2 2
    have h3 : Real.exp (-1) ≤ gwin τ t := Real.exp_le_exp.2 (by linarith)
    refine le_trans ?_ h3
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have h4 : ∫ t in (0 : ℝ)..τ, gwin τ t ≤ ∫ t in (-W)..W, gwin τ t := by
    rw [intervalIntegral.integral_of_le hτ.le, intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_mono_set ((continuous_gwin τ).integrableOn_Ioc)
      (Filter.Eventually.of_forall fun _ => (gwin_pos _ _).le)
      (Filter.Eventually.of_forall fun t ht => ⟨by linarith [ht.1], ht.2.trans hW⟩)
  have h5 : ∫ t in (0 : ℝ)..τ, (1 / 3 : ℝ) = τ / 3 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith

theorem integral_gwin_le {τ : ℝ} (hτ : 0 < τ) (W : ℝ) (hW : 0 ≤ W) : ∫ t in (-W)..W, gwin τ t ≤ 2 * τ := by
  have e : gwin τ = fun t => Real.exp (-(1 / τ ^ 2) * t ^ 2) := funext fun t => by
    rw [gwin]
    congr 1
    ring
  have h1 : ∫ t : ℝ, gwin τ t = √(Real.pi / (1 / τ ^ 2)) := by
    rw [e]
    exact integral_gaussian _
  have h2 : Integrable (gwin τ) := by
    rw [e]
    exact integrable_exp_neg_mul_sq (by positivity)
  rw [intervalIntegral.integral_of_le (by linarith)]
  refine (setIntegral_le_integral h2 (Filter.Eventually.of_forall fun _ => (gwin_pos _ _).le)).trans ?_
  rw [h1]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [div_div_eq_mul_div, div_one, mul_pow]
  nlinarith [Real.pi_le_four, sq_nonneg τ]

variable {g : ℝ[X]} {S κ : ℝ → ℝ} {θ₀ ρ κ₀ κ₁ η τ W A G : ℝ} (hw : Win g S κ θ₀ ρ κ₀ κ₁ η τ W A G)

include hw in
/-- **Null polynomials against waves on an interval.** The quantitative form of (5.5). -/
theorem Win.interval_le {p : ℕ} (hg : g.degree < p) (h1 : ∫ θ in (0 : ℝ)..Real.pi, trv g θ ^ 2 ≤ 1)
    {ξ H P : ℝ} {J₀ : ℕ} (hξ1 : ξ - 1 ≤ -H) (hξ2 : H ≤ ξ + J₀) (hξm : ∀ j : ℕ, j ≤ J₀ → |ξ + j| ≤ J₀ + 1)
    (hP1 : ∀ x, |x - θ₀| ≤ ρ → A * Real.exp (1 + G * τ - 2 * Real.pi * κ x * H * τ) ≤ P)
    (hP2 : A * Real.exp (1 + G * τ + 2 * Real.pi * κ₁ * (J₀ + 1) * τ - (W / (2 * τ)) ^ 2) ≤ P)
    {a b : ℝ} (hab : a ≤ b) (ha : θ₀ - ρ / 2 ≤ a) (hb : b ≤ θ₀ + ρ / 2) :
    ‖∫ θ in a..b, (trv g θ : ℂ) * wsum ξ J₀ (S θ)‖ ≤ 2 * J₀ * √W +
      12 * (J₀ * (2 * Real.pi * (J₀ + 1) * η)) + 12 * (W / τ) * P * (20 + 6 * J₀) +
        24 * (W / τ) * (η / κ₀ ^ 2) * (p * κ₁ + (p : ℝ) ^ 2) := by
  have hr := hw.rho
  have hk0 := hw.k0
  have hk1 : 0 < κ₁ := hk0.trans_le hw.k01
  have hτ := hw.tau
  have hτW := hw.tauW
  have hW0 : 0 < W := by linarith
  have hW1 := hw.W1
  have he0 := hw.edge0
  have he1 := hw.edge1
  have hedge : 0 < 1 / (2 * κ₁) := by positivity
  have hP0 : 0 ≤ P := le_trans (mul_nonneg hw.A0 (Real.exp_pos _).le) hP2
  obtain ⟨Y, hY, hYsep⟩ := hw.exists_points
  set F : ℝ → ℂ := fun θ => (trv g θ : ℂ) * wsum ξ J₀ (S θ) with hF
  have hFc : Continuous F := (Complex.continuous_ofReal.comp (continuous_trv g)).mul
    ((continuous_wsum ξ J₀).comp hw.cont)
  have hFn : ∀ θ, ‖F θ‖ ≤ J₀ * |trv g θ| := fun θ => by
    simp only [hF]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_wsum_le _ _ _) (abs_nonneg _)
  have hsub : ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ Real.pi → ∫ θ in c..d, |trv g θ| ≤ √(d - c) := by
    intro c d h2 h3 h4
    refine (integral_abs_le_sqrt (continuous_trv g) h3).trans ?_
    refine mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (le_trans ?_ h1))
    rw [intervalIntegral.integral_of_le h3, intervalIntegral.integral_of_le Real.pi_pos.le]
    exact setIntegral_mono_set (((continuous_trv g).pow 2).integrableOn_Ioc)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun t ht => ⟨by linarith [ht.1], ht.2.trans h4⟩)
  set X := ∫ θ in a..b, F θ with hX
  -- shifting the interval
  have hshort : ∀ c d : ℝ, 0 ≤ c → c ≤ Real.pi → 0 ≤ d → d ≤ Real.pi → |d - c| ≤ W →
      ‖∫ θ in c..d, F θ‖ ≤ J₀ * √W := by
    have hw' : ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ Real.pi → |d - c| ≤ W → ‖∫ θ in c..d, F θ‖ ≤ J₀ * √W := by
      intro c d h2 h3 h4 h5
      refine (intervalIntegral.norm_integral_le_of_norm_le h3 (Filter.Eventually.of_forall fun θ _ => hFn θ)
        ((continuous_const.mul (continuous_trv g).abs).intervalIntegrable _ _)).trans ?_
      rw [intervalIntegral.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ((hsub c d h2 h3 h4).trans (Real.sqrt_le_sqrt ?_)) (Nat.cast_nonneg _)
      exact (le_abs_self _).trans h5
    intro c d h2 h3 h4 h5 h6
    rcases le_total c d with h | h
    · exact hw' c d h2 h h5 h6
    · rw [intervalIntegral.integral_symm, norm_neg]
      exact hw' d c h4 h h3 (by rwa [abs_sub_comm])
  have hshift : ∀ t, |t| ≤ W → ‖(∫ x in a..b, F (x + t)) - X‖ ≤ 2 * (J₀ * √W) := by
    intro t ht
    have ht' := abs_le.1 ht
    have hii : ∀ c d, IntervalIntegrable F volume c d := fun c d => hFc.intervalIntegrable _ _
    have e : (∫ x in a..b, F (x + t)) - X = (∫ θ in b..(b + t), F θ) - ∫ θ in a..(a + t), F θ := by
      rw [intervalIntegral.integral_comp_add_right (fun x => F x), hX,
        ← intervalIntegral.integral_add_adjacent_intervals (hii (a + t) a) (hii a (b + t)),
        ← intervalIntegral.integral_add_adjacent_intervals (hii a b) (hii b (b + t)),
        intervalIntegral.integral_symm a (a + t)]
      ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h2 := hshort b (b + t) (by linarith) (by linarith) (by linarith) (by linarith) (by simpa using ht)
    have h3 := hshort a (a + t) (by linarith) (by linarith) (by linarith) (by linarith) (by simpa using ht)
    linarith
  -- the average over the window
  set Z := ∫ t in (-W)..W, gwin τ t with hZ
  have hZ1 : τ / 3 ≤ Z := integral_gwin_ge hτ (by linarith)
  have hZ2 : Z ≤ 2 * τ := integral_gwin_le hτ W hW0.le
  have hZ0 : 0 < Z := by linarith
  have hgc : Continuous (gwin τ) := continuous_gwin τ
  set Φ : ℝ → ℂ := fun x => ∫ t in (-W)..W, (gwin τ t * trv g (x + t) : ℝ) * wsum ξ J₀ (S (x + t)) with hΦ
  have hΦe : ∀ x, Φ x = ∫ t in (-W)..W, (gwin τ t : ℂ) * F (x + t) := fun x => by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hF]
    push_cast
    ring
  have hswap : ∫ x in a..b, Φ x = ∫ t in (-W)..W, (gwin τ t : ℂ) * ∫ x in a..b, F (x + t) := by
    simp only [hΦe]
    rw [integral_swap_of_continuous (f := fun x t => (gwin τ t : ℂ) * F (x + t)) (by
      exact (Complex.continuous_ofReal.comp (hgc.comp continuous_snd)).mul (hFc.comp (by fun_prop)))
      hab (by linarith)]
    exact intervalIntegral.integral_congr fun t _ => intervalIntegral.integral_const_mul _ _
  have hXc : (Z : ℂ) * X = ∫ t in (-W)..W, (gwin τ t : ℂ) * X := by
    rw [intervalIntegral.integral_mul_const, hZ, intervalIntegral.integral_ofReal]
  have hcF : Continuous fun t => ∫ x in a..b, F (x + t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t x => F (x + t)) (hFc.comp (by fun_prop)) a b
  have hdiff : ‖(∫ x in a..b, Φ x) - Z * X‖ ≤ Z * (2 * (J₀ * √W)) := by
    have s1 : Continuous fun t => (gwin τ t : ℂ) * ∫ x in a..b, F (x + t) :=
      (Complex.continuous_ofReal.comp hgc).mul hcF
    have s2 : Continuous fun t => (gwin τ t : ℂ) * X :=
      (Complex.continuous_ofReal.comp hgc).mul continuous_const
    rw [hswap, hXc, ← intervalIntegral.integral_sub (s1.intervalIntegrable _ _) (s2.intervalIntegrable _ _)]
    have e : Z * (2 * (J₀ * √W)) = ∫ t in (-W)..W, gwin τ t * (2 * (J₀ * √W)) := by
      rw [intervalIntegral.integral_mul_const]
    rw [e]
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) (Filter.Eventually.of_forall
      fun t ht => ?_) ((hgc.mul continuous_const).intervalIntegrable _ _)
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (gwin_pos _ _).le]
    exact mul_le_mul_of_nonneg_left (hshift t (abs_le.2 ⟨ht.1.le, ht.2⟩)) (gwin_pos _ _).le
  -- the pointwise bound
  set L := J₀ * (2 * Real.pi * (J₀ + 1) * η) with hL
  have hL0 : 0 ≤ L := by
    have := hw.eta0
    positivity
  have hYm : ∀ j, Measurable (Set.indicator (Set.Icc (Y j - 2 * W) (Y j + 2 * W))
      (fun _ : ℝ => η / κ₀ * trM g (1 / (2 * κ₁)) (Y j))) := fun j =>
    measurable_const.indicator measurableSet_Icc
  have hYi : ∀ j, IntervalIntegrable (Set.indicator (Set.Icc (Y j - 2 * W) (Y j + 2 * W))
      (fun _ : ℝ => η / κ₀ * trM g (1 / (2 * κ₁)) (Y j))) volume a b := fun j => by
    rw [intervalIntegrable_iff]
    exact (integrableOn_const (by simp)).indicator measurableSet_Icc
  have hNi : IntervalIntegrable (nodeBound g S θ₀ ρ κ₀ κ₁ η W Y) volume a b := by
    have e : nodeBound g S θ₀ ρ κ₀ κ₁ η W Y = ∑ j ∈ phaseInts S θ₀ ρ,
        Set.indicator (Set.Icc (Y j - 2 * W) (Y j + 2 * W))
          (fun _ => η / κ₀ * trM g (1 / (2 * κ₁)) (Y j)) := by
      ext x
      rw [nodeBound, Finset.sum_apply]
    rw [e]
    exact IntervalIntegrable.sum _ fun j _ => hYi j
  have hNint : ∫ x in a..b, nodeBound g S θ₀ ρ κ₀ κ₁ η W Y x ≤
      4 * W * (η / κ₀ * (2 * (p * κ₁ + (p : ℝ) ^ 2))) := by
    unfold nodeBound
    rw [intervalIntegral.integral_finsetSum fun j _ => hYi j]
    have h2 : ∀ j ∈ phaseInts S θ₀ ρ, ∫ x in a..b, Set.indicator (Set.Icc (Y j - 2 * W) (Y j + 2 * W))
        (fun _ => η / κ₀ * trM g (1 / (2 * κ₁)) (Y j)) x ≤
          4 * W * (η / κ₀ * trM g (1 / (2 * κ₁)) (Y j)) := fun j _ => by
      have hc : 0 ≤ η / κ₀ * trM g (1 / (2 * κ₁)) (Y j) :=
        mul_nonneg (div_nonneg hw.eta0 hk0.le) (trM_nonneg g (by positivity) _)
      rw [intervalIntegral.integral_of_le hab]
      refine (setIntegral_le_integral ((integrableOn_const (by simp)).integrable_indicator
        measurableSet_Icc) (Filter.Eventually.of_forall fun x =>
          Set.indicator_nonneg (fun _ _ => hc) x)).trans ?_
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le
        (by linarith)]
      exact le_of_eq (by ring)
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h3 := sum_trM_le (J := phaseInts S θ₀ ρ) (y := Y) (δ := 1 / (2 * κ₁)) hedge
      (fun i hi j hj hij => by
        have := hYsep i hi j hj hij
        rwa [show 2 * (1 / (2 * κ₁)) = 1 / κ₁ by field_simp]) (fun j hj => by
        have := abs_le.1 (hY j hj).1
        constructor <;> linarith) hg (M := 1) zero_le_one (by simpa using h1)
    have h4 : 2 * 1 * ((p : ℝ) / (2 * (1 / (2 * κ₁))) + (p : ℝ) ^ 2) = 2 * (p * κ₁ + (p : ℝ) ^ 2) := by
      field_simp
    rw [h4] at h3
    have := hw.eta0
    gcongr
  have habs : ∀ x, 0 ≤ ∫ t in (-W)..W, gwin τ t * |trv g (x + t)| := fun x =>
    intervalIntegral.integral_nonneg (by linarith) fun t _ => mul_nonneg (gwin_pos _ _).le (abs_nonneg _)
  have hAc : Continuous fun x => ∫ t in (-W)..W, gwin τ t * |trv g (x + t)| :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => gwin τ t * |trv g (x + t)|)
      ((hgc.comp continuous_snd).mul ((continuous_trv g).comp (by fun_prop)).abs) _ _
  have hAint : ∫ x in a..b, ∫ t in (-W)..W, gwin τ t * |trv g (x + t)| ≤ 2 * τ * 2 := by
    rw [integral_swap_of_continuous (f := fun x t => gwin τ t * |trv g (x + t)|)
      ((hgc.comp continuous_snd).mul ((continuous_trv g).comp (by fun_prop)).abs) hab (by linarith)]
    have h2 : ∫ t in (-W)..W, ∫ x in a..b, gwin τ t * |trv g (x + t)| ≤ ∫ t in (-W)..W, gwin τ t * 2 := by
      refine intervalIntegral.integral_mono_on (by linarith) ?_ ((hgc.mul continuous_const).intervalIntegrable
        _ _) fun t ht => ?_
      · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun t x => gwin τ t * |trv g (x + t)|)
          ((hgc.comp continuous_fst).mul ((continuous_trv g).comp (by fun_prop)).abs) _ _).intervalIntegrable _ _
      · rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_add_right (fun x => |trv g x|)]
        refine mul_le_mul_of_nonneg_left ((hsub _ _ (by linarith [ht.1]) (by linarith)
          (by linarith [ht.2])).trans ?_) (gwin_pos _ _).le
        exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_le_four]⟩
    refine h2.trans ?_
    rw [intervalIntegral.integral_mul_const]
    exact mul_le_mul_of_nonneg_right hZ2 (by norm_num)
  have hΦint : ‖∫ x in a..b, Φ x‖ ≤ L * (2 * τ * 2) +
      1 / κ₀ * (4 * W * (η / κ₀ * (2 * (p * κ₁ + (p : ℝ) ^ 2)))) + 4 * (W * P * (20 + 6 * J₀)) := by
    have h2 : ‖∫ x in a..b, Φ x‖ ≤ ∫ x in a..b, (L * (∫ t in (-W)..W, gwin τ t * |trv g (x + t)|) +
        1 / κ₀ * nodeBound g S θ₀ ρ κ₀ κ₁ η W Y x + W * P * (20 + 6 * J₀)) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall fun x hx => ?_)
        ((((continuous_const.mul hAc).intervalIntegrable _ _).add (hNi.const_mul _)).add
          (by simp))
      have hx2 : |x - θ₀| ≤ ρ / 2 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact hw.point_le hY hξ1 hξ2 hξm hx2 (hP1 x (by linarith)) hP2
    refine h2.trans ?_
    have s1 : IntervalIntegrable (fun x => L * ∫ t in (-W)..W, gwin τ t * |trv g (x + t)|) volume a b :=
      (continuous_const.mul hAc).intervalIntegrable _ _
    have s2 : IntervalIntegrable (fun x => 1 / κ₀ * nodeBound g S θ₀ ρ κ₀ κ₁ η W Y x) volume a b :=
      hNi.const_mul _
    rw [intervalIntegral.integral_add (s1.add s2) intervalIntegrable_const,
      intervalIntegral.integral_add s1 s2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    have h3 : (b - a) * (W * P * (20 + 6 * J₀)) ≤ 4 * (W * P * (20 + 6 * J₀)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith [Real.pi_le_four]
    have h4 := mul_le_mul_of_nonneg_left hAint hL0
    have h5 := mul_le_mul_of_nonneg_left hNint (by positivity : 0 ≤ 1 / κ₀)
    linarith
  -- conclusion
  have hη0 := hw.eta0
  set R := L * (2 * τ * 2) + 1 / κ₀ * (4 * W * (η / κ₀ * (2 * (p * κ₁ + (p : ℝ) ^ 2)))) +
    4 * (W * P * (20 + 6 * J₀)) with hR
  have hR0 : 0 ≤ R := by positivity
  have h6 : Z * ‖X‖ ≤ Z * (2 * (J₀ * √W)) + R := by
    have h7 : ‖(Z : ℂ) * X‖ = Z * ‖X‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hZ0.le]
    rw [← h7]
    have h8 := norm_le_norm_sub_add ((Z : ℂ) * X) (∫ x in a..b, Φ x)
    rw [norm_sub_rev] at h8
    linarith
  have h9 : ‖X‖ ≤ 2 * (J₀ * √W) + R / Z := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hZ0]
    linarith
  have h10 : R / Z ≤ R * (3 / τ) := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hR0
    rw [show 3 / τ = (τ / 3)⁻¹ by rw [inv_div]]
    exact inv_anti₀ (by positivity) hZ1
  have h11 : R * (3 / τ) = 12 * L + 12 * (W / τ) * P * (20 + 6 * J₀) +
      24 * (W / τ) * (η / κ₀ ^ 2) * (p * κ₁ + (p : ℝ) ^ 2) := by
    rw [hR]
    field_simp
    ring
  linarith

end

end ExponentialWindow
