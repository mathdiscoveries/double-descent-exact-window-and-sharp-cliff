/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Chebyshev
public import ExponentialWindowDoubleDescentPolynomialRegression.Design
public import ExponentialWindowDoubleDescentPolynomialRegression.Koksma
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Bernstein's inequality in the mean

For a polynomial `g` of degree less than `p` the function `g(cos θ)` is a cosine sum. The integrals of the
squares of its first two derivatives over `[0, π]` are at most `p²` and `p⁴` times the integral of its
square. The values of the derivative at separated points are bounded in the sum. This stands in for (5.4)
of the written proof, in the angle.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

/-- The function `g(cos θ)`. -/
def trv (g : ℝ[X]) (θ : ℝ) : ℝ := g.eval (Real.cos θ)

/-- The first derivative of `g(cos θ)`. -/
def tr1 (g : ℝ[X]) (θ : ℝ) : ℝ := -Real.sin θ * g.derivative.eval (Real.cos θ)

/-- The second derivative of `g(cos θ)`. -/
def tr2 (g : ℝ[X]) (θ : ℝ) : ℝ :=
  Real.sin θ ^ 2 * g.derivative.derivative.eval (Real.cos θ) - Real.cos θ * g.derivative.eval (Real.cos θ)

theorem hasDerivAt_eval_cos (g : ℝ[X]) (θ : ℝ) :
    HasDerivAt (fun θ => g.eval (Real.cos θ)) (-Real.sin θ * g.derivative.eval (Real.cos θ)) θ := by
  have := (g.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
  rw [mul_comm]
  exact this

theorem hasDerivAt_trv (g : ℝ[X]) (θ : ℝ) : HasDerivAt (trv g) (tr1 g θ) θ := hasDerivAt_eval_cos g θ

theorem hasDerivAt_tr1 (g : ℝ[X]) (θ : ℝ) : HasDerivAt (tr1 g) (tr2 g θ) θ := by
  have h := (Real.hasDerivAt_sin θ).fun_neg.fun_mul (hasDerivAt_eval_cos g.derivative θ)
  have e : tr2 g θ = -Real.cos θ * g.derivative.eval (Real.cos θ) +
      -Real.sin θ * (-Real.sin θ * g.derivative.derivative.eval (Real.cos θ)) := by
    unfold tr2
    ring
  rw [e]
  exact h

theorem continuous_trv (g : ℝ[X]) : Continuous (trv g) := g.continuous.comp Real.continuous_cos

theorem continuous_tr1 (g : ℝ[X]) : Continuous (tr1 g) :=
  Real.continuous_sin.neg.mul (g.derivative.continuous.comp Real.continuous_cos)

theorem continuous_tr2 (g : ℝ[X]) : Continuous (tr2 g) :=
  ((Real.continuous_sin.pow 2).mul (g.derivative.derivative.continuous.comp Real.continuous_cos)).sub
    (Real.continuous_cos.mul (g.derivative.continuous.comp Real.continuous_cos))

theorem integral_trv_sq (g : ℝ[X]) :
    ∫ θ in (0 : ℝ)..Real.pi, trv g θ ^ 2 = Real.pi * normSq arcsine g := by
  have h := integral_mul_arcsine fun x => g.eval x ^ 2
  have hpi := Real.pi_pos
  rw [normSq, h]
  field_simp
  rfl

theorem tr2_chebOrth (k : ℕ) (θ : ℝ) : tr2 (chebOrth k) θ = -(k : ℝ) ^ 2 * trv (chebOrth k) θ := by
  rcases eq_or_ne k 0 with h | h
  · subst h
    simp [tr2, trv, chebOrth_zero]
  · have e0 : trv (chebOrth k) = fun θ => √2 * Real.cos (k * θ) := funext fun θ => by
      rw [trv, eval_chebOrth_cos, ite_eq_right h]
    have e1 : tr1 (chebOrth k) = fun θ => -(√2 * k) * Real.sin (k * θ) := funext fun θ => by
      have h1 := hasDerivAt_trv (chebOrth k) θ
      rw [e0] at h1
      have h2 := (((hasDerivAt_id θ).const_mul (k : ℝ)).cos).const_mul √2
      have := h1.unique h2
      rw [this]
      simp
      ring
    have h1 := hasDerivAt_tr1 (chebOrth k) θ
    rw [e1] at h1
    have h2 := (((hasDerivAt_id θ).const_mul (k : ℝ)).sin).const_mul (-(√2 * k))
    rw [h1.unique h2, e0]
    simp
    ring

theorem tr2_comb {p : ℕ} (c : Fin p → ℝ) (θ : ℝ) :
    tr2 (comb chebOrth p c) θ = trv (comb chebOrth p fun k => -(k : ℝ) ^ 2 * c k) θ := by
  have h : tr2 (comb chebOrth p c) θ = ∑ k : Fin p, c k * tr2 (chebOrth k) θ := by
    simp only [tr2, comb_apply, derivative_sum, derivative_mul, derivative_C, zero_mul, zero_add,
      eval_finsetSum, eval_mul, eval_C, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h, trv, comb_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tr2_chebOrth, eval_mul, eval_C, trv]
  ring

/-- The second derivative in the mean. -/
theorem integral_tr2_sq_le {g : ℝ[X]} {p : ℕ} (hg : g.degree < p) :
    ∫ θ in (0 : ℝ)..Real.pi, tr2 g θ ^ 2 ≤ (p : ℝ) ^ 4 * ∫ θ in (0 : ℝ)..Real.pi, trv g θ ^ 2 := by
  obtain ⟨c, rfl⟩ := exists_comb isWeight_arcsine isOrthonormal_chebOrth hg
  simp only [tr2_comb]
  rw [integral_trv_sq, integral_trv_sq, normSq_comb isWeight_arcsine isOrthonormal_chebOrth,
    normSq_comb isWeight_arcsine isOrthonormal_chebOrth, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h : ((k : ℕ) : ℝ) ^ 4 ≤ (p : ℝ) ^ 4 := by
    gcongr
    exact k.2.le
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (c k))]

/-- The first derivative in the mean. -/
theorem integral_tr1_sq_le {g : ℝ[X]} {p : ℕ} (hg : g.degree < p) :
    ∫ θ in (0 : ℝ)..Real.pi, tr1 g θ ^ 2 ≤ (p : ℝ) ^ 2 * ∫ θ in (0 : ℝ)..Real.pi, trv g θ ^ 2 := by
  set I := ∫ θ in (0 : ℝ)..Real.pi, trv g θ ^ 2 with hI
  have hi : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 Real.pi := fun f hf =>
    hf.intervalIntegrable _ _
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := Real.pi)
    (u := trv g) (u' := tr1 g) (v := tr1 g) (v' := tr2 g) (fun θ _ => hasDerivAt_trv g θ)
    (fun θ _ => hasDerivAt_tr1 g θ) (hi _ (continuous_tr1 g)) (hi _ (continuous_tr2 g))
  have e0 : tr1 g 0 = 0 := by simp [tr1]
  have e1 : tr1 g Real.pi = 0 := by simp [tr1]
  rw [e0, e1] at h1
  have h2 := integral_tr2_sq_le hg
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp
    have : g = 0 := by
      rw [← degree_eq_bot]
      exact Nat.WithBot.lt_zero_iff.1 (by simpa using hg)
    simp [this, tr1]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have h3 : ∫ θ in (0 : ℝ)..Real.pi, tr1 g θ ^ 2 = ∫ θ in (0 : ℝ)..Real.pi, -(trv g θ * tr2 g θ) := by
    rw [intervalIntegral.integral_neg, h1]
    simp only [mul_zero, sub_self, zero_sub, neg_neg]
    exact intervalIntegral.integral_congr fun θ _ => by simp only [pow_two]
  have h4 : ∫ θ in (0 : ℝ)..Real.pi, -(trv g θ * tr2 g θ) ≤
      ∫ θ in (0 : ℝ)..Real.pi, ((p : ℝ) ^ 2 / 2 * trv g θ ^ 2 + 1 / (2 * (p : ℝ) ^ 2) * tr2 g θ ^ 2) := by
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      (hi _ ((continuous_trv g).mul (continuous_tr2 g)).neg)
      (hi _ ((((continuous_trv g).pow 2).const_mul _).add (((continuous_tr2 g).pow 2).const_mul _)))
      fun θ _ => ?_
    have h5 : (p : ℝ) ^ 2 / 2 * trv g θ ^ 2 + 1 / (2 * (p : ℝ) ^ 2) * tr2 g θ ^ 2 +
        trv g θ * tr2 g θ = (p * trv g θ + tr2 g θ / p) ^ 2 / 2 := by
      field_simp
      ring
    have h6 : 0 ≤ (p * trv g θ + tr2 g θ / p) ^ 2 / 2 := by positivity
    linarith
  rw [h3]
  refine h4.trans ?_
  have s1 : Continuous fun θ => (p : ℝ) ^ 2 / 2 * trv g θ ^ 2 := continuous_const.mul ((continuous_trv g).pow 2)
  have s2 : Continuous fun θ => 1 / (2 * (p : ℝ) ^ 2) * tr2 g θ ^ 2 :=
    continuous_const.mul ((continuous_tr2 g).pow 2)
  rw [intervalIntegral.integral_add (hi _ s1) (hi _ s2), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have h7 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (2 * (p : ℝ) ^ 2))
  have h8 : 1 / (2 * (p : ℝ) ^ 2) * ((p : ℝ) ^ 4 * I) = (p : ℝ) ^ 2 / 2 * I := by
    field_simp
  rw [h8] at h7
  linarith

theorem integral_abs_le_sqrt {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) :
    ∫ θ in a..b, |f θ| ≤ √(b - a) * √(∫ θ in a..b, f θ ^ 2) := by
  have hI : 0 ≤ ∫ θ in a..b, f θ ^ 2 := intervalIntegral.integral_nonneg hab fun θ _ => sq_nonneg _
  have hJ : 0 ≤ ∫ θ in a..b, |f θ| := intervalIntegral.integral_nonneg hab fun θ _ => abs_nonneg _
  set I := ∫ θ in a..b, f θ ^ 2 with hIdef
  set J := ∫ θ in a..b, |f θ| with hJdef
  have key : J ^ 2 ≤ (b - a) * I := by
    have h : ∀ c : ℝ, 0 ≤ (b - a) * c ^ 2 - 2 * c * J + I := fun c => by
      have h1 : 0 ≤ ∫ θ in a..b, (c - |f θ|) ^ 2 :=
        intervalIntegral.integral_nonneg hab fun θ _ => sq_nonneg _
      have h2 : ∫ θ in a..b, (c - |f θ|) ^ 2 = (b - a) * c ^ 2 - 2 * c * J + I := by
        have e : (fun θ => (c - |f θ|) ^ 2) = fun θ => (c ^ 2 - 2 * c * |f θ|) + f θ ^ 2 := by
          ext θ
          rw [← sq_abs (f θ)]
          ring
        have s1 : Continuous fun θ => c ^ 2 - 2 * c * |f θ| := by fun_prop
        have s2 : Continuous fun θ => f θ ^ 2 := hf.pow 2
        rw [e, intervalIntegral.integral_add (s1.intervalIntegrable _ _) (s2.intervalIntegrable _ _),
          intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
      linarith
    rcases hab.eq_or_lt with h0 | h0
    · have : J = 0 := by rw [hJdef, h0, intervalIntegral.integral_same]
      rw [this, h0]
      simp
    · have h1 := h (J / (b - a))
      have h2 : 0 < b - a := sub_pos.2 h0
      have h3 : (b - a) * (J / (b - a)) ^ 2 - 2 * (J / (b - a)) * J + I = I - J ^ 2 / (b - a) := by
        field_simp
        ring
      rw [h3, sub_nonneg, div_le_iff₀ h2] at h1
      linarith
  rw [← Real.sqrt_mul (by linarith)]
  exact Real.le_sqrt_of_sq_le key

/-- A bound for the derivative on the interval of radius `δ` about `y`, by integrals. -/
def trM (g : ℝ[X]) (δ y : ℝ) : ℝ :=
  1 / (2 * δ) * (∫ θ in (y - δ)..(y + δ), |tr1 g θ|) + ∫ θ in (y - δ)..(y + δ), |tr2 g θ|

theorem trM_nonneg (g : ℝ[X]) {δ : ℝ} (hδ : 0 < δ) (y : ℝ) : 0 ≤ trM g δ y :=
  add_nonneg (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith)
    fun _ _ => abs_nonneg _)) (intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _)

theorem abs_tr1_le (g : ℝ[X]) {δ y ζ : ℝ} (hδ : 0 < δ) (hζ : |ζ - y| ≤ δ) : |tr1 g ζ| ≤ trM g δ y := by
  have hζ' := abs_le.1 hζ
  set K := ∫ θ in (y - δ)..(y + δ), |tr2 g θ| with hK
  have h1 : ∀ t ∈ Set.Icc (y - δ) (y + δ), |tr1 g ζ| ≤ |tr1 g t| + K := fun t ht => by
    have h2 : ∫ θ in t..ζ, tr2 g θ = tr1 g ζ - tr1 g t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hasDerivAt_tr1 g θ)
        ((continuous_tr2 g).intervalIntegrable _ _)
    have h3 : |∫ θ in t..ζ, tr2 g θ| ≤ K := by
      refine (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := tr2 g) (μ := volume)).trans ?_
      rw [hK, intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_mono_set ((continuous_tr2 g).abs.integrableOn_Ioc)
        (Filter.Eventually.of_forall fun _ => abs_nonneg _) (Filter.Eventually.of_forall ?_)
      intro s hs
      rcases le_total t ζ with h | h
      · rw [Set.uIoc_of_le h] at hs
        exact ⟨by linarith [hs.1, ht.1], by linarith [hs.2]⟩
      · rw [Set.uIoc_of_ge h] at hs
        exact ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
    rw [h2] at h3
    have := abs_sub_abs_le_abs_sub (tr1 g ζ) (tr1 g t)
    linarith
  have h4 : ∫ t in (y - δ)..(y + δ), |tr1 g ζ| ≤ ∫ t in (y - δ)..(y + δ), (|tr1 g t| + K) :=
    intervalIntegral.integral_mono_on (by linarith) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (((continuous_tr1 g).abs.add continuous_const).intervalIntegrable _ _) h1
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add
    ((continuous_tr1 g).abs.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at h4
  have h5 : y + δ - (y - δ) = 2 * δ := by ring
  rw [h5] at h4
  rw [trM, ← hK]
  have h6 : 1 / (2 * δ) * (∫ θ in (y - δ)..(y + δ), |tr1 g θ|) + K =
      ((∫ θ in (y - δ)..(y + δ), |tr1 g θ|) + 2 * δ * K) / (2 * δ) := by
    field_simp
  rw [h6, le_div_iff₀ (by positivity)]
  linarith

/-- The value at a point near a zero. -/
theorem abs_trv_le (g : ℝ[X]) {δ y ζ : ℝ} (hδ : 0 < δ) (hy : trv g y = 0) (hζ : |ζ - y| ≤ δ) :
    |trv g ζ| ≤ |ζ - y| * trM g δ y := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := trv g) (f' := tr1 g)
    (s := Set.uIcc y ζ) (C := trM g δ y) (fun t _ => (hasDerivAt_trv g t).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      refine abs_tr1_le g hδ ?_
      have := Set.abs_sub_left_of_mem_uIcc ht
      exact this.trans hζ) (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [hy, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm] at h
  exact h

theorem sum_integral_le {ι : Type*} {J : Finset ι} {y : ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → 2 * δ ≤ |y i - y j|)
    (hy : ∀ j ∈ J, 0 ≤ y j - δ ∧ y j + δ ≤ Real.pi) {f : ℝ → ℝ} (hf : Continuous f) :
    ∑ j ∈ J, ∫ θ in (y j - δ)..(y j + δ), |f θ| ≤ ∫ θ in (0 : ℝ)..Real.pi, |f θ| := by
  have h1 : ∑ j ∈ J, ∫ θ in (y j - δ)..(y j + δ), |f θ| =
      ∫ θ in ⋃ j ∈ J, Set.Ioc (y j - δ) (y j + δ), |f θ| := by
    rw [integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) ?_ fun j _ => hf.abs.integrableOn_Ioc]
    · exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_of_le (by linarith)
    · intro i hi j hj hij
      refine Set.disjoint_left.2 fun t h2 h3 => ?_
      have h4 := hsep i hi j hj hij
      rcases le_abs'.1 h4 with h5 | h5
      · linarith [h2.2, h3.1]
      · linarith [h2.1, h3.2]
  rw [h1, intervalIntegral.integral_of_le Real.pi_pos.le]
  refine setIntegral_mono_set hf.abs.integrableOn_Ioc (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (Filter.Eventually.of_forall ?_)
  intro t ht
  simp only [Set.mem_iUnion] at ht
  obtain ⟨j, hj, h2⟩ := ht
  exact ⟨by linarith [h2.1, (hy j hj).1], h2.2.trans (hy j hj).2⟩

/-- **The derivative at separated points.** -/
theorem sum_trM_le {ι : Type*} {J : Finset ι} {y : ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → 2 * δ ≤ |y i - y j|)
    (hy : ∀ j ∈ J, 0 ≤ y j - δ ∧ y j + δ ≤ Real.pi) {g : ℝ[X]} {p : ℕ} (hg : g.degree < p)
    {M : ℝ} (hM : 0 ≤ M) (h : ∫ θ in (0 : ℝ)..Real.pi, trv g θ ^ 2 ≤ M ^ 2) :
    ∑ j ∈ J, trM g δ (y j) ≤ 2 * M * (p / (2 * δ) + (p : ℝ) ^ 2) := by
  have hpi : √(Real.pi - 0) ≤ 2 := by
    rw [sub_zero]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_le_four]⟩
  have a1 : ∫ θ in (0 : ℝ)..Real.pi, |tr1 g θ| ≤ 2 * (p * M) := by
    refine (integral_abs_le_sqrt (continuous_tr1 g) Real.pi_pos.le).trans ?_
    refine mul_le_mul hpi (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) (Real.sqrt_nonneg _) (by norm_num)
    refine (integral_tr1_sq_le hg).trans ?_
    rw [mul_pow]
    gcongr
  have a2 : ∫ θ in (0 : ℝ)..Real.pi, |tr2 g θ| ≤ 2 * ((p : ℝ) ^ 2 * M) := by
    refine (integral_abs_le_sqrt (continuous_tr2 g) Real.pi_pos.le).trans ?_
    refine mul_le_mul hpi (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) (Real.sqrt_nonneg _) (by norm_num)
    refine (integral_tr2_sq_le hg).trans ?_
    rw [mul_pow, ← pow_mul]
    gcongr
  simp only [trM]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have b1 := (sum_integral_le hδ hsep hy (continuous_tr1 g)).trans a1
  have b2 := (sum_integral_le hδ hsep hy (continuous_tr2 g)).trans a2
  refine (add_le_add (mul_le_mul_of_nonneg_left b1 (by positivity)) b2).trans (le_of_eq ?_)
  field_simp

end

end ExponentialWindow
