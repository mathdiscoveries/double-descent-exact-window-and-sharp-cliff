/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.NodeLimits
public import ExponentialWindowDoubleDescentPolynomialRegression.Stability
public import ExponentialWindowDoubleDescentPolynomialRegression.PolyBounds
public import ExponentialWindowDoubleDescentPolynomialRegression.Fit

/-!
# Lemma 5: the interpolants at one node

Let `p_n/n → γ`, let `γ/r(x₀) ≥ 1`, and let the nodes `x_{i_n}` tend to `x₀ ∈ (-1, 1)`. A combination of a
few kernels gives a polynomial that is nearly `1` at `x_{i_n}` and nearly `0` at the other nodes, and
`n` times its squared norm is close to `(w/ρ)(x₀) v(γ/r(x₀))`. By duality `n` times the squared norm of
the exact interpolant is not much smaller. This file has the limits of the combinations; the two
statements are `exists_local_interp` and `local_lower` in `LocalInterp.lean`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-- A linear combination of kernels. -/
def ckSum (p : ℕ) (J : Finset ℤ) (u : ℤ → ℝ) (θ : ℤ → ℝ) : ℝ[X] := ∑ j ∈ J, u j • ck p (θ j)

theorem degree_ckSum_lt (p : ℕ) (J : Finset ℤ) (u : ℤ → ℝ) (θ : ℤ → ℝ) :
    (ckSum p J u θ).degree < p :=
  (Submodule.sum_mem (Polynomial.degreeLT ℝ p) fun j _ =>
    Submodule.smul_mem _ _ (Polynomial.mem_degreeLT.2 (degree_ck_lt p (θ j)))) |>
      Polynomial.mem_degreeLT.1

theorem eval_ckSum (p : ℕ) (J : Finset ℤ) (u : ℤ → ℝ) (θ : ℤ → ℝ) (y : ℝ) :
    (ckSum p J u θ).eval y = ∑ j ∈ J, u j * (ck p (θ j)).eval y := by
  rw [ckSum, eval_finsetSum]
  simp only [eval_smul, smul_eq_mul]

theorem form_ckSum {p : ℕ} (J : Finset ℤ) (u : ℤ → ℝ) (θ : ℤ → ℝ) {q : ℝ[X]} (hq : q.degree < p) :
    form arcsine isWeight_arcsine (ckSum p J u θ) q = ∑ j ∈ J, u j * q.eval (Real.cos (θ j)) := by
  rw [ckSum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, LinearMap.smul_apply, form_ck hq, smul_eq_mul]

theorem normSq_ckSum (p : ℕ) (J : Finset ℤ) (u : ℤ → ℝ) (θ : ℤ → ℝ) :
    normSq arcsine (ckSum p J u θ) =
      ∑ k ∈ J, ∑ j ∈ J, u k * u j * (ck p (θ j)).eval (Real.cos (θ k)) := by
  rw [normSq_eq_form isWeight_arcsine, form_ckSum J u θ (degree_ckSum_lt p J u θ)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_ckSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The Cauchy-Schwarz inequality for two weights `a`, `b` and a function `c` with `c² ≤ a b`. -/
theorem sq_integral_le {f g : ℝ → ℝ} {a b c : ℝ → ℝ} (ha : IntervalIntegrable (fun y => f y ^ 2 * a y)
    volume (-1) 1) (hb : IntervalIntegrable (fun y => g y ^ 2 * b y) volume (-1) 1)
    (hc : IntervalIntegrable (fun y => f y * g y * c y) volume (-1) 1)
    (h : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, 0 < a y ∧ 0 ≤ b y ∧ c y ^ 2 ≤ a y * b y) :
    (∫ y in (-1 : ℝ)..1, f y * g y * c y) ^ 2 ≤
      (∫ y in (-1 : ℝ)..1, f y ^ 2 * a y) * ∫ y in (-1 : ℝ)..1, g y ^ 2 * b y := by
  set A := ∫ y in (-1 : ℝ)..1, f y ^ 2 * a y with hA
  set B := ∫ y in (-1 : ℝ)..1, g y ^ 2 * b y with hB
  set I := ∫ y in (-1 : ℝ)..1, f y * g y * c y with hI
  have key : ∀ t : ℝ, 0 ≤ A * (t * t) + (-2 * I) * t + B := fun t => by
    have h1 : 0 ≤ ∫ y in (-1 : ℝ)..1, (t * t * (f y ^ 2 * a y) + (-2 * t) * (f y * g y * c y) +
        g y ^ 2 * b y) := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict (by norm_num) ?_
      refine (ae_restrict_iff' measurableSet_Icc).2 ?_
      have h2 : ∀ᵐ y : ℝ, y ≠ -1 := by simp [ae_iff]
      have h3 : ∀ᵐ y : ℝ, y ≠ 1 := by simp [ae_iff]
      filter_upwards [h2, h3] with y h2 h3 hy
      obtain ⟨a1, a2, a3⟩ := h y ⟨lt_of_le_of_ne hy.1 h2.symm, lt_of_le_of_ne hy.2 h3⟩
      change (0 : ℝ) ≤ _
      have h4 : 0 ≤ (t * f y * a y - g y * c y) ^ 2 := sq_nonneg _
      have h5 : 0 ≤ g y ^ 2 * (a y * b y - c y ^ 2) := mul_nonneg (sq_nonneg _) (by linarith)
      have h6 : a y * (t * t * (f y ^ 2 * a y) + (-2 * t) * (f y * g y * c y) + g y ^ 2 * b y) =
          (t * f y * a y - g y * c y) ^ 2 + g y ^ 2 * (a y * b y - c y ^ 2) := by ring
      have h7 : 0 ≤ a y * (t * t * (f y ^ 2 * a y) + (-2 * t) * (f y * g y * c y) +
        g y ^ 2 * b y) := by rw [h6]; positivity
      exact nonneg_of_mul_nonneg_right h7 a1
    rw [intervalIntegral.integral_add ((ha.const_mul _).add (hc.const_mul _)) hb,
      intervalIntegral.integral_add (ha.const_mul _) (hc.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
    linarith
  have := discrim_le_zero key
  rw [discrim] at this
  linarith

section

variable {r : ℝ → ℝ} (hr : IsDesign r) {closed : Bool} {x : ∀ n : ℕ, Fin n → ℝ}
  (hx : ∀ n, 2 ≤ n → IsNodes r closed n (x n)) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (-1 : ℝ) 1) {i : ℕ → ℕ}
  (hi : Tendsto (fun n => level closed n (i n)) atTop (𝓝 (cdf r x₀))) {p : ℕ → ℕ} {γ : ℝ}
  (hp : Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 γ)) (hp1 : ∀ᶠ n in atTop, 1 ≤ p n)

/-- The combination of kernels at the nodes near `x_{i_n}`. -/
def ckAt (x : ∀ n : ℕ, Fin n → ℝ) (i p : ℕ → ℕ) (J : Finset ℤ) (u : ℤ → ℝ) (n : ℕ) : ℝ[X] :=
  ckSum (p n) J u fun j => Real.arccos (atZ (x n) (i n + j))

include hr hx hx₀ hi hp hp1

theorem tendsto_eval_ckAt (J : Finset ℤ) (u : ℤ → ℝ) (k : ℤ) :
    Tendsto (fun n : ℕ => (ckAt x i p J u n).eval (atZ (x n) (i n + k)) / n) atTop
      (𝓝 (∑ j ∈ J, u j * (r x₀ * tz (γ / r x₀) (j - k)))) := by
  have h := tendsto_finsetSum J fun j _ =>
    (tendsto_gram hr hx hx₀ hi hp hp1 j k).const_mul (u j)
  refine h.congr fun n => ?_
  rw [ckAt, eval_ckSum, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem tendsto_normSq_ckAt (J : Finset ℤ) (u : ℤ → ℝ) :
    Tendsto (fun n : ℕ => normSq arcsine (ckAt x i p J u n) / n) atTop
      (𝓝 (r x₀ * ∑ k ∈ J, ∑ j ∈ J, u k * u j * tz (γ / r x₀) (j - k))) := by
  have h := tendsto_finsetSum J fun k _ => tendsto_finsetSum J fun j _ =>
    (tendsto_gram hr hx hx₀ hi hp hp1 j k).const_mul (u k * u j)
  have hcos : ∀ᶠ n in atTop, ∀ k ∈ J,
      Real.cos (Real.arccos (atZ (x n) (i n + k))) = atZ (x n) (i n + k) :=
    (Finset.eventually_all J).2 fun k _ =>
      (cdf_atZ hr hx hx₀ hi k).mono fun n hn => Real.cos_arccos hn.1.1 hn.1.2
  refine (h.congr' ?_).trans (le_of_eq ?_)
  · filter_upwards [hcos] with n h1
    rw [ckAt, normSq_ckSum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h1 k hk]
    ring
  · congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- The bound away from `x₀`. -/
theorem abs_ckAt_far (J : Finset ℤ) (u : ℤ → ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ᶠ n : ℕ in atTop, ∀ y ∈ Set.Icc (-1 : ℝ) 1, δ ≤ |y - x₀| → |(ckAt x i p J u n).eval y| ≤ B := by
  have hpi := Real.pi_pos
  refine ⟨∑ j ∈ J, |u j| * (2 * Real.pi / δ), by positivity, ?_⟩
  have hθ : ∀ᶠ n in atTop, ∀ j ∈ J,
      |Real.arccos (atZ (x n) (i n + j)) - Real.arccos x₀| < δ / 2 :=
    (Finset.eventually_all J).2 fun j _ => by
      have := (Real.continuous_arccos.tendsto _).comp (tendsto_atZ hr hx hx₀ hi j)
      exact this.eventually (Metric.ball_mem_nhds _ (half_pos hδ))
  filter_upwards [hθ, hp1] with n h1 h2 y hy hyδ
  rw [ckAt, eval_ckSum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h3 : δ ≤ |Real.arccos y - Real.arccos x₀| := by
    refine hyδ.trans ?_
    conv_lhs => rw [← Real.cos_arccos hy.1 hy.2, ← Real.cos_arccos hx₀.1.le hx₀.2.le]
    exact Real.abs_cos_sub_cos_le _ _
  have h4 : δ / 2 ≤ |Real.arccos (atZ (x n) (i n + j)) - Real.arccos y| := by
    have h5 := abs_sub_abs_le_abs_sub (Real.arccos y - Real.arccos x₀)
      (Real.arccos (atZ (x n) (i n + j)) - Real.arccos x₀)
    rw [sub_sub_sub_cancel_right, abs_sub_comm (Real.arccos y) (Real.arccos (atZ _ _))] at h5
    linarith [h1 j hj]
  have h5 := abs_eval_ck_le h2 (θ := Real.arccos (atZ (x n) (i n + j))) (θ' := Real.arccos y)
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    (fun h => by rw [h, sub_self, abs_zero] at h4; linarith)
  rw [Real.cos_arccos hy.1 hy.2] at h5
  refine h5.trans ?_
  calc Real.pi / |Real.arccos (atZ (x n) (i n + j)) - Real.arccos y| ≤ Real.pi / (δ / 2) := by gcongr
    _ = _ := by field_simp

/-- The squared norm for a weight `g η` with `g` bounded, and continuous at `x₀`. -/
theorem tendsto_norm_weight (J : Finset ℤ) (u : ℤ → ℝ) {g : ℝ → ℝ} {G : ℝ}
    (hg : ContinuousOn g (Set.Ioo (-1) 1)) (hG : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, |g y| ≤ G) :
    Tendsto (fun n : ℕ => (∫ y in (-1 : ℝ)..1, (ckAt x i p J u n).eval y ^ 2 * (g y * arcsine y)) / n)
      atTop (𝓝 (g x₀ * (r x₀ * ∑ k ∈ J, ∑ j ∈ J, u k * u j * tz (γ / r x₀) (j - k)))) := by
  set Q := r x₀ * ∑ k ∈ J, ∑ j ∈ J, u k * u j * tz (γ / r x₀) (j - k) with hQ
  have hQn := tendsto_normSq_ckAt hr hx hx₀ hi hp hp1 J u
  rw [← hQ] at hQn
  have hQ0 : 0 ≤ Q := by
    refine ge_of_tendsto' hQn fun n => div_nonneg ?_ (Nat.cast_nonneg _)
    exact normSq_nonneg_of_comb isWeight_arcsine isOrthonormal_chebOrth (degree_ckSum_lt _ J u _)
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG x₀ hx₀)
  have hii : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ioo (-1) 1) → ∀ C : ℝ, (∀ y ∈ Set.Ioo (-1 : ℝ) 1,
      |f y| ≤ C) → IntervalIntegrable (fun y => f y * arcsine y) volume (-1) 1 := fun f hf C hC => by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
    have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1 intervalIntegrable_arcsine
    refine h1.bdd_mul (c := C) (hf.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy using hC y hy
  have hpoly : ∀ q : ℝ[X], ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ioo (-1) 1) → (∀ C : ℝ,
      (∀ y ∈ Set.Ioo (-1 : ℝ) 1, |f y| ≤ C) →
        IntervalIntegrable (fun y => q.eval y ^ 2 * (f y * arcsine y)) volume (-1) 1) := fun q f hf C hC =>
    (hii f hf C hC).continuousOn_mul (q.continuous.pow 2).continuousOn
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' := ε / (4 * (Q + 1) + 4 * |g x₀| + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hcont : ContinuousAt g x₀ := hg.continuousAt (Ioo_mem_nhds hx₀.1 hx₀.2)
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1 hcont ε' hε'0
  obtain ⟨B, hB, hfar⟩ := abs_ckAt_far hr hx hx₀ hi hp hp1 J u hδ
  have h3 := hinv.const_mul (2 * G * B ^ 2)
  rw [mul_zero] at h3
  have hev : ∀ᶠ n : ℕ in atTop, dist ((∫ y in (-1 : ℝ)..1,
      (ckAt x i p J u n).eval y ^ 2 * (g y * arcsine y)) / n) (g x₀ * Q) < ε := by
    filter_upwards [hfar, hQn.eventually (Metric.ball_mem_nhds _ (lt_min one_pos hε'0)),
      h3.eventually_lt_const (half_pos hε), eventually_gt_atTop 0] with n a1 a2 a3 hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    set q := ckAt x i p J u n with hq
    rw [Real.dist_eq, lt_min_iff] at a2
    have hI1 := hpoly q g hg G hG
    have hI2 : IntervalIntegrable (fun y => q.eval y ^ 2 * arcsine y) volume (-1) 1 :=
      intervalIntegrable_arcsine.continuousOn_mul (q.continuous.pow 2).continuousOn
    have h4 : |∫ y in (-1 : ℝ)..1, (q.eval y ^ 2 * (g y * arcsine y) -
        g x₀ * (q.eval y ^ 2 * arcsine y))| ≤ ε' * normSq arcsine q + 2 * G * B ^ 2 := by
      have h5 : ∫ y in (-1 : ℝ)..1, (ε' * (q.eval y ^ 2 * arcsine y) + 2 * G * B ^ 2 * arcsine y) =
          ε' * normSq arcsine q + 2 * G * B ^ 2 := by
        rw [intervalIntegral.integral_add (hI2.const_mul _) (intervalIntegrable_arcsine.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_arcsine,
          mul_one]
        rfl
      rw [← h5]
      refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans
        (intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) (hI1.sub (hI2.const_mul _)).abs
          ((hI2.const_mul _).add (intervalIntegrable_arcsine.const_mul _)) fun y hy => ?_)
      have b0 := (arcsine_pos hy).le
      have b1 : q.eval y ^ 2 * (g y * arcsine y) - g x₀ * (q.eval y ^ 2 * arcsine y) =
          (g y - g x₀) * (q.eval y ^ 2 * arcsine y) := by ring
      have b2 : 0 ≤ q.eval y ^ 2 * arcsine y := by positivity
      rw [b1, abs_mul, abs_of_nonneg b2]
      by_cases hyδ : |y - x₀| < δ
      · have b3 := hδg (x := y) (by rwa [Real.dist_eq])
        rw [Real.dist_eq] at b3
        have b4 := mul_le_mul_of_nonneg_right b3.le b2
        have b5 : 0 ≤ 2 * G * B ^ 2 * arcsine y := by positivity
        linarith
      · have b3 := a1 y (Set.Ioo_subset_Icc_self hy) (not_lt.1 hyδ)
        have b4 : |g y - g x₀| ≤ 2 * G := by
          have := abs_sub (g y) (g x₀)
          linarith [hG y hy, hG x₀ hx₀]
        have b5 : q.eval y ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) b3 2
        calc _ ≤ 2 * G * (B ^ 2 * arcsine y) := by gcongr
          _ ≤ _ := by nlinarith [mul_nonneg hε'0.le b2]
    rw [intervalIntegral.integral_sub hI1 (hI2.const_mul _), intervalIntegral.integral_const_mul] at h4
    change |_ - g x₀ * normSq arcsine q| ≤ _ at h4
    rw [Real.dist_eq]
    set I := ∫ y in (-1 : ℝ)..1, q.eval y ^ 2 * (g y * arcsine y) with hI
    set N := normSq arcsine q with hN
    have h5 : I / n - g x₀ * Q = (I - g x₀ * N) / n + g x₀ * (N / n - Q) := by field_simp; ring
    rw [h5]
    have h6 : |(I - g x₀ * N) / n| ≤ ε' * (N / n) + 2 * G * B ^ 2 * (1 / n) := by
      rw [abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
      refine h4.trans (le_of_eq ?_)
      field_simp
    have h7 : N / n ≤ Q + 1 := by linarith [(abs_lt.1 a2.1).2]
    have h8 : |g x₀ * (N / n - Q)| ≤ |g x₀| * ε' := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left a2.2.le (abs_nonneg _)
    have h9 : ε' * (N / n) ≤ ε' * (Q + 1) := by gcongr
    have h10 : ε' * (4 * (Q + 1) + 4 * |g x₀| + 1) = ε := by
      rw [hε']
      exact div_mul_cancel₀ _ (by positivity)
    calc _ ≤ _ := abs_add_le _ _
      _ < ε := by nlinarith
  exact Filter.eventually_atTop.1 hev

end

end ExponentialWindow
