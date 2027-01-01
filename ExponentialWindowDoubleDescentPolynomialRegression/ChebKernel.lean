/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.InghamSet
public import ExponentialWindowDoubleDescentPolynomialRegression.Chebyshev
public import ExponentialWindowDoubleDescentPolynomialRegression.Fit

/-!
# The reproducing kernel of the arcsine weight

The written proof uses the reproducing kernel of the weight `w` and the asymptotic formula of Darboux and
Szegő for the Jacobi polynomials. Lean uses the kernel of the arcsine weight, which is a sum of two
Dirichlet kernels. The facts are the ones of (4.1), (J2) and (J3).
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-- The reproducing kernel of the arcsine weight for degrees less than `p`, at the point `cos θ`. -/
def ck (p : ℕ) (θ : ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range p, C ((chebOrth k).eval (Real.cos θ)) * chebOrth k

theorem ck_eq_comb (p : ℕ) (θ : ℝ) :
    ck p θ = comb chebOrth p fun k => (chebOrth k).eval (Real.cos θ) := by
  rw [ck, comb_apply, Finset.sum_range]

theorem degree_ck_lt (p : ℕ) (θ : ℝ) : (ck p θ).degree < p := by
  rw [ck_eq_comb]
  exact degree_comb_lt isOrthonormal_chebOrth _

/-- The reproducing property. -/
theorem form_ck {p : ℕ} {q : ℝ[X]} (hq : q.degree < p) (θ : ℝ) :
    form arcsine isWeight_arcsine (ck p θ) q = q.eval (Real.cos θ) := by
  obtain ⟨c, rfl⟩ := exists_comb isWeight_arcsine isOrthonormal_chebOrth hq
  rw [ck_eq_comb, form_comb isWeight_arcsine isOrthonormal_chebOrth, comb_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_mul, eval_C, mul_comm]

/-- The Dirichlet kernel `1 + 2 ∑_{0<k<p} cos(k u)`. -/
def dirK (p : ℕ) (u : ℝ) : ℝ := ingK 0 p u

theorem dirK_neg (p : ℕ) (u : ℝ) : dirK p (-u) = dirK p u := by
  simp only [dirK, ingK, mul_neg, Real.cos_neg]

theorem dirK_zero {p : ℕ} (hp : 1 ≤ p) : dirK p 0 = 2 * p - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  simp only [dirK, ingK, mul_zero, Real.cos_zero, mul_one]
  rw [Finset.sum_range_succ']
  simp
  ring

theorem dirK_mul_sin {p : ℕ} (hp : 1 ≤ p) {u : ℝ} (hu : Real.sin (u / 2) ≠ 0) :
    dirK p u * Real.sin (u / 2) = Real.sin ((p - 1 / 2) * u) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have h := ingK_closed 0 m u
  simp only [mul_zero, Real.cos_zero, one_mul] at h
  have h1 : Real.cos u - 1 = -2 * Real.sin (u / 2) ^ 2 := by
    have := Real.cos_two_mul (u / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at this
    have h2 := Real.sin_sq_add_cos_sq (u / 2)
    linarith
  have h2 : Real.cos ((m + 1) * u) - Real.cos (m * u) =
      -2 * Real.sin ((((m + 1 : ℕ) : ℝ) - 1 / 2) * u) * Real.sin (u / 2) := by
    rw [Real.cos_sub_cos]
    push_cast
    congr 2
    · congr 2; ring
    · ring
  rw [h1, h2] at h
  have h3 : -2 * Real.sin (u / 2) ≠ 0 := by simpa using hu
  refine mul_right_cancel₀ h3 ?_
  rw [dirK]
  linear_combination h

theorem abs_dirK_le {p : ℕ} (hp : 1 ≤ p) {u : ℝ} (hu : Real.sin (u / 2) ≠ 0) :
    |dirK p u| ≤ 1 / |Real.sin (u / 2)| := by
  rw [le_div_iff₀ (abs_pos.2 hu), ← abs_mul, dirK_mul_sin hp hu]
  exact Real.abs_sin_le_one _

theorem eval_ck (p : ℕ) (θ θ' : ℝ) :
    (ck p θ).eval (Real.cos θ') = (dirK p (θ - θ') + dirK p (θ + θ')) / 2 := by
  rw [ck, eval_finsetSum, dirK, dirK, ingK, ingK, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_mul, eval_C, eval_chebOrth_cos, eval_chebOrth_cos, mul_zero, Real.cos_zero]
  split_ifs with h
  · simp [h]
  · rw [mul_sub, mul_add, Real.cos_sub, Real.cos_add]
    have := Real.mul_self_sqrt zero_le_two
    linear_combination Real.cos (k * θ) * Real.cos (k * θ') * this

/-- The bound (J3) for the arcsine weight. -/
theorem abs_eval_ck_le {p : ℕ} (hp : 1 ≤ p) {θ θ' : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hθ' : θ' ∈ Set.Icc 0 Real.pi) (hne : θ ≠ θ') :
    |(ck p θ).eval (Real.cos θ')| ≤ Real.pi / |θ - θ'| := by
  have hpi := Real.pi_pos
  have hd : 0 < |θ - θ'| := abs_pos.2 (sub_ne_zero.2 hne)
  have key : ∀ t : ℝ, |θ - θ'| ≤ t → t ≤ 2 * Real.pi - |θ - θ'| →
      |θ - θ'| / Real.pi ≤ Real.sin (t / 2) := fun t h1 h2 => by
    rcases le_total (t / 2) (Real.pi / 2) with h3 | h3
    · have h4 := Real.mul_le_sin (by linarith : 0 ≤ t / 2) h3
      refine le_trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right h1 two_pos.le) (by positivity))) h4
      ring
    · have h4 := Real.mul_le_sin (x := Real.pi - t / 2) (by linarith) (by linarith)
      rw [Real.sin_pi_sub] at h4
      refine le_trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left
        (by linarith : |θ - θ'| / 2 ≤ Real.pi - t / 2) (by positivity))) h4
      ring
  have hle : |θ - θ'| ≤ Real.pi := abs_le.2
    ⟨by linarith [hθ.1, hθ'.2], by linarith [hθ.2, hθ'.1]⟩
  have h1 := key |θ - θ'| le_rfl (by linarith)
  have h2 := key (θ + θ') (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ'.1]⟩) (by
    have : |θ - θ'| ≤ 2 * Real.pi - (θ + θ') := abs_le.2
      ⟨by linarith [hθ'.2], by linarith [hθ.2]⟩
    linarith)
  have h3 : ∀ u : ℝ, |θ - θ'| / Real.pi ≤ Real.sin (u / 2) → |dirK p u| ≤ Real.pi / |θ - θ'| := by
    intro u hu
    have h4 : 0 < Real.sin (u / 2) := lt_of_lt_of_le (by positivity) hu
    refine (abs_dirK_le hp h4.ne').trans ?_
    rw [abs_of_pos h4, div_le_div_iff₀ h4 hd]
    rw [div_le_iff₀ hpi] at hu
    linarith
  have h4 : dirK p (θ - θ') = dirK p |θ - θ'| := by
    rcases abs_choice (θ - θ') with h | h
    · rw [h]
    · rw [h, dirK_neg]
  rw [eval_ck, h4, abs_div, abs_of_pos (two_pos (α := ℝ)), div_le_iff₀ two_pos]
  refine (abs_add_le _ _).trans ?_
  linarith [h3 _ h1, h3 _ h2]

/-- The limit (4.1) for two different points. -/
theorem tendsto_ck {θ θ' : ℕ → ℝ} {θ₀ γ s : ℝ} {p : ℕ → ℕ} (h0 : θ₀ ∈ Set.Ioo 0 Real.pi)
    (h1 : Tendsto θ atTop (𝓝 θ₀)) (h2 : Tendsto θ' atTop (𝓝 θ₀))
    (hp : Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 γ)) (hp1 : ∀ᶠ n in atTop, 1 ≤ p n)
    (hs : Tendsto (fun n : ℕ => n * (θ n - θ' n)) atTop (𝓝 s)) (hs0 : s ≠ 0) :
    Tendsto (fun n : ℕ => (ck (p n) (θ n)).eval (Real.cos (θ' n)) / n) atTop
      (𝓝 (Real.sin (γ * s) / s)) := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hdiff : Tendsto (fun n => θ n - θ' n) atTop (𝓝 0) := by
    simpa using h1.sub h2
  -- the first kernel
  have hsinc : Tendsto (fun n : ℕ => n * (2 * Real.sin ((θ n - θ' n) / 2))) atTop (𝓝 s) := by
    have h3 : Tendsto (fun n : ℕ => Real.sinc ((θ n - θ' n) / 2)) atTop (𝓝 1) := by
      have h4 := (Real.continuous_sinc.tendsto 0).comp
        (show Tendsto (fun n => (θ n - θ' n) / 2) atTop (𝓝 0) by simpa using hdiff.div_const 2)
      rwa [Real.sinc_zero] at h4
    have h4 := hs.mul h3
    rw [mul_one] at h4
    refine h4.congr fun n => ?_
    rcases eq_or_ne ((θ n - θ' n) / 2) 0 with h | h
    · rw [h, Real.sin_zero, show θ n - θ' n = 0 by linarith]; simp
    · rw [Real.sinc_of_ne_zero h]
      have : θ n - θ' n ≠ 0 := fun h' => h (by rw [h']; simp)
      field_simp
  have harg : Tendsto (fun n : ℕ => ((p n : ℝ) - 1 / 2) * (θ n - θ' n)) atTop (𝓝 (γ * s)) := by
    have h3 := (hp.sub (hinv.div_const 2)).mul hs
    rw [zero_div, sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hA : Tendsto (fun n : ℕ => dirK (p n) (θ n - θ' n) / (2 * n)) atTop
      (𝓝 (Real.sin (γ * s) / s)) := by
    refine (((Real.continuous_sin.tendsto _).comp harg).div hsinc hs0).congr' ?_
    filter_upwards [hp1, hs.eventually_ne hs0, hdiff.eventually (Metric.ball_mem_nhds 0 one_pos)]
      with n hp hne hb
    have h3 : θ n - θ' n ≠ 0 := right_ne_zero_of_mul hne
    have hn : (n : ℝ) ≠ 0 := left_ne_zero_of_mul hne
    rw [dist_zero_right, Real.norm_eq_abs] at hb
    obtain ⟨b1, b2⟩ := abs_lt.1 hb
    have h4 : Real.sin ((θ n - θ' n) / 2) ≠ 0 := by
      rw [Ne, Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_gt_three])
        (by linarith [Real.pi_gt_three])]
      exact fun h => h3 (by linarith)
    change Real.sin (((p n : ℝ) - 1 / 2) * (θ n - θ' n)) /
      (n * (2 * Real.sin ((θ n - θ' n) / 2))) = _
    rw [← dirK_mul_sin hp h4]
    field_simp
  -- the second kernel
  have hB : Tendsto (fun n : ℕ => dirK (p n) (θ n + θ' n) / (2 * n)) atTop (𝓝 0) := by
    have hsin : Tendsto (fun n => Real.sin ((θ n + θ' n) / 2)) atTop (𝓝 (Real.sin θ₀)) := by
      have := (Real.continuous_sin.tendsto _).comp ((h1.add h2).div_const 2)
      rwa [show (θ₀ + θ₀) / 2 = θ₀ by ring] at this
    have hpos := Real.sin_pos_of_mem_Ioo h0
    refine squeeze_zero_norm' ?_ (show Tendsto (fun n : ℕ => 1 / Real.sin θ₀ * (1 / (n : ℝ))) atTop
      (𝓝 0) by simpa using hinv.const_mul (1 / Real.sin θ₀))
    filter_upwards [hp1, hsin.eventually_const_lt (half_lt_self hpos), eventually_gt_atTop 0]
      with n hp h3 hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h4 : 0 < Real.sin ((θ n + θ' n) / 2) := (half_pos hpos).trans h3
    have h5 := abs_dirK_le hp h4.ne'
    rw [abs_of_pos h4] at h5
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * (n : ℝ))]
    calc |dirK (p n) (θ n + θ' n)| / (2 * n) ≤ 1 / (Real.sin θ₀ / 2) / (2 * n) := by
          gcongr
          exact h5.trans (by gcongr)
      _ = _ := by field_simp
  have := hA.add hB
  rw [add_zero] at this
  refine this.congr fun n => ?_
  rw [eval_ck]
  ring

/-- The limit (4.1) on the diagonal. -/
theorem tendsto_ck_diag {θ : ℕ → ℝ} {θ₀ γ : ℝ} {p : ℕ → ℕ} (h0 : θ₀ ∈ Set.Ioo 0 Real.pi)
    (h1 : Tendsto θ atTop (𝓝 θ₀)) (hp : Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 γ))
    (hp1 : ∀ᶠ n in atTop, 1 ≤ p n) :
    Tendsto (fun n : ℕ => (ck (p n) (θ n)).eval (Real.cos (θ n)) / n) atTop (𝓝 γ) := by
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hB : Tendsto (fun n : ℕ => dirK (p n) (θ n + θ n) / (2 * n)) atTop (𝓝 0) := by
    have hsin := (Real.continuous_sin.tendsto _).comp h1
    have hpos := Real.sin_pos_of_mem_Ioo h0
    refine squeeze_zero_norm' ?_ (show Tendsto (fun n : ℕ => 1 / Real.sin θ₀ * (1 / (n : ℝ))) atTop
      (𝓝 0) by simpa using hinv.const_mul (1 / Real.sin θ₀))
    filter_upwards [hp1, hsin.eventually_const_lt (half_lt_self hpos), eventually_gt_atTop 0]
      with n hp h3 hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h4 : 0 < Real.sin ((θ n + θ n) / 2) := by
      rw [add_self_div_two]
      exact (half_pos hpos).trans h3
    have h5 := abs_dirK_le hp h4.ne'
    rw [abs_of_pos h4, add_self_div_two] at h5
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * (n : ℝ))]
    calc |dirK (p n) (θ n + θ n)| / (2 * n) ≤ 1 / (Real.sin θ₀ / 2) / (2 * n) := by
          gcongr
          exact h5.trans (by gcongr; exact h3.le)
      _ = _ := by field_simp
  have := (hp.sub (hinv.div_const 2)).add hB
  rw [zero_div, sub_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [hp1] with n hp
  rw [eval_ck, sub_self, dirK_zero hp]
  rcases eq_or_ne (n : ℝ) 0 with h | h
  · simp [h]
  · field_simp

end ExponentialWindow
