/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.BiasProps
public import ExponentialWindowDoubleDescentPolynomialRegression.CutOff
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Two facts for the lower bound of the bias

For `γ > 1` outside the exceptional ratios and `ε > 0`, the integral of `f²` times the factor `d_ξ` for
the ratio `γ - s` is at least `B_γ(f) - ε`, if `s > 0` is small enough and `|ξ| < s`; and every
polynomial `f`, times the square root of the weight, is a limit in `L²` of products `q √adens` with
polynomials `q`. Both are used for the lower bound of the bias, Section 5.4 of the written proof.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

theorem floor_eventually {t : ℝ} (ht : ∀ k : ℤ, t ≠ k) : ∀ᶠ s in 𝓝 t, ⌊s⌋ = ⌊t⌋ := by
  have h1 := lt_of_le_of_ne (Int.floor_le t) (Ne.symm (ht ⌊t⌋))
  filter_upwards [Ioo_mem_nhds h1 (Int.lt_floor_add_one t)] with s hs
  exact Int.floor_eq_iff.2 ⟨hs.1.le, hs.2⟩

/-- `d_ξ(m)` is constant near every admissible point `(0, m)`. -/
theorem dfac_eventually {m : ℝ} (hm : 0 < m) (h : AdmF 0 m) : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, m), dfac q.1 q.2 = dfac 0 m := by
  have c1 : Tendsto (fun q : ℝ × ℝ => -(q.2 / 2) - q.1) (𝓝 (0, m)) (𝓝 (-(m / 2) - 0)) := by
    have : Continuous fun q : ℝ × ℝ => -(q.2 / 2) - q.1 := by fun_prop
    exact this.tendsto (0, m)
  have c2 : Tendsto (fun q : ℝ × ℝ => -(q.2 / 2 - q.1)) (𝓝 (0, m)) (𝓝 (-(m / 2 - 0))) := by
    have : Continuous fun q : ℝ × ℝ => -(q.2 / 2 - q.1) := by fun_prop
    exact this.tendsto (0, m)
  have c3 : Tendsto (fun q : ℝ × ℝ => q.2 / 2 - |q.1|) (𝓝 (0, m)) (𝓝 (m / 2 - |0|)) := by
    have : Continuous fun q : ℝ × ℝ => q.2 / 2 - |q.1| := by fun_prop
    exact this.tendsto (0, m)
  have h1 := c1.eventually (floor_eventually fun k hk => h.1 (-k) (by push_cast; linarith))
  have h2 := c2.eventually (floor_eventually fun k hk => h.2 (-k) (by push_cast; linarith))
  have h3 := c3.eventually (lt_mem_nhds (show (0 : ℝ) < m / 2 - |0| by rw [abs_zero]; linarith))
  filter_upwards [h1, h2, h3] with q a1 a2 a3
  have b1 : labLo q.1 q.2 = labLo 0 m := by rw [labLo, labLo, a1]
  have b2 : labHi q.1 q.2 = labHi 0 m := by
    rw [labHi, labHi, ← neg_neg (q.2 / 2 - q.1), ← neg_neg (m / 2 - 0), Int.ceil_neg, Int.ceil_neg, a2]
  rw [dfac, dfac, labN, labN, b1, b2, ite_eq_left (by linarith : |q.1| < q.2 / 2),
    ite_eq_left (by rw [abs_zero]; linarith : |(0 : ℝ)| < m / 2)]

variable {r : ℝ → ℝ} {α β : ℝ} (hr : IsDesign r) (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β)
include hr hα hβ

theorem hatf_dfac_integrable (f : ℝ[X]) {γ : ℝ} (hγ : 1 ≤ γ) (ξ : ℝ) :
    Integrable (fun θ => hatf α β f θ ^ 2 * dfac ξ (mrat r γ θ)) angM :=
  ((phiLim_facts hr hγ (memLp_hatf hα hβ f)).2 ξ).2.2

/-- Section 5.4 of the written proof: outside the exceptional ratios, the limit at a nearby ratio
and a nearby frequency is at least `B_γ(f) - ε`. -/
theorem dfac_near (f : ℝ[X]) {γ : ℝ} (hγ : 1 < γ) (hE : γ ∉ exceptional r (density r)) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ > 0, ∀ s, 0 < s → s < s₀ → 1 ≤ γ - s → ∀ ξ, |ξ| < s →
      biasLimit r (jacobi α β) (density r γ) f - ε ≤ ∫ θ, hatf α β f θ ^ 2 * dfac ξ (mrat r (γ - s) θ) ∂angM := by
  by_contra hno
  push Not at hno
  choose! s hs using fun k : ℕ => hno (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨hs0, hs1⟩ : (∀ k, 0 < s k) ∧ ∀ k, s k < 1 / ((k : ℝ) + 1) := ⟨fun k => (hs k).1, fun k => (hs k).2.1⟩
  have hs2 : ∀ k, 1 ≤ γ - s k := fun k => (hs k).2.2.1
  choose ξ hξ using fun k => (hs k).2.2.2
  have hslim : Tendsto s atTop (𝓝 0) :=
    squeeze_zero (fun k => (hs0 k).le) (fun k => (hs1 k).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hξlim : Tendsto ξ atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => by rw [Real.norm_eq_abs]; exact (hξ k).1.le) hslim
  have hg : Tendsto (fun k => γ - s k) atTop (𝓝 γ) := by simpa using hslim.const_sub γ
  obtain ⟨j, hj, h1⟩ := exists_dens_subseq hr hγ.le hs2 hg
  have hlim : Tendsto (fun k => ∫ θ, hatf α β f θ ^ 2 * dfac (ξ (j k)) (mrat r (γ - s (j k)) θ) ∂angM) atTop
      (𝓝 (biasLimit r (jacobi α β) (density r γ) f)) := by
    rw [biasLimit_eq hα hβ]
    refine tendsto_integral_of_dominated_convergence (fun θ => hatf α β f θ ^ 2)
      (fun k => (hatf_dfac_integrable hr hα hβ f (hs2 _) _).1) (memLp_hatf hα hβ f).integrable_sq (fun k => ?_) ?_
    · refine Eventually.of_forall fun θ => ?_
      have h := dfac_mem (ξ (j k)) (mrat r (γ - s (j k)) θ)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h.1, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _) h.2
    · filter_upwards [h1, adm_zero hr hγ.le hE, (mrat_facts hr hγ.le).2] with θ h2 h3 h4
      refine Tendsto.const_mul _ ?_
      have h5 : Tendsto (fun k => (ξ (j k), mrat r (γ - s (j k)) θ)) atTop (𝓝 (0, mrat r γ θ)) :=
        (hξlim.comp hj.tendsto_atTop).prodMk_nhds (h2.div_const _)
      rw [← dfac_zero h3 h4]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h5.eventually (dfac_eventually (by linarith) h3)] with k hk
      exact hk.symm
  obtain ⟨k, hk⟩ := (hlim.eventually (lt_mem_nhds (sub_lt_self _ hε))).exists
  exact absurd hk (not_lt.2 (hξ (j k)).2.le)

omit hr hα hβ in
/-- A bounded continuous function on `(-1, 1)` times a continuous function that vanishes at both ends. -/
theorem continuousOn_mul_vanish {g v : ℝ → ℝ} (hg : ContinuousOn g (Set.Ioo (-1) 1)) {G : ℝ}
    (hG : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, |g y| ≤ G) (hv : ContinuousOn v (Set.Icc (-1) 1)) (h1 : v (-1) = 0) (h2 : v 1 = 0) :
    ContinuousOn (fun y => g y * v y) (Set.Icc (-1) 1) := by
  intro y hy
  by_cases h : y ∈ Set.Ioo (-1 : ℝ) 1
  · exact (((hg.continuousAt (Ioo_mem_nhds h.1 h.2)).mul
      ((hv.mono Set.Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds h.1 h.2)))).continuousWithinAt
  · have hvy : v y = 0 := by
      rcases eq_or_lt_of_le hy.1 with h3 | h3
      · rw [← h3, h1]
      · rcases eq_or_lt_of_le hy.2 with h4 | h4
        · rw [h4, h2]
        · exact absurd ⟨h3, h4⟩ h
    have h5 : Tendsto (fun t => max G |g y| * |v t|) (𝓝[Set.Icc (-1) 1] y) (𝓝 0) := by
      have := ((hv y hy).abs).const_mul (max G |g y|)
      rwa [ContinuousWithinAt, hvy, abs_zero, mul_zero] at this
    have hv0 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, t ∉ Set.Ioo (-1 : ℝ) 1 → v t = 0 := fun t ht hn => by
      rcases eq_or_lt_of_le ht.1 with h3 | h3
      · rw [← h3, h1]
      · rcases eq_or_lt_of_le ht.2 with h4 | h4
        · rw [h4, h2]
        · exact absurd ⟨h3, h4⟩ hn
    rw [ContinuousWithinAt, hvy, mul_zero]
    refine squeeze_zero_norm' ?_ h5
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    by_cases h6 : t ∈ Set.Ioo (-1 : ℝ) 1
    · exact mul_le_mul_of_nonneg_right ((hG t h6).trans (le_max_left _ _)) (abs_nonneg _)
    · rw [hv0 t ht h6, abs_zero, mul_zero, mul_zero]

/-- Section 5.4 of the written proof: the target is approximated in the mean by a polynomial times
the square root of the node density in the angle. -/
theorem exists_poly_density (f : ℝ[X]) {κ : ℝ} (hκ : 0 < κ) :
    ∃ q : ℝ[X], ∫ θ, (hatf α β f θ - trv q θ * √(adens r θ)) ^ 2 ∂angM ≤ κ := by
  obtain ⟨hw1, hw2, -, G, hG⟩ := exists_wq_bound hα hβ
  have hpi := Real.pi_pos
  have hr0 : ∀ y ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ r y := fun y hy => by
    have h1 := ContinuousWithinAt.closure_le (s := Set.Ioo (-1 : ℝ) 1) (x := y) (f := fun _ => (0 : ℝ)) (g := r)
      (by rwa [closure_Ioo (by norm_num)]) continuousWithinAt_const
      ((hr.continuousOn y hy).mono Set.Ioo_subset_Icc_self) fun t ht => (hr.pos t ht).le
    exact h1
  set c : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hc
  have hc0 : ∀ k, 0 < c k := fun k => by positivity
  have hclim : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set T : ℕ → ℝ → ℝ := fun k y => r y / (r y + c k) * ((1 - y ^ 2) / (1 - y ^ 2 + c k)) with hT
  have hsq : ∀ θ ∈ Set.Ioo 0 Real.pi, 0 < 1 - Real.cos θ ^ 2 := fun θ hθ => by
    have h := cos_mem_Ioo hθ
    nlinarith [h.1, h.2]
  have hT01 : ∀ k, ∀ θ ∈ Set.Ioo 0 Real.pi, 0 ≤ T k (Real.cos θ) ∧ T k (Real.cos θ) ≤ 1 := fun k θ hθ => by
    have h1 := hr.pos _ (cos_mem_Ioo hθ)
    have h2 := hsq θ hθ
    have h3 := hc0 k
    exact ⟨by positivity, mul_le_one₀ ((div_le_one (by positivity)).2 (by linarith)) (by positivity)
      ((div_le_one (by positivity)).2 (by linarith))⟩
  have hTi : ∀ k, Integrable (fun θ => (hatf α β f θ * (1 - T k (Real.cos θ))) ^ 2) angM := fun k => by
    have hcon : ContinuousOn (fun θ => T k (Real.cos θ)) (Set.Ioo 0 Real.pi) := by
      have h1 : ContinuousOn (fun θ => r (Real.cos θ)) (Set.Ioo 0 Real.pi) :=
        (continuous_circRatio hr.continuousOn).continuousOn
      have h3 := hc0 k
      refine ContinuousOn.mul (h1.div (h1.add continuousOn_const) fun θ hθ => ?_)
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun θ hθ => ?_)
      · linarith [hr.pos _ (cos_mem_Ioo hθ)]
      · linarith [hsq θ hθ]
    refine (memLp_hatf hα hβ f).integrable_sq.mono' (((aesm_hatf hα hβ f).mul (aestronglyMeasurable_const.sub
      (hcon.aestronglyMeasurable measurableSet_Ioo))).pow 2) ?_
    refine ae_angM.2 (Eventually.of_forall fun θ hθ => ?_)
    obtain ⟨h1, h2⟩ := hT01 k θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (by linarith) (by linarith))
  have hTlim : Tendsto (fun k => ∫ θ, (hatf α β f θ * (1 - T k (Real.cos θ))) ^ 2 ∂angM) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k => ∫ θ, (hatf α β f θ * (1 - T k (Real.cos θ))) ^ 2 ∂angM) atTop (𝓝 (∫ _, (0 : ℝ) ∂angM)) := by
      refine tendsto_integral_of_dominated_convergence (fun θ => hatf α β f θ ^ 2) (fun k => (hTi k).1)
        (memLp_hatf hα hβ f).integrable_sq (fun k => ?_) ?_
      · refine ae_angM.2 (Eventually.of_forall fun θ hθ => ?_)
        obtain ⟨h1, h2⟩ := hT01 k θ hθ
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (by linarith) (by linarith))
      · refine ae_angM.2 (Eventually.of_forall fun θ hθ => ?_)
        have h1 := hr.pos _ (cos_mem_Ioo hθ)
        have h2 := hsq θ hθ
        have h3 : ∀ a : ℝ, 0 < a → Tendsto (fun k => a / (a + c k)) atTop (𝓝 1) := fun a ha => by
          have h4 : Tendsto (fun k => a / (a + c k)) atTop (𝓝 (a / (a + 0))) :=
            tendsto_const_nhds.div (tendsto_const_nhds.add hclim) (by linarith)
          rwa [add_zero, div_self ha.ne'] at h4
        have h5 : Tendsto (fun k => T k (Real.cos θ)) atTop (𝓝 (1 * 1)) := (h3 _ h1).mul (h3 _ h2)
        have h6 := ((h5.const_sub 1).const_mul (hatf α β f θ)).pow 2
        simpa using h6
    simpa using h0
  obtain ⟨k, hk⟩ := (hTlim.eventually (gt_mem_nhds (show (0 : ℝ) < κ / 4 by positivity))).exists
  set c' := c k with hc'
  have hc0' : 0 < c' := hc0 k
  set F : ℝ → ℝ := fun y => √(wq α β y) * (f.eval y * (√(r y) / (r y + c')) * ((1 - y ^ 2) / (1 - y ^ 2 + c'))) with hF
  have hFc : ContinuousOn F (Set.Icc (-1) 1) := by
    refine continuousOn_mul_vanish (G := √G) hw1.sqrt (fun y hy => ?_) ?_ (by norm_num) (by norm_num)
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hG y hy))
    · refine (f.continuous.continuousOn.mul (hr.continuousOn.sqrt.div (hr.continuousOn.add continuousOn_const)
        fun y hy => ?_)).mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_)
      · exact (add_pos_of_nonneg_of_pos (hr0 y hy) hc0').ne'
      · have : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
        linarith
  have hFe : ∀ θ ∈ Set.Ioo 0 Real.pi, F (Real.cos θ) * √(adens r θ) = hatf α β f θ * T k (Real.cos θ) := fun θ hθ => by
    have h1 := hr.pos _ (cos_mem_Ioo hθ)
    have h2 := Real.mul_self_sqrt h1.le
    have h3 := hw2 _ (cos_mem_Ioo hθ)
    rw [adens, hatf, omg, Real.sqrt_div h1.le, Real.sqrt_div h3.le, trv]
    simp only [hF, hT]
    have e : ∀ a b c d p s : ℝ, a * (b * (s / d) * c) * (s / p) = a / p * b * ((s * s) / d * c) := fun a b c d p s => by ring
    rw [e, h2]
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn (-1) 1 F hFc (√(κ / 4)) (by positivity)
  refine ⟨q, ?_⟩
  have hai := adens_integrable hr
  have hi1 := hTi k
  calc ∫ θ, (hatf α β f θ - trv q θ * √(adens r θ)) ^ 2 ∂angM
      ≤ ∫ θ, (2 * (hatf α β f θ * (1 - T k (Real.cos θ))) ^ 2 + 2 * (κ / 4 * adens r θ)) ∂angM := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun θ => sq_nonneg _)
          ((hi1.const_mul 2).add ((hai.const_mul _).const_mul 2)) (ae_angM.2 (Eventually.of_forall fun θ hθ => ?_))
        have h1 := hq _ (Set.Ioo_subset_Icc_self (cos_mem_Ioo hθ))
        have h2 : (F (Real.cos θ) - trv q θ) ^ 2 ≤ κ / 4 := by
          rw [← Real.sq_sqrt (show 0 ≤ κ / 4 by positivity), ← sq_abs, abs_sub_comm]
          exact pow_le_pow_left₀ (abs_nonneg _) h1.le 2
        have h3 := Real.sq_sqrt (adens_pos hr hθ).le
        have h4 := mul_le_mul_of_nonneg_right h2 (adens_pos hr hθ).le
        have h5 : hatf α β f θ - trv q θ * √(adens r θ) = hatf α β f θ * (1 - T k (Real.cos θ)) +
            (F (Real.cos θ) - trv q θ) * √(adens r θ) := by
          rw [sub_mul, hFe θ hθ]; ring
        have h6 : ((F (Real.cos θ) - trv q θ) * √(adens r θ)) ^ 2 ≤ κ / 4 * adens r θ := by
          rw [mul_pow, h3]; exact h4
        change (hatf α β f θ - trv q θ * √(adens r θ)) ^ 2 ≤ _
        rw [h5]
        nlinarith [sq_nonneg (hatf α β f θ * (1 - T k (Real.cos θ)) - (F (Real.cos θ) - trv q θ) * √(adens r θ))]
    _ ≤ κ := by
        rw [integral_add (hi1.const_mul 2) ((hai.const_mul _).const_mul 2), integral_const_mul, integral_const_mul,
          integral_const_mul, integral_adens hr]
        linarith

end

end ExponentialWindow
