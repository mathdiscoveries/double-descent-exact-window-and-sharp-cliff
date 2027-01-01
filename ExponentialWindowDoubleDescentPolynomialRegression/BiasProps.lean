/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.BiasUpper
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Monotonicity, continuity and zeros of the limit of the bias

Section 5.5 of the written proof. The convergence `h_{γ'} → h_γ` almost everywhere is taken along a
sequence of ratios on either side of `γ`. This is enough, because `B_γ(f)` is monotone in `γ`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

variable {r : ℝ → ℝ} (hr : IsDesign r)
include hr

/-- If `γ_k → γ`, then `h_{γ_k} → h_γ` almost everywhere along a subsequence. -/
theorem exists_dens_subseq {γ : ℝ} (hγ : 1 ≤ γ) {g : ℕ → ℝ} (hg1 : ∀ k, 1 ≤ g k)
    (hg : Tendsto g atTop (𝓝 γ)) : ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ᵐ θ ∂angM, Tendsto (fun k => dens r (g (j k)) θ) atTop (𝓝 (dens r γ θ)) := by
  have hc : ∀ {a : ℝ}, 1 ≤ a → IsCirc (dens r a) (max (ratioMax r) a) := fun ha =>
    isCirc_dens hr (zero_lt_one.trans_le ha)
  have hpi := Real.pi_pos
  have h1 : ∀ k, ∫ θ, ‖dens r (g k) θ - dens r γ θ‖ ∂angM ≤ 2 * Real.pi * |g k - γ| := fun k => by
    have h2 : cavg (fun θ => |dens r (g k) θ - dens r γ θ|) = |g k - γ| := by
      rcases le_total (g k) γ with h | h
      · rw [cavg_abs_dens_sub hr (zero_lt_one.trans_le (hg1 k)) h, abs_of_nonpos (by linarith)]
        ring
      · have h3 := cavg_abs_dens_sub hr (zero_lt_one.trans_le hγ) h
        rw [abs_of_nonneg (by linarith), ← h3]
        congr 1
        ext θ
        rw [abs_sub_comm]
    rw [← h2, cavg, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul,
      intervalIntegral.integral_of_le (by positivity), angM]
    refine setIntegral_mono_set ?_ (Eventually.of_forall fun θ => abs_nonneg _)
      (Eventually.of_forall fun θ hθ => ⟨hθ.1, by linarith [hθ.2]⟩)
    exact ((((hc (hg1 k)).intervalIntegrable 0 (2 * Real.pi)).sub
      ((hc hγ).intervalIntegrable 0 (2 * Real.pi))).abs.1)
  have h2 : Tendsto (fun k => ∫ θ, ‖dens r (g k) θ - dens r γ θ‖ ∂angM) atTop (𝓝 0) := by
    have h3 : Tendsto (fun k => 2 * Real.pi * |g k - γ|) atTop (𝓝 0) := by
      have h4 := ((hg.sub_const γ).abs).const_mul (2 * Real.pi)
      simpa using h4
    exact squeeze_zero (fun k => integral_nonneg fun θ => norm_nonneg _) h1 h3
  have hi : ∀ {a : ℝ}, 1 ≤ a → Integrable (dens r a) angM := fun ha => by
    have h3 := ((hc ha).intervalIntegrable 0 Real.pi).1
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo] at h3
  have h3 : TendstoInMeasure angM (fun k => dens r (g k)) atTop (dens r γ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
    have h4 : ∀ k, eLpNorm (dens r (g k) - dens r γ) 1 angM =
        ENNReal.ofReal (∫ θ, ‖dens r (g k) θ - dens r γ θ‖ ∂angM) := fun k => by
      rw [eLpNorm_one_eq_lintegral_enorm ((hi (hg1 k)).sub (hi hγ)).1]
      exact (ofReal_integral_norm_eq_lintegral_enorm ((hi (hg1 k)).sub (hi hγ))).symm
    simp only [h4]
    have h5 := (ENNReal.continuous_ofReal.tendsto 0).comp h2
    rwa [ENNReal.ofReal_zero] at h5
  exact h3.exists_seq_tendsto_ae

omit hr in
theorem biasFactor_eventually {t : ℝ} (ht : ∀ k : ℤ, t ≠ k) : ∀ᶠ s in 𝓝 t, biasFactor s = biasFactor t := by
  have h1 := lt_of_le_of_ne (Int.floor_le t) (Ne.symm (ht ⌊t⌋))
  filter_upwards [Ioo_mem_nhds h1 (Int.lt_floor_add_one t)] with s hs
  rw [biasFactor, biasFactor, Int.floor_eq_iff.2 ⟨hs.1.le, hs.2⟩]

variable {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β)
include hα hβ

theorem hatf_factor_integrable (f : ℝ[X]) {γ : ℝ} (hγ : 1 ≤ γ) :
    Integrable (fun θ => hatf α β f θ ^ 2 * biasFactor (mrat r γ θ / 2)) angM := by
  obtain ⟨hm, hm1⟩ := mrat_facts hr hγ
  refine (memLp_hatf hα hβ f).integrable_sq.mul_bdd (c := 1)
    ((measurable_biasFactor.comp_aemeasurable (hm.aemeasurable.div_const 2)).aestronglyMeasurable) ?_
  filter_upwards [hm1] with θ hθ
  have h := biasFactor_mem (m := mrat r γ θ / 2) (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

theorem biasLimit_mono (f : ℝ[X]) :
    MonotoneOn (fun γ => biasLimit r (jacobi α β) (density r γ) f) (Set.Ici 1) := by
  intro γ hγ γ' hγ' h
  beta_reduce
  rw [biasLimit_eq hα hβ, biasLimit_eq hα hβ]
  refine integral_mono_ae (hatf_factor_integrable hr hα hβ f hγ) (hatf_factor_integrable hr hα hβ f hγ') ?_
  have h1 : ∀ᵐ θ ∂angM, dens r γ θ ≤ dens r γ' θ :=
    ae_angM.2 ((dens_mono hr (zero_lt_one.trans_le hγ) h).mono fun θ h _ => h)
  filter_upwards [h1, (mrat_facts hr hγ).2, ae_angM.2 (Eventually.of_forall fun θ (hθ : θ ∈ Set.Ioo 0 Real.pi) => hθ)]
    with θ h1 h2 hθ
  refine mul_le_mul_of_nonneg_left (biasFactor_mono (by linarith) ?_) (sq_nonneg _)
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 (hr.pos _ (cos_mem_Ioo hθ)).le) two_pos.le

/-- Convergence of `B_{γ_k}(f)` along a subsequence, at a limit outside `𝓔`. -/
theorem tendsto_biasLimit (f : ℝ[X]) {γ : ℝ} (hγ : 1 ≤ γ) (hE : γ ∉ exceptional r (density r)) {g : ℕ → ℝ}
    (hg1 : ∀ k, 1 ≤ g k) (hg : Tendsto g atTop (𝓝 γ)) : ∃ j : ℕ → ℕ, StrictMono j ∧
      Tendsto (fun k => biasLimit r (jacobi α β) (density r (g (j k))) f) atTop
        (𝓝 (biasLimit r (jacobi α β) (density r γ) f)) := by
  obtain ⟨j, hj, h1⟩ := exists_dens_subseq hr hγ hg1 hg
  refine ⟨j, hj, ?_⟩
  simp only [biasLimit_eq hα hβ]
  refine tendsto_integral_of_dominated_convergence (fun θ => hatf α β f θ ^ 2)
    (fun k => (hatf_factor_integrable hr hα hβ f (hg1 _)).1) (memLp_hatf hα hβ f).integrable_sq (fun k => ?_) ?_
  · filter_upwards [(mrat_facts hr (hg1 (j k))).2] with θ hθ
    have h := biasFactor_mem (m := mrat r (g (j k)) θ / 2) (by linarith)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h.1, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) h.2
  · filter_upwards [h1, adm_zero hr hγ hE] with θ h2 h3
    have h4 : Tendsto (fun k => mrat r (g (j k)) θ / 2) atTop (𝓝 (mrat r γ θ / 2)) :=
      (h2.div_const _).div_const _
    refine Tendsto.const_mul _ ?_
    refine (tendsto_const_nhds (x := biasFactor (mrat r γ θ / 2))).congr' ?_
    filter_upwards [h4.eventually (biasFactor_eventually (t := mrat r γ θ / 2)
      fun k => by have := h3.1 k; rwa [add_zero] at this)] with k hk
    exact hk.symm

theorem biasLimit_continuousWithinAt (f : ℝ[X]) {γ : ℝ} (hγ : 1 ≤ γ) (hE : γ ∉ exceptional r (density r)) :
    ContinuousWithinAt (fun γ => biasLimit r (jacobi α β) (density r γ) f) (Set.Ici 1) γ := by
  have hmono := biasLimit_mono hr hα hβ f
  set F := fun γ => biasLimit r (jacobi α β) (density r γ) f with hF
  have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨j1, -, h1⟩ := tendsto_biasLimit hr hα hβ f hγ hE (g := fun k => γ + 1 / ((k : ℝ) + 1))
    (fun k => by have : 0 < 1 / ((k : ℝ) + 1) := by positivity
                 linarith) (by simpa using h0.const_add γ)
  have hev : ∀ ε > 0, ∀ᶠ y in 𝓝[Set.Ici 1] γ, F y < F γ + ε := fun ε hε => by
    obtain ⟨k, hk⟩ := ((tendsto_order.1 h1).2 (F γ + ε) (by simp only [hF]; linarith)).exists
    have h3 : γ < γ + 1 / ((j1 k : ℝ) + 1) := by
      have : 0 < 1 / ((j1 k : ℝ) + 1) := by positivity
      linarith
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h3), self_mem_nhdsWithin] with y hy hy1
    exact (hmono hy1 (hγ.trans h3.le) (le_of_lt hy)).trans_lt hk
  have hev' : ∀ ε > 0, ∀ᶠ y in 𝓝[Set.Ici 1] γ, F γ - ε < F y := fun ε hε => by
    rcases eq_or_lt_of_le hγ with h | h
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have := hmono (Set.mem_Ici.2 le_rfl) hy hy
      rw [← h]
      linarith
    · obtain ⟨j2, -, h2⟩ := tendsto_biasLimit hr hα hβ f hγ hE (g := fun k => max 1 (γ - 1 / ((k : ℝ) + 1)))
        (fun k => le_max_left _ _) (by
          have h3 := (tendsto_const_nhds (x := (1 : ℝ))).max (h0.const_sub γ)
          rwa [sub_zero, max_eq_right hγ] at h3)
      obtain ⟨k, hk⟩ := ((tendsto_order.1 h2).1 (F γ - ε) (by simp only [hF]; linarith)).exists
      have h3 : max 1 (γ - 1 / ((j2 k : ℝ) + 1)) < γ := by
        have : 0 < 1 / ((j2 k : ℝ) + 1) := by positivity
        exact max_lt h (by linarith)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h3), self_mem_nhdsWithin] with y hy hy1
      exact hk.trans_le (hmono (le_max_left _ _) hy1 (le_of_lt hy))
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hev ε hε, hev' ε hε] with y h1 h2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

theorem biasLimit_one (f : ℝ[X]) : biasLimit r (jacobi α β) (density r 1) f = 0 := by
  rw [biasLimit_eq hα hβ]
  refine integral_eq_zero_of_ae (ae_angM.2 ?_)
  filter_upwards [dens_one hr] with θ h1 hθ
  rw [mrat, h1, circRatio, div_self (hr.pos _ (cos_mem_Ioo hθ)).ne', biasFactor,
    Int.floor_eq_iff.2 (show ((0 : ℤ) : ℝ) ≤ 1 / 2 ∧ (1 : ℝ) / 2 < ((0 : ℤ) : ℝ) + 1 by norm_num)]
  simp

/-- The zeros of the limit of the bias above the window, outside `𝓔`. -/
theorem biasLimit_zero_iff {γ : ℝ} (hγ : ratioMax r < γ) (hE : γ ∉ exceptional r (density r)) :
    (∀ f : ℝ[X], biasLimit r (jacobi α β) (density r γ) f = 0) ↔ γ ≤ 2 * ratioMin r := by
  have hγ1 : 1 ≤ γ := hr.one_le_ratioMax.trans hγ.le
  have hm : ∀ᵐ θ ∂angM, mrat r γ θ = γ / r (Real.cos θ) :=
    ae_angM.2 ((dens_eq_of_ratioMax_le hr hγ.le).mono fun θ h _ => by rw [mrat, h])
  have hmem : ∀ᵐ θ ∂angM, θ ∈ Set.Ioo 0 Real.pi := ae_angM.2 (Eventually.of_forall fun θ h => h)
  obtain ⟨hmin, -⟩ := ratio_bounds r hr
  constructor
  · intro H
    by_contra hlt
    push Not at hlt
    have h1 := H 1
    rw [biasLimit_eq hα hβ, integral_eq_zero_iff_of_nonneg_ae ?_ (hatf_factor_integrable hr hα hβ 1 hγ1)] at h1
    · -- an open set of angles
      obtain ⟨x₀, hx₀, hx₀'⟩ := hmin.1
      set U := {θ : ℝ | circRatio r θ < γ / 2} with hU
      have hUo : IsOpen U := isOpen_lt (continuous_circRatio hr.continuousOn) continuous_const
      have h2 : Real.arccos x₀ ∈ U := by
        change r (Real.cos (Real.arccos x₀)) < γ / 2
        rw [Real.cos_arccos hx₀.1 hx₀.2, hx₀']
        linarith
      have h3 : Real.arccos x₀ ∈ closure (Set.Ioo 0 Real.pi) := by
        rw [closure_Ioo Real.pi_pos.ne]
        exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      obtain ⟨θ₀, hθ₀⟩ := mem_closure_iff.1 h3 U hUo h2
      have h4 : 0 < volume (U ∩ Set.Ioo 0 Real.pi) :=
        (hUo.inter isOpen_Ioo).measure_pos volume ⟨θ₀, hθ₀⟩
      have h5 : ∀ᵐ θ ∂angM, θ ∉ U := by
        filter_upwards [h1, hm, hmem] with θ e1 e2 e3 e4
        have h6 : (0 : ℝ) < r (Real.cos θ) := hr.pos _ (cos_mem_Ioo e3)
        have h7 : r (Real.cos θ) < γ / 2 := e4
        have h8 : 1 ≤ mrat r γ θ / 2 := by
          rw [e2, div_div, le_div_iff₀ (by positivity)]
          linarith
        have h9 : (1 : ℤ) ≤ ⌊mrat r γ θ / 2⌋ := Int.le_floor.2 (by exact_mod_cast h8)
        have h10 : (1 : ℝ) ≤ (⌊mrat r γ θ / 2⌋ : ℝ) := by exact_mod_cast h9
        have h11 : 0 < biasFactor (mrat r γ θ / 2) := by
          rw [biasFactor, sub_pos, div_lt_one (by linarith)]
          linarith
        have h12 : 0 < hatf α β 1 θ := by
          rw [hatf, trv, eval_one, mul_one]
          exact omg_pos hα hβ e3
        exact (mul_pos (pow_pos h12 2) h11).ne' e1
      rw [ae_angM, ae_iff] at h5
      refine h4.ne' (measure_mono_null ?_ h5)
      rintro θ ⟨a1, a2⟩ a3
      exact a3 a2 a1
    · filter_upwards [(mrat_facts hr hγ1).2] with θ hθ
      exact mul_nonneg (sq_nonneg _) (biasFactor_mem (by linarith)).1
  · intro hle f
    rw [biasLimit_eq hα hβ]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hm, hmem, adm_zero hr hγ1 hE, (mrat_facts hr hγ1).2] with θ e1 e2 e3 e4
    have h6 : (0 : ℝ) < r (Real.cos θ) := hr.pos _ (cos_mem_Ioo e2)
    have h7 : ratioMin r ≤ r (Real.cos θ) := hmin.2 ⟨_, cos_mem_Icc θ, rfl⟩
    have h8 : mrat r γ θ / 2 ≤ 1 := by
      rw [e1, div_div, div_le_one (by positivity)]
      linarith
    have h9 : mrat r γ θ / 2 ≠ 1 := by
      have := e3.1 1
      simpa using this
    rw [biasFactor, Int.floor_eq_iff.2 (show ((0 : ℤ) : ℝ) ≤ mrat r γ θ / 2 ∧ mrat r γ θ / 2 < ((0 : ℤ) : ℝ) + 1 by
      push_cast
      exact ⟨by linarith, by rw [zero_add]; exact lt_of_le_of_ne h8 h9⟩)]
    simp

end

end ExponentialWindow
