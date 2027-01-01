/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Kernel
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A maximum principle for potentials and polynomials

The potential of a bounded function `m` on the circle is the logarithm of the modulus of an analytic
function without zeros in the disc. So a bound `|P| ≤ M e^{U}` on the circle, for a polynomial `P`,
extends to the disc. This replaces the maximum principle for subharmonic functions in the proof.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-- The analytic function `∫ log(1 - w e^{-iθ}) m(θ) dθ/2π` in the unit disc. -/
def lfun (m : ℝ → ℝ) (w : ℂ) : ℂ :=
  (2 * Real.pi : ℝ)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi,
    (m θ : ℂ) * Complex.log (1 - w * Complex.exp (-(θ * Complex.I)))

theorem norm_mul_exp (w : ℂ) (θ : ℝ) : ‖w * Complex.exp (-(θ * Complex.I))‖ = ‖w‖ := by
  rw [norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem one_sub_mem_slitPlane {w : ℂ} (hw : ‖w‖ < 1) (θ : ℝ) :
    1 - w * Complex.exp (-(θ * Complex.I)) ∈ Complex.slitPlane := by
  refine Or.inl ?_
  have h := (Complex.abs_re_le_norm (w * Complex.exp (-(θ * Complex.I)))).trans_lt
    ((norm_mul_exp w θ).trans_lt hw)
  rw [Complex.sub_re, Complex.one_re]
  linarith [(abs_lt.1 h).2]

variable {m : ℝ → ℝ} {B : ℝ}

theorem aesm_lfun (hm : IsCirc m B) (w : ℂ) (μ : Measure ℝ) (hμ : μ ≤ volume) :
    AEStronglyMeasurable (fun θ : ℝ =>
      (m θ : ℂ) * Complex.log (1 - w * Complex.exp (-(θ * Complex.I)))) μ := by
  refine (Complex.continuous_ofReal.comp_aestronglyMeasurable (hm.aesm.mono_measure hμ)).mul ?_
  have : Measurable fun θ : ℝ => Complex.log (1 - w * Complex.exp (-(θ * Complex.I))) := by
    fun_prop
  exact this.aestronglyMeasurable

theorem norm_log_one_sub_le {w : ℂ} {ρ : ℝ} (hρ : ρ < 1) (hw : ‖w‖ ≤ ρ) (θ : ℝ) :
    ‖Complex.log (1 - w * Complex.exp (-(θ * Complex.I)))‖ ≤ ρ / (1 - ρ) + Real.log 2 + 5 := by
  have h0 : 0 ≤ ρ := (norm_nonneg w).trans hw
  set z := 1 - w * Complex.exp (-(θ * Complex.I)) with hz
  have h1 : 1 - ρ ≤ ‖z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (w * Complex.exp (-(θ * Complex.I)))
    rw [norm_one, norm_mul_exp] at this
    linarith
  have h2 : ‖z‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul_exp]
    linarith
  have h3 : 0 < 1 - ρ := by linarith
  have h4 : |Real.log ‖z‖| ≤ ρ / (1 - ρ) + Real.log 2 := by
    rw [abs_le]
    have a1 := Real.log_le_log h3 h1
    have a2 := Real.log_le_log (h3.trans_le h1) h2
    have a3 := Real.one_sub_inv_le_log_of_pos h3
    have a4 : 1 - (1 - ρ)⁻¹ = -(ρ / (1 - ρ)) := by field_simp; ring
    have a5 : 0 ≤ ρ / (1 - ρ) := by positivity
    have a6 := Real.log_nonneg one_le_two
    constructor <;> linarith
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im]
  have := Complex.abs_arg_le_pi z
  linarith [Real.pi_lt_four]

theorem differentiableAt_lfun (hm : IsCirc m B) {w : ℂ} (hw : ‖w‖ < 1) :
    DifferentiableAt ℂ (lfun m) w := by
  have hB := hm.bound_nonneg
  set ε := (1 - ‖w‖) / 2 with hε
  have hε0 : 0 < ε := by linarith
  have hball : ∀ z ∈ Metric.ball w ε, ‖z‖ ≤ 1 - ε := fun z hz => by
    have h1 : ‖z - w‖ < ε := by rwa [← dist_eq_norm]
    have h2 := norm_sub_norm_le z w
    linarith
  have hlt : ∀ z ∈ Metric.ball w ε, ‖z‖ < 1 := fun z hz => (hball z hz).trans_lt (by linarith)
  have hle : volume.restrict (Set.uIoc 0 (2 * Real.pi)) ≤ (volume : Measure ℝ) :=
    Measure.restrict_le_self
  have hmb : ∀ᵐ θ ∂volume.restrict (Set.uIoc 0 (2 * Real.pi)), ‖(m θ : ℂ)‖ ≤ B :=
    ae_restrict_of_ae (hm.bdd.mono fun θ h => by simpa using h)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (μ := volume) (a := 0) (b := 2 * Real.pi) (s := Metric.ball w ε)
    (F := fun w θ => (m θ : ℂ) * Complex.log (1 - w * Complex.exp (-(θ * Complex.I))))
    (F' := fun w θ => (m θ : ℂ) * (-Complex.exp (-(θ * Complex.I)) /
      (1 - w * Complex.exp (-(θ * Complex.I))))) (x₀ := w) (bound := fun _ => B * (1 / ε))
    (Metric.ball_mem_nhds w hε0)
    (Eventually.of_forall fun z => aesm_lfun hm z _ hle)
    ?_ ?_ ?_ intervalIntegrable_const ?_
  · exact (key.2.const_smul ((2 * Real.pi : ℝ)⁻¹)).differentiableAt
  · rw [intervalIntegrable_iff]
    refine Integrable.mono' (g := fun _ => B * ((1 - ε) / (1 - (1 - ε)) + Real.log 2 + 5))
      (intervalIntegrable_iff.1 intervalIntegrable_const) (aesm_lfun hm w _ hle) ?_
    filter_upwards [hmb] with θ hθ
    rw [norm_mul]
    exact mul_le_mul hθ (norm_log_one_sub_le (by linarith)
      (hball w (Metric.mem_ball_self hε0)) θ) (norm_nonneg _) hB
  · refine (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hm.aesm.mono_measure hle)).mul ?_
    have : Measurable fun θ : ℝ => -Complex.exp (-(θ * Complex.I)) /
      (1 - w * Complex.exp (-(θ * Complex.I))) := by fun_prop
    exact this.aestronglyMeasurable
  · have := (hm.bdd)
    filter_upwards [this] with θ hθ _ z hz
    rw [norm_mul]
    refine mul_le_mul (by simpa using hθ) ?_ (norm_nonneg _) hB
    rw [norm_div, norm_neg, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
    refine one_div_le_one_div_of_le hε0 ?_
    have h1 := norm_sub_norm_le (1 : ℂ) (z * Complex.exp (-(θ * Complex.I)))
    rw [norm_one, norm_mul_exp] at h1
    rw [← neg_mul, ← Complex.ofReal_neg] at h1
    linarith [hball z hz]
  · refine Eventually.of_forall fun θ _ z hz => ?_
    have h1 : HasDerivAt (fun w : ℂ => 1 - w * Complex.exp (-(θ * Complex.I)))
        (-Complex.exp (-(θ * Complex.I))) z := by
      have := ((hasDerivAt_id z).mul_const (Complex.exp (-(θ * Complex.I)))).const_sub 1
      simpa using this
    exact (h1.clog (one_sub_mem_slitPlane (hlt z hz) θ)).const_mul _

/-- The point of the disc with the angle `φ` and the height `s`. -/
def dpt (s φ : ℝ) : ℂ := Complex.exp (-s + φ * Complex.I)

theorem norm_dpt (s φ : ℝ) : ‖dpt s φ‖ = Real.exp (-s) := by
  simp [dpt, Complex.norm_exp]

theorem dpt_eq (s φ : ℝ) : dpt s φ = Real.exp (-s) * circleMap 0 1 φ := by
  simp [dpt, circleMap, Complex.exp_add]

theorem exists_dpt {w : ℂ} (hw : w ≠ 0) : ∃ φ, w = dpt (-Real.log ‖w‖) φ := by
  refine ⟨Complex.arg w, ?_⟩
  have h : (‖w‖ : ℂ) = Complex.exp (Real.log ‖w‖) := by
    rw [← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hw)]
  rw [dpt, Complex.exp_add, Complex.ofReal_neg, neg_neg, ← h]
  exact (Complex.norm_mul_exp_arg_mul_I w).symm

theorem re_lfun (hm : IsCirc m B) {s : ℝ} (hs : 0 < s) (φ : ℝ) :
    (lfun m (dpt s φ)).re = cpot s m φ - s / 2 * cavg m := by
  have hw : ‖dpt s φ‖ < 1 := by rw [norm_dpt]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hle : volume.restrict (Set.uIoc 0 (2 * Real.pi)) ≤ (volume : Measure ℝ) :=
    Measure.restrict_le_self
  have hint : IntervalIntegrable (fun θ : ℝ =>
      (m θ : ℂ) * Complex.log (1 - dpt s φ * Complex.exp (-(θ * Complex.I)))) volume 0
      (2 * Real.pi) := by
    rw [intervalIntegrable_iff]
    refine Integrable.mono' (g := fun _ => B * (‖dpt s φ‖ / (1 - ‖dpt s φ‖) + Real.log 2 + 5))
      (intervalIntegrable_iff.1 intervalIntegrable_const) (aesm_lfun hm _ _ hle) ?_
    filter_upwards [ae_restrict_of_ae hm.bdd] with θ hθ
    rw [norm_mul]
    exact mul_le_mul (by simpa using hθ) (norm_log_one_sub_le hw le_rfl θ) (norm_nonneg _)
      hm.bound_nonneg
  have hre : ∀ θ : ℝ, ((m θ : ℂ) * Complex.log (1 - dpt s φ * Complex.exp (-(θ * Complex.I)))).re =
      lk s (φ - θ) * m θ - s / 2 * m θ := fun θ => by
    rw [Complex.re_ofReal_mul, Complex.log_re]
    have h1 := log_norm_circle_sub s (θ - φ) (Or.inl hs.ne')
    have h2 : ‖1 - dpt s φ * Complex.exp (-(θ * Complex.I))‖ =
        ‖circleMap 0 1 (θ - φ) - (Real.exp (-s) : ℂ)‖ := by
      have h3 : circleMap 0 1 (θ - φ) - (Real.exp (-s) : ℂ) =
          Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I) *
            (1 - dpt s φ * Complex.exp (-(θ * Complex.I))) := by
        rw [mul_sub, mul_one, dpt, ← Complex.exp_add, ← Complex.exp_add]
        simp only [circleMap, Complex.ofReal_one, one_mul, zero_add, Complex.ofReal_exp]
        congr 2
        push_cast
        ring
      rw [h3, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [h2, h1, ← lk_neg s (θ - φ), neg_sub]
    ring
  have hint2 : IntervalIntegrable (fun θ => lk s (φ - θ) * m θ) volume 0 (2 * Real.pi) := by
    refine hm.mul_integrable ?_
    have := (intervalIntegrable_lk s φ (φ - 2 * Real.pi)).comp_sub_left φ
    simpa using this
  rw [lfun, Complex.smul_re, cpot_eq hm]
  have h := Complex.reCLM.intervalIntegral_comp_comm hint
  simp only [Complex.reCLM_apply] at h
  rw [← h]
  simp only [hre]
  rw [← cavg_const_mul, ← cavg_sub hint2 ((hm.intervalIntegrable _ _).const_mul _)]
  rfl

/-- **The maximum principle.** A bound `M e^{cpot 0 m}` of a polynomial on the circle gives the bound
`M e^{cpot s m - (s/2) cavg m}` at every height `s ≥ 0`. -/
theorem norm_eval_dpt_le (hm : IsCirc m B) (P : ℂ[X]) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ φ, ‖P.eval (dpt 0 φ)‖ ≤ M * Real.exp (cpot 0 m φ)) {s : ℝ} (hs : 0 ≤ s) (φ : ℝ) :
    ‖P.eval (dpt s φ)‖ ≤ M * Real.exp (cpot s m φ - s / 2 * cavg m) := by
  rcases hs.eq_or_lt with h0 | hs0
  · subst h0
    simpa using h φ
  have hB := hm.bound_nonneg
  set f : ℂ → ℂ := fun w => P.eval w * Complex.exp (-lfun m w) with hf
  have hfd : ∀ w, ‖w‖ < 1 → DifferentiableAt ℂ f w := fun w hw =>
    P.differentiable.differentiableAt.mul (differentiableAt_lfun hm hw).neg.cexp
  have hnf : ∀ s' : ℝ, 0 < s' → ∀ ψ, ‖f (dpt s' ψ)‖ =
      ‖P.eval (dpt s' ψ)‖ * Real.exp (-(cpot s' m ψ - s' / 2 * cavg m)) := fun s' hs' ψ => by
    rw [hf]
    simp only [norm_mul, Complex.norm_exp, Complex.neg_re, re_lfun hm hs']
  set K := Real.exp (B * cavg fun t => |lk 0 t|) with hK
  have havg : |cavg m| ≤ B := by
    have := abs_cavg_mul_le hm (intervalIntegrable_const (c := (1 : ℝ)))
    simpa [cavg_const] using this
  have hexp : ∀ s' : ℝ, 0 < s' → ∀ ψ, Real.exp (-(cpot s' m ψ - s' / 2 * cavg m)) ≤
      Real.exp (-cpot 0 m ψ) * Real.exp (B * s') := fun s' hs' ψ => by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := (abs_le.1 (abs_cpot_sub_le hm hs'.le ψ)).1
    have h2 := (abs_le.1 havg).2
    nlinarith
  have hsphere : ∀ η > 0, ∀ᶠ s' : ℝ in 𝓝[>] 0, ∀ ψ,
      ‖f (dpt s' ψ)‖ ≤ (M + η * K) * Real.exp (B * s') := fun η hη => by
    have huc := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous
      (f := fun w => P.eval w) P.continuous.continuousOn
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc η hη
    have hev : ∀ᶠ s' : ℝ in 𝓝[>] 0, 1 - Real.exp (-s') < δ := by
      have : Tendsto (fun s' : ℝ => 1 - Real.exp (-s')) (𝓝 0) (𝓝 (1 - Real.exp (-0))) :=
        Continuous.tendsto (by fun_prop) 0
      rw [neg_zero, Real.exp_zero, sub_self] at this
      exact (this.eventually (gt_mem_nhds hδ)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hev, self_mem_nhdsWithin] with s' h1 hs' ψ
    have hs'' : 0 < s' := hs'
    have h2 : ‖P.eval (dpt s' ψ)‖ ≤ M * Real.exp (cpot 0 m ψ) + η := by
      have h3 := hδ' (dpt s' ψ) (by
        rw [mem_closedBall_zero_iff, norm_dpt]
        exact Real.exp_le_one_iff.2 (by linarith)) (dpt 0 ψ) (by
        rw [mem_closedBall_zero_iff, norm_dpt]; simp) (by
        rw [dist_eq_norm, dpt_eq, dpt_eq, ← sub_mul, norm_mul]
        have h4 : ‖circleMap 0 1 ψ‖ = 1 := by simp
        rw [h4, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
          neg_zero, Real.exp_zero, abs_of_nonneg]
        · exact h1
        · have := Real.exp_le_one_iff.2 (by linarith : -s' ≤ 0)
          linarith)
      rw [dist_eq_norm] at h3
      have h5 := norm_sub_norm_le (P.eval (dpt s' ψ)) (P.eval (dpt 0 ψ))
      linarith [h ψ]
    rw [hnf s' hs'']
    have hK' : Real.exp (-cpot 0 m ψ) ≤ K :=
      Real.exp_le_exp.2 ((neg_le_abs _).trans (abs_cpot_zero_le hm ψ))
    calc ‖P.eval (dpt s' ψ)‖ * Real.exp (-(cpot s' m ψ - s' / 2 * cavg m))
        ≤ (M * Real.exp (cpot 0 m ψ) + η) * (Real.exp (-cpot 0 m ψ) * Real.exp (B * s')) :=
          mul_le_mul h2 (hexp s' hs'' ψ) (Real.exp_pos _).le (by positivity)
      _ = (M + η * Real.exp (-cpot 0 m ψ)) * Real.exp (B * s') := by
          have : Real.exp (cpot 0 m ψ) * Real.exp (-cpot 0 m ψ) = 1 := by
            rw [← Real.exp_add]; simp
          linear_combination M * Real.exp (B * s') * this
      _ ≤ (M + η * K) * Real.exp (B * s') := by gcongr
  have hmain : ∀ η > 0, ‖f (dpt s φ)‖ ≤ M + η * K := fun η hη => by
    have hlim : Tendsto (fun s' : ℝ => (M + η * K) * Real.exp (B * s')) (𝓝[>] 0)
        (𝓝 (M + η * K)) := by
      have : Tendsto (fun s' : ℝ => (M + η * K) * Real.exp (B * s')) (𝓝 0)
          (𝓝 ((M + η * K) * Real.exp (B * 0))) := Continuous.tendsto (by fun_prop) 0
      rw [mul_zero, Real.exp_zero, mul_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [hsphere η hη, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs0)] with s' h1 h2 h3
    have hs' : (0 : ℝ) < s' := h2
    have hlt : Real.exp (-s') < 1 := Real.exp_lt_one_iff.2 (by linarith)
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball 0 (Real.exp (-s')))
      Metric.isBounded_ball ?_ ?_ (subset_closure ?_)
    · refine DifferentiableOn.diffContOnCl fun w hw => ?_
      rw [closure_ball _ (Real.exp_pos _).ne', mem_closedBall_zero_iff] at hw
      exact (hfd w (hw.trans_lt hlt)).differentiableWithinAt
    · intro w hw
      rw [frontier_ball _ (Real.exp_pos _).ne', mem_sphere_zero_iff_norm] at hw
      obtain ⟨ψ, hψ⟩ := exists_dpt (w := w) (norm_pos_iff.1 (hw ▸ Real.exp_pos _))
      rw [hw, Real.log_exp, neg_neg] at hψ
      rw [hψ]
      exact h1 ψ
    · rw [mem_ball_zero_iff, norm_dpt]
      exact Real.exp_lt_exp.2 (by linarith [Set.mem_Iio.1 h3])
  have hfin : ‖f (dpt s φ)‖ ≤ M := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hK0 : 0 < K := Real.exp_pos _
    have := hmain (ε / K) (by positivity)
    rwa [div_mul_cancel₀ _ hK0.ne'] at this
  rw [hnf s hs0, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at hfin
  exact hfin

/-- At a maximum point of a potential on the circle. -/
theorem cpot_le_of_isMax (hm : IsCirc m B) {φ₀ : ℝ} (h : ∀ φ, cpot 0 m φ ≤ cpot 0 m φ₀) {s : ℝ}
    (hs : 0 ≤ s) : cpot s m φ₀ - cpot 0 m φ₀ ≤ s / 2 * cavg m := by
  have hm' := hm.const_mul (-1)
  have h1 := norm_eval_dpt_le hm' (1 : ℂ[X]) (Real.exp_pos (cpot 0 m φ₀)).le (fun φ => by
    rw [cpot_const_mul, eval_one, norm_one, ← Real.exp_add]
    exact Real.one_le_exp (by linarith [h φ])) hs φ₀
  rw [cpot_const_mul, cavg_const_mul, eval_one, norm_one, ← Real.exp_add, Real.one_le_exp_iff] at h1
  linarith

end ExponentialWindow
