/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.CutOff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The tail of the trace in the frequency

The bound for the tails in Lemma 8 of the written proof, for a cut-off `ψ` of `CutOff.lean` with an exponent `k` as in
`exists_reg` (the norm of `u(cos θ) sin^{2k} θ` in `L²(0, π)` is at most a constant times the norm of `u` in `L²(w)`) and an
orthonormal system `u_j` of null polynomials of degree less than `p ≤ γ n`, with a fixed `γ ≥ 1`: the integral of
`Φ_n(ξ) = ∑_j |∫ û_j ψ e_ξ|²` over `|ξ| > X` is at most `C/X²` for every `X > 0`, uniformly in `n ≥ 2`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

theorem hasDerivAt_wave (ξ : ℝ) {s : ℝ → ℝ} {s' θ : ℝ} (h : HasDerivAt s s' θ) :
    HasDerivAt (fun θ => wave ξ (s θ)) (((2 * Real.pi * ξ * s' : ℝ) * Complex.I) * wave ξ (s θ)) θ := by
  unfold wave
  have h1 : HasDerivAt (fun θ => ((2 * Real.pi * ξ * s θ : ℝ) : ℂ) * Complex.I)
      ((2 * Real.pi * ξ * s' : ℝ) * Complex.I) θ := ((h.const_mul (2 * Real.pi * ξ)).ofReal_comp).mul_const _
  exact h1.cexp.congr_deriv (by ring)

variable {r : ℝ → ℝ} {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) (hr : IsDesign r)

/-- The derivative of `u(cos θ) sin^{2k} θ χ(θ)`. -/
def cutD (k : ℕ) (χ χ' : ℝ → ℝ) (u : ℝ[X]) (θ : ℝ) : ℝ :=
  tr1 (reg k u) θ * χ θ + trv (reg k u) θ * χ' θ

include hα hβ hr

theorem IsCut.continuous {k : ℕ} {ψ χ χ' : ℝ → ℝ} {a b : ℝ} (h : IsCut r α β k ψ χ χ' a b) : Continuous χ :=
  continuous_iff_continuousAt.2 fun θ => (h.deriv θ).continuousAt

theorem IsCut.continuous_cutD {k : ℕ} {ψ χ χ' : ℝ → ℝ} {a b : ℝ} (h : IsCut r α β k ψ χ χ' a b) (u : ℝ[X]) :
    Continuous (cutD k χ χ' u) :=
  ((continuous_tr1 _).mul (h.continuous hα hβ hr)).add ((continuous_trv _).mul h.cont)

/-- Integration by parts. -/
theorem IsCut.by_parts {k : ℕ} {ψ χ χ' : ℝ → ℝ} {a b : ℝ} (h : IsCut r α β k ψ χ χ' a b) (u : ℝ[X])
    (closed : Bool) (n : ℕ) (ξ : ℝ) : ((2 * Real.pi * ξ * levN closed n : ℝ) * Complex.I) *
      pcoef r α β closed n ψ ξ u =
        -∫ θ, ((cutD k χ χ' u θ : ℝ) : ℂ) * wave ξ (phs r closed n θ) ∂angM := by
  have hpi := Real.pi_pos
  have hχ := h.continuous hα hβ hr
  set U : ℝ → ℂ := fun θ => ((trv (reg k u) θ * χ θ : ℝ) : ℂ) with hU
  set V : ℝ → ℂ := fun θ => wave ξ (phs r closed n θ) with hV
  set V' : ℝ → ℂ := fun θ => ((2 * Real.pi * ξ * (levN closed n * adens r θ) : ℝ) * Complex.I) * V θ with hV'
  have hVc : Continuous V := (continuous_wave ξ).comp (continuous_phs hr closed n)
  have hUc : Continuous U := Complex.continuous_ofReal.comp ((continuous_trv _).mul hχ)
  have hV'c : Continuous V' := by
    refine (Continuous.mul (Complex.continuous_ofReal.comp ?_) continuous_const).mul hVc
    exact continuous_const.mul (continuous_const.mul (continuous_adens hr))
  have hDc : Continuous fun θ => ((cutD k χ χ' u θ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (h.continuous_cutD hα hβ hr u)
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := 0) (b := Real.pi) (u := U)
    (v := V) (u' := fun θ => ((cutD k χ χ' u θ : ℝ) : ℂ)) (v' := V') hUc.continuousOn hVc.continuousOn
    (fun θ _ => ((hasDerivAt_trv (reg k u) θ).mul (h.deriv θ)).ofReal_comp)
    (fun θ hθ => by
      rw [min_eq_left hpi.le, max_eq_right hpi.le] at hθ
      refine hasDerivAt_wave ξ ?_
      exact ((hasDerivAt_tph hr hθ).const_mul _).sub_const _)
    (hDc.intervalIntegrable _ _) (hV'c.intervalIntegrable _ _)
  have hU0 : U 0 = 0 := by
    have := (h.off 0 fun h0 => absurd h0.1 (not_le.2 h.ha)).1
    simp [hU, this]
  have hUpi : U Real.pi = 0 := by
    have := (h.off Real.pi fun h0 => absurd h0.2 (not_le.2 h.hb)).1
    simp [hU, this]
  rw [hU0, hUpi, zero_mul, zero_mul, sub_zero, zero_sub] at h1
  have hset : ∀ f : ℝ → ℂ, ∫ θ, f θ ∂angM = ∫ θ in (0 : ℝ)..Real.pi, f θ := fun f => by
    rw [angM, intervalIntegral.integral_of_le hpi.le, integral_Ioc_eq_integral_Ioo]
  rw [hset, ← h1, ← hset, pcoef, ← integral_const_mul]
  refine integral_congr_ae (ae_angM.2 (Eventually.of_forall fun θ hθ => ?_))
  have h2 := (omg_pos hα hβ hθ).ne'
  have h3 : hatf α β u θ * ψ θ = trv (reg k u) θ * χ θ * adens r θ := by
    rw [h.eq θ hθ, trv_reg, hatf]
    field_simp
  beta_reduce
  rw [h3]
  simp only [hU, hV', hV]
  push_cast
  ring

/-- The bound for the tail of one coefficient. -/
theorem IsCut.lintegral_tail {k : ℕ} {ψ χ χ' : ℝ → ℝ} {a b : ℝ} (h : IsCut r α β k ψ χ χ' a b) (u : ℝ[X])
    (closed : Bool) {n : ℕ} (hn : 2 ≤ n) {X : ℝ} (hX : 0 < X) :
    ∫⁻ ξ in {ξ : ℝ | X < |ξ|}, ENNReal.ofReal (‖pcoef r α β closed n ψ ξ u‖ ^ 2) ≤
      ENNReal.ofReal (1 / (X ^ 2 * levN closed n ^ 3) * ∫ θ, cutD k χ χ' u θ ^ 2 / adens r θ ∂angM) := by
  have hpi := Real.pi_gt_three
  have hN : 0 < levN closed n := by
    have := (levN_bounds closed n).1
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set N := levN closed n with hNdef
  set G : ℝ → ℂ := fun θ => ((cutD k χ χ' u θ : ℝ) : ℂ) with hG
  have hGn : ∀ θ, ‖G θ‖ ^ 2 = cutD k χ χ' u θ ^ 2 := fun θ => by
    rw [hG, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hDc := h.continuous_cutD hα hβ hr u
  have hGi : Integrable G angM := by
    have : Continuous G := Complex.continuous_ofReal.comp hDc
    exact (this.integrableOn_Icc (a := 0) (b := Real.pi)).mono_set Set.Ioo_subset_Icc_self
  have hK : Set.Icc a b ⊆ Set.Ioo 0 Real.pi := fun t ht => ⟨h.ha.trans_le ht.1, ht.2.trans_lt h.hb⟩
  have hG2 : Integrable (fun θ => ‖G θ‖ ^ 2 / adens r θ) angM := by
    simp only [hGn]
    have h1 : ContinuousOn (fun θ => cutD k χ χ' u θ ^ 2 / adens r θ) (Set.Icc a b) :=
      (hDc.pow 2).continuousOn.div (continuous_adens hr).continuousOn fun θ hθ => (adens_pos hr (hK hθ)).ne'
    have h2 : IntegrableOn (fun θ => cutD k χ χ' u θ ^ 2 / adens r θ) (Set.Icc a b) :=
      h1.integrableOn_compact isCompact_Icc
    have h3 : (fun θ => cutD k χ χ' u θ ^ 2 / adens r θ) =
        (Set.Icc a b).indicator fun θ => cutD k χ χ' u θ ^ 2 / adens r θ := by
      ext θ
      by_cases hθ : θ ∈ Set.Icc a b
      · rw [Set.indicator_of_mem hθ]
      · rw [Set.indicator_of_notMem hθ, cutD, (h.off θ hθ).1, (h.off θ hθ).2]
        simp
    rw [h3]
    exact ((integrable_indicator_iff measurableSet_Icc).2 h2).restrict
  have hP := lintegral_wave_sq hr hGi hG2 closed hn
  have hS : MeasurableSet {ξ : ℝ | X < |ξ|} := (isOpen_lt continuous_const continuous_abs).measurableSet
  have h1 : ∀ ξ ∈ {ξ : ℝ | X < |ξ|}, ENNReal.ofReal (‖pcoef r α β closed n ψ ξ u‖ ^ 2) ≤
      ENNReal.ofReal (1 / (X * N) ^ 2) * ENNReal.ofReal (‖∫ θ, G θ * wave ξ (phs r closed n θ) ∂angM‖ ^ 2) :=
    fun ξ hξ => by
      have hξ' : X < |ξ| := hξ
      have h2 := congrArg norm (h.by_parts hα hβ hr u closed n ξ)
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h2
      have h3 : X * N ≤ |2 * Real.pi * ξ * levN closed n| := by
        rw [abs_mul, abs_mul, abs_of_pos hN, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        refine mul_le_mul_of_nonneg_right ?_ hN.le
        nlinarith
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [← h2, mul_comm]
      exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  calc _ ≤ ∫⁻ ξ in {ξ : ℝ | X < |ξ|}, ENNReal.ofReal (1 / (X * N) ^ 2) *
          ENNReal.ofReal (‖∫ θ, G θ * wave ξ (phs r closed n θ) ∂angM‖ ^ 2) := setLIntegral_mono' hS h1
    _ ≤ ∫⁻ ξ, ENNReal.ofReal (1 / (X * N) ^ 2) *
          ENNReal.ofReal (‖∫ θ, G θ * wave ξ (phs r closed n θ) ∂angM‖ ^ 2) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (1 / (X ^ 2 * N ^ 3) * ∫ θ, cutD k χ χ' u θ ^ 2 / adens r θ ∂angM) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hP, ← hNdef, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [hGn]
      field_simp

/-- The bound for the tail of the trace. -/
theorem IsCut.tail {k : ℕ} {ψ χ χ' : ℝ → ℝ} {a b : ℝ} (h : IsCut r α β k ψ χ χ' a b) {c : ℝ} (hc : 0 < c)
    (hk : ∀ u : ℝ[X], ∫ θ in (0 : ℝ)..Real.pi, trv (reg k u) θ ^ 2 ≤ c * normSq (jacobi α β) u) {γ : ℝ}
    (hγ : 1 ≤ γ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (closed : Bool) (n : ℕ), 2 ≤ n → ∀ (x : Fin n → ℝ) (p j : ℕ)
      (u : Fin j → ℝ[X]), (p : ℝ) ≤ γ * n → j ≤ p → IsNullSys α β x p u → ∀ X : ℝ, 0 < X →
        ∫⁻ ξ in {ξ : ℝ | X < |ξ|}, ENNReal.ofReal (∑ i, ‖pcoef r α β closed n ψ ξ (u i)‖ ^ 2) ≤
          ENNReal.ofReal (C / X ^ 2) := by
  have hpi := Real.pi_pos
  have hK : Set.Icc a b ⊆ Set.Ioo 0 Real.pi := fun t ht => ⟨h.ha.trans_le ht.1, ht.2.trans_lt h.hb⟩
  have hχ := h.continuous hα hβ hr
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc a b) hχ.continuousOn
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc a b) h.cont.continuousOn
  obtain ⟨θm, hθm, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 h.hab)
    (continuous_adens hr).continuousOn
  set a₀ := adens r θm with ha₀
  have ha0 : 0 < a₀ := adens_pos hr (hK hθm)
  set B := 2 * (M1 ^ 2 + M2 ^ 2) / a₀ with hB
  have hB0 : 0 ≤ B := by positivity
  -- the integral of the square of the derivative
  have hD : ∀ (u : ℝ[X]) (p : ℕ), u.degree < p → normSq (jacobi α β) u ≤ 1 →
      ∫ θ, cutD k χ χ' u θ ^ 2 / adens r θ ∂angM ≤ B * (((p + 2 * k : ℕ) : ℝ) ^ 2 + 1) * c := fun u p hu hu1 => by
    have h1 : ∀ θ ∈ Set.Ioo 0 Real.pi, cutD k χ χ' u θ ^ 2 / adens r θ ≤
        B * (tr1 (reg k u) θ ^ 2 + trv (reg k u) θ ^ 2) := fun θ hθ => by
      by_cases hθ' : θ ∈ Set.Icc a b
      · have h2 : a₀ ≤ adens r θ := hmin hθ'
        have h3 : χ θ ^ 2 ≤ M1 ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM1 θ hθ') 2
        have h4 : χ' θ ^ 2 ≤ M2 ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM2 θ hθ') 2
        have h5 : cutD k χ χ' u θ ^ 2 ≤ 2 * (M1 ^ 2 + M2 ^ 2) * (tr1 (reg k u) θ ^ 2 + trv (reg k u) θ ^ 2) := by
          rw [cutD]
          have a1 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (tr1 (reg k u) θ))
          have a2 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (trv (reg k u) θ))
          have a3 := mul_nonneg (sq_nonneg M1) (sq_nonneg (trv (reg k u) θ))
          have a4 := mul_nonneg (sq_nonneg M2) (sq_nonneg (tr1 (reg k u) θ))
          nlinarith [sq_nonneg (tr1 (reg k u) θ * χ θ - trv (reg k u) θ * χ' θ)]
        calc cutD k χ χ' u θ ^ 2 / adens r θ ≤ cutD k χ χ' u θ ^ 2 / a₀ :=
              div_le_div_of_nonneg_left (sq_nonneg _) ha0 h2
          _ ≤ 2 * (M1 ^ 2 + M2 ^ 2) * (tr1 (reg k u) θ ^ 2 + trv (reg k u) θ ^ 2) / a₀ :=
            div_le_div_of_nonneg_right h5 ha0.le
          _ = _ := by rw [hB]; ring
      · rw [cutD, (h.off θ hθ').1, (h.off θ hθ').2]
        simp only [mul_zero, add_zero]
        rw [zero_pow two_ne_zero, zero_div]
        positivity
    have hc1 : Integrable (fun θ => tr1 (reg k u) θ ^ 2) angM :=
      (((continuous_tr1 (reg k u)).pow 2).integrableOn_Icc (a := 0) (b := Real.pi)).mono_set Set.Ioo_subset_Icc_self
    have hc2 : Integrable (fun θ => trv (reg k u) θ ^ 2) angM :=
      (((continuous_trv (reg k u)).pow 2).integrableOn_Icc (a := 0) (b := Real.pi)).mono_set Set.Ioo_subset_Icc_self
    have h2 : ∫ θ, cutD k χ χ' u θ ^ 2 / adens r θ ∂angM ≤
        ∫ θ, B * (tr1 (reg k u) θ ^ 2 + trv (reg k u) θ ^ 2) ∂angM :=
      integral_mono_of_nonneg (ae_angM.2 (Eventually.of_forall fun θ hθ =>
        div_nonneg (sq_nonneg _) (adens_pos hr hθ).le)) ((hc1.add hc2).const_mul B)
        (ae_angM.2 (Eventually.of_forall h1))
    rw [integral_const_mul, integral_add hc1 hc2, integral_angM (fun θ => tr1 (reg k u) θ ^ 2),
      integral_angM (fun θ => trv (reg k u) θ ^ 2)] at h2
    have h3 := integral_tr1_sq_le (g := reg k u) (p := p + 2 * k) (degree_reg_lt hu)
    have h4 := hk u
    have h5 : ∫ θ in (0 : ℝ)..Real.pi, trv (reg k u) θ ^ 2 ≤ c := h4.trans (by nlinarith)
    refine h2.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hB0
    have h6 : (0 : ℝ) ≤ ((p + 2 * k : ℕ) : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h5 h6]
  refine ⟨8 * γ * (B * ((γ + 2 * k) ^ 2 + 1) * c), by positivity, fun closed n hn x p j u hpγ hjp hu X hX => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hN : (n : ℝ) / 2 ≤ levN closed n := by
    have := (levN_bounds closed n).1
    linarith
  have hN0 : 0 < levN closed n := by linarith
  have hu1 : ∀ i, normSq (jacobi α β) (u i) ≤ 1 := fun i => by
    rw [normSq_eq_integral hα hβ]
    have h1 := hu.2 i i
    rw [ite_eq_left rfl] at h1
    rw [← h1]
    exact le_of_eq (integral_congr_ae (Eventually.of_forall fun θ => by ring))
  set D := B * (((p + 2 * k : ℕ) : ℝ) ^ 2 + 1) * c with hDdef
  have hD0 : 0 ≤ D := by positivity
  have h1 : ∀ ξ, ENNReal.ofReal (∑ i, ‖pcoef r α β closed n ψ ξ (u i)‖ ^ 2) =
      ∑ i, ENNReal.ofReal (‖pcoef r α β closed n ψ ξ (u i)‖ ^ 2) := fun ξ =>
    ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _
  have hmeas : ∀ i, Measurable fun ξ => ENNReal.ofReal (‖pcoef r α β closed n ψ ξ (u i)‖ ^ 2) := fun i => by
    refine (((continuous_integral_wave (μ := angM) (F := fun θ => ((hatf α β (u i) θ * ψ θ : ℝ) : ℂ))
      (memLp_mul_integrable (memLp_hatf hα hβ _) (h.memLp hα hβ hr)).ofReal
      (continuous_phs hr closed n).measurable).norm.pow 2)).measurable.ennreal_ofReal
  simp only [h1]
  rw [lintegral_finsetSum _ fun i _ => hmeas i]
  calc _ ≤ ∑ _i : Fin j, ENNReal.ofReal (1 / (X ^ 2 * levN closed n ^ 3) * D) := by
        refine Finset.sum_le_sum fun i _ => (h.lintegral_tail hα hβ hr (u i) closed hn hX).trans
          (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_left (hD (u i) p (hu.1 i).1 (hu1 i)) (by positivity)
    _ = ENNReal.ofReal (j * (1 / (X ^ 2 * levN closed n ^ 3) * D)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : (j : ℝ) ≤ γ * n := le_trans (by exact_mod_cast hjp) hpγ
        have h3 : D ≤ B * ((γ + 2 * k) ^ 2 + 1) * c * (n : ℝ) ^ 2 := by
          have a1 : ((p + 2 * k : ℕ) : ℝ) ≤ (γ + 2 * k) * n := by
            push_cast
            have : (2 * k : ℝ) ≤ 2 * k * n := le_mul_of_one_le_right (by positivity) (by linarith)
            linarith
          have a2 := pow_le_pow_left₀ (by positivity) a1 2
          rw [mul_pow] at a2
          have a3 : ((p + 2 * k : ℕ) : ℝ) ^ 2 + 1 ≤ ((γ + 2 * k) ^ 2 + 1) * (n : ℝ) ^ 2 := by nlinarith
          rw [hDdef]
          calc B * (((p + 2 * k : ℕ) : ℝ) ^ 2 + 1) * c ≤ B * (((γ + 2 * k) ^ 2 + 1) * (n : ℝ) ^ 2) * c := by
                gcongr
            _ = _ := by ring
        have h4 : (n : ℝ) ^ 3 / 8 ≤ levN closed n ^ 3 := by
          calc (n : ℝ) ^ 3 / 8 = ((n : ℝ) / 2) ^ 3 := by ring
            _ ≤ _ := pow_le_pow_left₀ (by positivity) hN 3
        have h5 : 1 / (X ^ 2 * levN closed n ^ 3) ≤ 1 / (X ^ 2 * ((n : ℝ) ^ 3 / 8)) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h4 (by positivity))
        calc (j : ℝ) * (1 / (X ^ 2 * levN closed n ^ 3) * D) ≤
              (γ * n) * (1 / (X ^ 2 * ((n : ℝ) ^ 3 / 8)) * (B * ((γ + 2 * k) ^ 2 + 1) * c * (n : ℝ) ^ 2)) := by
              gcongr
          _ = _ := by field_simp

end

end ExponentialWindow
