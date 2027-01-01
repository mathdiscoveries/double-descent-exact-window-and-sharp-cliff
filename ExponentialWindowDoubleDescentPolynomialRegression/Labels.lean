/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.PhaseSubst

/-!
# Counting the frequencies

For a frequency `ξ` and the ratio `m = h_γ/ρ` at a point, the integers `k` with `|k + ξ| < m/2` are the
set `KK_ξ` of section 5 of the written proof. It is an interval of integers. If it is not empty, its least
element is `labLo ξ m`. Its number of elements is always `labN ξ m = J_ξ`. The factor `dfac ξ m` is `d_ξ`, and
`vmul ξ m s` is the wave combination `e_ξ - J_ξ^{-1} ∑_{k ∈ KK_ξ} e_{ξ+k}` of Lemma 7(ii) where
`|ξ| < m/2`, and `0` elsewhere.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

/-- The least integer `k` with `k + ξ > -m/2`. -/
def labLo (ξ m : ℝ) : ℤ := ⌊-(m / 2) - ξ⌋ + 1

/-- The least integer `k` with `k + ξ ≥ m/2`. -/
def labHi (ξ m : ℝ) : ℤ := ⌈m / 2 - ξ⌉

/-- The number of the integers `k` with `|k + ξ| < m/2`. -/
def labN (ξ m : ℝ) : ℕ := (labHi ξ m - labLo ξ m).toNat

/-- `ξ` is admissible at a point with the ratio `m`: neither `m/2 + ξ` nor `m/2 - ξ` is an integer. -/
def AdmF (ξ m : ℝ) : Prop := (∀ k : ℤ, m / 2 + ξ ≠ k) ∧ ∀ k : ℤ, m / 2 - ξ ≠ k

/-- The factor `d_ξ`. -/
def dfac (ξ m : ℝ) : ℝ := if |ξ| < m / 2 then 1 - 1 / (labN ξ m : ℝ) else 0

/-- The part of the wave `e_ξ` that is orthogonal to all null polynomials in the limit. -/
def amul (ξ m s : ℝ) : ℂ :=
  if |ξ| < m / 2 then (1 / (labN ξ m : ℂ)) * wsum (ξ + labLo ξ m) (labN ξ m) s else wave ξ s

/-- The rest `e_ξ - amul`. -/
def vmul (ξ m s : ℝ) : ℂ := wave ξ s - amul ξ m s

theorem AdmF.lo {ξ m : ℝ} (h : AdmF ξ m) : ξ + labLo ξ m - 1 < -(m / 2) := by
  have h1 := Int.floor_le (-(m / 2) - ξ)
  have h2 : (⌊-(m / 2) - ξ⌋ : ℝ) ≠ -(m / 2) - ξ := fun h3 => h.1 (-⌊-(m / 2) - ξ⌋) (by push_cast; linarith)
  have h3 := lt_of_le_of_ne h1 h2
  rw [labLo]
  push_cast
  linarith

theorem lo_gt (ξ m : ℝ) : -(m / 2) < ξ + labLo ξ m := by
  have h1 := Int.lt_floor_add_one (-(m / 2) - ξ)
  rw [labLo]
  push_cast
  linarith

theorem AdmF.hi {ξ m : ℝ} (h : AdmF ξ m) : m / 2 < ξ + labHi ξ m := by
  have h1 := Int.le_ceil (m / 2 - ξ)
  have h2 := lt_of_le_of_ne h1 (h.2 _)
  rw [labHi]
  linarith

theorem hi_lt (ξ m : ℝ) : ξ + labHi ξ m - 1 < m / 2 := by
  have h1 := Int.ceil_lt_add_one (m / 2 - ξ)
  rw [labHi]
  linarith

theorem AdmF.lo_lt_hi {ξ m : ℝ} (h : AdmF ξ m) (hm : 1 ≤ m) : labLo ξ m < labHi ξ m := by
  have h1 := h.lo
  have h2 := h.hi
  have h3 : ((labLo ξ m : ℤ) : ℝ) < labHi ξ m := by linarith
  exact_mod_cast h3

theorem AdmF.labN_eq {ξ m : ℝ} (h : AdmF ξ m) (hm : 1 ≤ m) : labLo ξ m + (labN ξ m : ℤ) = labHi ξ m := by
  have := h.lo_lt_hi hm
  rw [labN, Int.toNat_of_nonneg (by lia)]
  ring

theorem AdmF.labN_pos {ξ m : ℝ} (h : AdmF ξ m) (hm : 1 ≤ m) : 1 ≤ labN ξ m := by
  have h1 := h.lo_lt_hi hm
  have h2 := h.labN_eq hm
  lia

theorem AdmF.abs_lt_iff {ξ m : ℝ} (h : AdmF ξ m) (hm : 1 ≤ m) :
    |ξ| < m / 2 ↔ labLo ξ m ≤ 0 ∧ 0 < labLo ξ m + (labN ξ m : ℤ) := by
  rw [h.labN_eq hm, abs_lt]
  have h1 := h.lo
  have h2 := h.hi
  have h3 := lo_gt ξ m
  have h4 := hi_lt ξ m
  constructor
  · rintro ⟨a1, a2⟩
    constructor
    · by_contra h5
      have h6 : (1 : ℝ) ≤ labLo ξ m := by exact_mod_cast (by lia : (1 : ℤ) ≤ labLo ξ m)
      linarith
    · by_contra h5
      have h6 : (labHi ξ m : ℝ) ≤ 0 := by exact_mod_cast (not_lt.1 h5)
      linarith
  · rintro ⟨a1, a2⟩
    have h5 : (labLo ξ m : ℝ) ≤ 0 := by exact_mod_cast a1
    have h6 : (1 : ℝ) ≤ labHi ξ m := by exact_mod_cast a2
    exact ⟨by linarith, by linarith⟩

theorem dfac_mem (ξ m : ℝ) : dfac ξ m ∈ Set.Icc (0 : ℝ) 1 := by
  unfold dfac
  split_ifs
  · have h1 : (0 : ℝ) ≤ 1 / (labN ξ m : ℝ) := by positivity
    have h2 : 1 / (labN ξ m : ℝ) ≤ 1 := by
      rcases Nat.eq_zero_or_pos (labN ξ m) with h | h
      · rw [h]; simp
      · exact (div_le_one (by exact_mod_cast h)).2 (by exact_mod_cast h)
    exact ⟨by linarith, by linarith⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem norm_amul_le (ξ m s : ℝ) : ‖amul ξ m s‖ ≤ 1 := by
  unfold amul
  split_ifs
  · rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos (labN ξ m) with h | h
    · rw [h]; simp
    · have h1 : (0 : ℝ) < labN ξ m := by exact_mod_cast h
      calc 1 / (labN ξ m : ℝ) * ‖wsum (ξ + labLo ξ m) (labN ξ m) s‖ ≤ 1 / (labN ξ m : ℝ) * labN ξ m :=
            mul_le_mul_of_nonneg_left (norm_wsum_le _ _ _) (by positivity)
        _ = 1 := by field_simp
  · rw [norm_wave]

theorem norm_vmul_le (ξ m s : ℝ) : ‖vmul ξ m s‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_wave]
  linarith [norm_amul_le ξ m s]

/-! ## Measurability -/

theorem measurable_labLo : Measurable fun q : ℝ × ℝ => labLo q.1 q.2 := by
  unfold labLo
  exact (Int.measurable_floor.comp ((measurable_snd.div_const 2).neg.sub measurable_fst)).add_const 1

theorem measurable_labHi : Measurable fun q : ℝ × ℝ => labHi q.1 q.2 := by
  unfold labHi
  exact Int.measurable_ceil.comp ((measurable_snd.div_const 2).sub measurable_fst)

theorem measurable_labN : Measurable fun q : ℝ × ℝ => labN q.1 q.2 := by
  unfold labN
  exact (measurable_from_top (f := Int.toNat)).comp (measurable_labHi.sub measurable_labLo)

theorem measurableSet_abs_lt : MeasurableSet {q : ℝ × ℝ | |q.1| < q.2 / 2} :=
  measurableSet_lt (continuous_abs.measurable.comp measurable_fst) (measurable_snd.div_const 2)

theorem measurable_dfac : Measurable fun q : ℝ × ℝ => dfac q.1 q.2 := by
  unfold dfac
  exact Measurable.ite measurableSet_abs_lt
    (measurable_const.sub (measurable_const.div ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp
      measurable_labN))) measurable_const

theorem measurable_wave_fun {X : Type*} [MeasurableSpace X] {f g : X → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => wave (f x) (g x) := by
  unfold wave
  exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
    ((measurable_const.mul hf).mul hg)).mul_const _)

theorem measurable_wsum : Measurable fun q : ℕ × (ℝ × ℝ) => wsum q.2.1 q.1 q.2.2 := by
  refine measurable_from_prod_countable_right fun n => ?_
  simp only [wsum]
  exact Finset.measurable_sum _ fun j _ =>
    measurable_wave_fun (measurable_fst.add_const _) measurable_snd

theorem measurable_amul (ξ : ℝ) : Measurable fun q : ℝ × ℝ => amul ξ q.1 q.2 := by
  have h1 : Measurable fun q : ℝ × ℝ => labN ξ q.1 :=
    measurable_labN.comp (measurable_const.prodMk measurable_fst)
  have h2 : Measurable fun q : ℝ × ℝ => (labLo ξ q.1 : ℝ) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp
      (measurable_labLo.comp (measurable_const.prodMk measurable_fst))
  unfold amul
  refine Measurable.ite (measurableSet_lt measurable_const (measurable_fst.div_const 2)) ?_
    (measurable_wave_fun measurable_const measurable_snd)
  exact (measurable_const.div ((measurable_from_top (f := fun n : ℕ => (n : ℂ))).comp h1)).mul
    (measurable_wsum.comp (h1.prodMk ((measurable_const.add h2).prodMk measurable_snd)))

theorem aesm_amul {ν : Measure ℝ} (ξ : ℝ) {m s : ℝ → ℝ} (hm : AEStronglyMeasurable m ν)
    (hs : Continuous s) : AEStronglyMeasurable (fun θ => amul ξ (m θ) (s θ)) ν :=
  ((measurable_amul ξ).comp_aemeasurable
    (hm.aemeasurable.prodMk hs.measurable.aemeasurable)).aestronglyMeasurable

theorem aesm_vmul {ν : Measure ℝ} (ξ : ℝ) {m s : ℝ → ℝ} (hm : AEStronglyMeasurable m ν)
    (hs : Continuous s) : AEStronglyMeasurable (fun θ => vmul ξ (m θ) (s θ)) ν :=
  (((continuous_wave ξ).comp hs).aestronglyMeasurable).sub (aesm_amul ξ hm hs)

theorem aesm_dfac {ν : Measure ℝ} (ξ : ℝ) {m : ℝ → ℝ} (hm : AEStronglyMeasurable m ν) :
    AEStronglyMeasurable (fun θ => dfac ξ (m θ)) ν :=
  (measurable_dfac.comp_aemeasurable
    (aemeasurable_const.prodMk hm.aemeasurable)).aestronglyMeasurable

/-! ## Splitting an integral by the labels -/

/-- The label of a point: the least integer above `-m/2 - ξ` and the number of integers in `(-m/2 - ξ, m/2 - ξ)`. -/
def lab (ξ m : ℝ) : ℤ × ℕ := (labLo ξ m, labN ξ m)

theorem nullMeasurableSet_lab {ν : Measure ℝ} (ξ : ℝ) {m : ℝ → ℝ} (hm : AEStronglyMeasurable m ν)
    (c : ℤ × ℕ) : NullMeasurableSet {θ | lab ξ (m θ) = c} ν := by
  have h1 : AEMeasurable (fun θ => lab ξ (m θ)) ν :=
    (measurable_labLo.prodMk measurable_labN).comp_aemeasurable
      (aemeasurable_const.prodMk hm.aemeasurable)
  exact h1.nullMeasurable (measurableSet_singleton c)

theorem hasSum_lab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure ℝ} (ξ : ℝ)
    {m : ℝ → ℝ} (hm : AEStronglyMeasurable m ν) {f : ℝ → E} (hf : Integrable f ν) :
    HasSum (fun c : ℤ × ℕ => ∫ θ, {θ | lab ξ (m θ) = c}.indicator f θ ∂ν) (∫ θ, f θ ∂ν) := by
  have hU : ⋃ c : ℤ × ℕ, {θ | lab ξ (m θ) = c} = Set.univ := by
    ext θ
    simp
  have h := hasSum_integral_iUnion_ae (μ := ν) (f := f) (fun c => nullMeasurableSet_lab ξ hm c)
    (fun c c' hc => (Set.disjoint_left.2 fun θ h1 h2 => hc (h1.symm.trans h2)).aedisjoint)
    (by rw [hU]; exact hf.integrableOn)
  rw [hU, setIntegral_univ] at h
  refine h.congr_fun fun c => ?_
  exact integral_indicator₀ (nullMeasurableSet_lab ξ hm c)

end

section

variable {r : ℝ → ℝ} {α β γ : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β)
include hα hβ

theorem NullSmall.lin {a b d : Bool → ℕ → ℝ → ℂ} {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 angM) (c1 c2 : ℂ) {C : ℝ}
    (ha : ∀ closed n, AEStronglyMeasurable (a closed n) angM)
    (hb : ∀ closed n, AEStronglyMeasurable (b closed n) angM)
    (hC : ∀ closed n θ, ‖a closed n θ‖ ≤ C) (hC' : ∀ closed n θ, ‖b closed n θ‖ ≤ C)
    (h1 : NullSmall r α β γ a ψ) (h2 : NullSmall r α β γ b ψ)
    (hd : ∀ᵐ θ ∂angM, ψ θ ≠ 0 → ∀ closed n, d closed n θ = c1 * a closed n θ + c2 * b closed n θ) :
    NullSmall r α β γ d ψ := by
  intro ε hε
  filter_upwards [h1 (ε / (2 * (‖c1‖ + 1))) (by positivity), h2 (ε / (2 * (‖c2‖ + 1))) (by positivity)]
    with n e1 e2 closed x p u hu
  have h3 : ∫ θ, ((hatf α β u θ * ψ θ : ℝ) : ℂ) * d closed n θ ∂angM =
      c1 * ∫ θ, ((hatf α β u θ * ψ θ : ℝ) : ℂ) * a closed n θ ∂angM +
        c2 * ∫ θ, ((hatf α β u θ * ψ θ : ℝ) : ℂ) * b closed n θ ∂angM := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((nullSmall_integrable hα hβ ha hC u hψ closed n).const_mul c1)
      ((nullSmall_integrable hα hβ hb hC' u hψ closed n).const_mul c2)]
    refine integral_congr_ae ?_
    filter_upwards [hd] with θ hθ
    by_cases h0 : ψ θ = 0
    · simp [h0]
    · rw [hθ h0]
      ring
  have key : ∀ (c : ℂ) (z : ℂ), ‖z‖ ≤ ε / (2 * (‖c‖ + 1)) → ‖c * z‖ ≤ ε / 2 := fun c z hz => by
    rw [norm_mul]
    calc ‖c‖ * ‖z‖ ≤ ‖c‖ * (ε / (2 * (‖c‖ + 1))) := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      _ ≤ ε / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [norm_nonneg c]
  rw [h3]
  exact (norm_add_le _ _).trans (by linarith [key c1 _ (e1 closed x p u hu), key c2 _ (e2 closed x p u hu)])

variable (hr : IsDesign r) (hs : IsLocallyHolder r) (hγ : 1 ≤ γ)

omit hα hβ in
include hr hγ in
theorem mrat_facts : AEStronglyMeasurable (mrat r γ) angM ∧ ∀ᵐ θ ∂angM, 1 ≤ mrat r γ θ := by
  constructor
  · have h1 : AEStronglyMeasurable (dens r γ) angM :=
      (isCirc_dens hr (zero_lt_one.trans_le hγ)).aesm.restrict
    exact h1.div₀ (continuous_circRatio hr.continuousOn).aestronglyMeasurable
  · rw [ae_angM]
    filter_upwards [dens_bounds_of_one_le hr hγ] with θ h hθ
    rw [mrat, one_le_div (hr.pos _ (cos_mem_Ioo hθ))]
    exact h.1

include hr hs hγ

/-- Lemma 6(i) of the written proof: the integrals of `û ψ amul` tend to `0` for every square
integrable `ψ`, if `ξ` is admissible at almost every point. -/
theorem nullSmall_amul {ξ : ℝ} (hξ : ∀ᵐ θ ∂angM, AdmF ξ (mrat r γ θ)) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 angM) :
    NullSmall r α β γ (fun closed n θ => amul ξ (mrat r γ θ) (phs r closed n θ)) ψ := by
  obtain ⟨hm, hm1⟩ := mrat_facts (γ := γ) hr hγ
  refine nullSmall_of_orth hα hβ zero_le_one (fun closed n => aesm_amul ξ hm (continuous_phs hr closed n))
    (fun closed n θ => norm_amul_le _ _ _) hψ fun g hg H => ?_
  have hS := hasSum_lab ξ hm (memLp_mul_integrable hg hψ)
  refine hS.unique ?_
  have h0 : (fun c : ℤ × ℕ => ∫ θ, {θ | lab ξ (mrat r γ θ) = c}.indicator (fun θ => g θ * ψ θ) θ ∂angM) =
      fun _ => 0 := by
    ext ⟨K, J⟩
    set S := {θ | lab ξ (mrat r γ θ) = (K, J)} with hSdef
    have hSm := nullMeasurableSet_lab ξ hm (K, J)
    have hψS : MemLp (S.indicator ψ) 2 angM := by
      refine hψ.mono (hψ.aestronglyMeasurable.indicator₀ hSm) (Eventually.of_forall fun θ => ?_)
      rw [Set.indicator_apply]
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
    have hmem : ∀ θ, S.indicator ψ θ ≠ 0 → labLo ξ (mrat r γ θ) = K ∧ labN ξ (mrat r γ θ) = J := fun θ h => by
      have h1 : θ ∈ S := by
        by_contra h2
        exact h (Set.indicator_of_notMem h2 _)
      have h3 : lab ξ (mrat r γ θ) = (K, J) := h1
      rw [lab, Prod.mk.injEq] at h3
      exact h3
    have e1 : ∀ θ, S.indicator (fun θ => g θ * ψ θ) θ = g θ * S.indicator ψ θ := fun θ =>
      Set.indicator_mul_right _ _ _
    simp only [e1]
    refine H _ hψS ?_
    -- one sum of waves
    have hw : ∀ (K' : ℤ) (J' : ℕ), (∀ᵐ θ ∂angM, S.indicator ψ θ ≠ 0 →
        ξ + K' - 1 < -(mrat r γ θ / 2) ∧ mrat r γ θ / 2 < ξ + K' + J') →
        NullSmall r α β γ (fun closed n θ => wsum (ξ + K') J' (phs r closed n θ)) (S.indicator ψ) :=
      fun K' J' h => by
        refine nullSmall_wsum hr hs hα hβ hγ (ξ + K') J' hψS ?_
        filter_upwards [h] with θ h1 h2
        by_contra h3
        exact h2 (h1 h3)
    have hcm : ∀ (K' : ℤ) (J' : ℕ) (closed : Bool) (n : ℕ),
        AEStronglyMeasurable (fun θ => wsum (ξ + K') J' (phs r closed n θ)) angM := fun K' J' closed n =>
      ((continuous_wsum _ _).comp (continuous_phs hr closed n)).aestronglyMeasurable
    by_cases hc1 : K ≤ 0 ∧ 0 < K + (J : ℤ)
    · have h1 := hw K J ?_
      · refine NullSmall.lin hα hβ hψS (1 / (J : ℂ)) 0 (C := J) (hcm K J) (hcm K J)
          (fun closed n θ => norm_wsum_le _ _ _) (fun closed n θ => norm_wsum_le _ _ _) h1 h1 ?_
        filter_upwards [hξ, hm1] with θ a1 a2 a3 closed n
        obtain ⟨b1, b2⟩ := hmem θ a3
        rw [zero_mul, add_zero, amul, ite_eq_left ((a1.abs_lt_iff a2).2 (by rw [b1, b2]; exact hc1)), b1, b2]
      · filter_upwards [hξ, hm1] with θ a1 a2 a3
        obtain ⟨b1, b2⟩ := hmem θ a3
        have h2 := a1.lo
        have h3 := a1.hi
        rw [← a1.labN_eq a2, b1, b2] at h3
        rw [b1] at h2
        push_cast at h3
        exact ⟨h2, by linarith⟩
    · have hfar : ∀ᵐ θ ∂angM, S.indicator ψ θ ≠ 0 → ∀ (closed : Bool) (n : ℕ),
          amul ξ (mrat r γ θ) (phs r closed n θ) = wave ξ (phs r closed n θ) := by
        filter_upwards [hξ, hm1] with θ a1 a2 a3 closed n
        obtain ⟨b1, b2⟩ := hmem θ a3
        rw [amul, ite_eq_right]
        rw [a1.abs_lt_iff a2, b1, b2]
        exact hc1
      by_cases hc2 : 0 < K
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, K + (J : ℤ) = (j : ℤ) + 1 := ⟨(K + J - 1).toNat, by lia⟩
        have h1 := hw 0 (j + 1) ?_
        · have h2 := hw 1 j ?_
          · refine NullSmall.lin hα hβ hψS 1 (-1) (C := j + 1) (hcm 0 (j + 1)) (hcm 1 j)
              (fun closed n θ => by exact_mod_cast norm_wsum_le _ _ _)
              (fun closed n θ => (norm_wsum_le _ _ _).trans (by linarith)) h1 h2 ?_
            filter_upwards [hfar] with θ a1 a2 closed n
            rw [a1 a2, wsum, wsum, Finset.sum_range_succ']
            have e3 : ∀ i : ℕ, wave (ξ + ((0 : ℤ) : ℝ) + ((i + 1 : ℕ) : ℝ)) (phs r closed n θ) =
                wave (ξ + ((1 : ℤ) : ℝ) + (i : ℝ)) (phs r closed n θ) := fun i => by
              congr 1
              push_cast
              ring
            simp only [e3]
            simp
          · filter_upwards [hξ, hm1] with θ a1 a2 a3
            obtain ⟨b1, b2⟩ := hmem θ a3
            have h2 := a1.lo
            have h3 := a1.hi
            rw [← a1.labN_eq a2, b1, b2, hj] at h3
            rw [b1] at h2
            have h4 : (1 : ℝ) ≤ K := by exact_mod_cast hc2
            push_cast at h3 ⊢
            exact ⟨by linarith, by linarith⟩
        · filter_upwards [hξ, hm1] with θ a1 a2 a3
          obtain ⟨b1, b2⟩ := hmem θ a3
          have h2 := a1.lo
          have h3 := a1.hi
          rw [← a1.labN_eq a2, b1, b2, hj] at h3
          rw [b1] at h2
          have h4 : (1 : ℝ) ≤ K := by exact_mod_cast hc2
          push_cast at h3 ⊢
          exact ⟨by linarith, by linarith⟩
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, K = -(j : ℤ) := ⟨(-K).toNat, by lia⟩
        have hKJ : K + (J : ℤ) ≤ 0 := by lia
        have hbd : ∀ j' : ℕ, j ≤ j' → ∀ᵐ θ ∂angM, S.indicator ψ θ ≠ 0 →
            ξ + K - 1 < -(mrat r γ θ / 2) ∧ mrat r γ θ / 2 < ξ + K + j' := fun j' hj' => by
          filter_upwards [hξ, hm1] with θ a1 a2 a3
          obtain ⟨b1, b2⟩ := hmem θ a3
          have h2 := a1.lo
          have h3 := a1.hi
          rw [← a1.labN_eq a2, b1, b2] at h3
          rw [b1] at h2
          have h4 : ((K + (J : ℤ) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hKJ
          have h5 : (K : ℝ) = -(j : ℝ) := by exact_mod_cast hj
          have h6 : (j : ℝ) ≤ j' := by exact_mod_cast hj'
          exact ⟨h2, by linarith⟩
        refine NullSmall.lin hα hβ hψS 1 (-1) (C := j + 1) (hcm K (j + 1)) (hcm K j)
          (fun closed n θ => by exact_mod_cast norm_wsum_le _ _ _)
          (fun closed n θ => (norm_wsum_le _ _ _).trans (by linarith)) (hw K (j + 1) (hbd _ (by lia)))
          (hw K j (hbd _ le_rfl)) ?_
        filter_upwards [hfar] with θ a1 a2 closed n
        rw [a1 a2, wsum, wsum, Finset.sum_range_succ, hj]
        push_cast
        rw [neg_add_cancel_right]
        ring
  rw [h0]
  exact hasSum_zero

end

end ExponentialWindow
