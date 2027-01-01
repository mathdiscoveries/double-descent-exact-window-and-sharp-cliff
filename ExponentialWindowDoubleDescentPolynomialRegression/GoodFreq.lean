/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.TraceIdentity

/-!
# A frequency near zero at which the trace is attained

The conclusion of Lemma 8 of the written proof, in the form that is needed for the lower bound of the
bias. Let `r` be locally Hölder continuous and `γ > 1`. For infinitely many of the given `n` the trace at a suitable admissible frequency `ξ` in `(-τ, τ)`
is at least its limit up to `ε`. The written proof has convergence in `L¹(-τ, τ)`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

variable {r : ℝ → ℝ} {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) (hr : IsDesign r) (hs : IsLocallyHolder r)
include hα hβ hr

omit hα hβ hr in
theorem tendsto_floor_ratio {γ : ℝ} (hγ : 0 ≤ γ) : Tendsto (fun n : ℕ => ((⌊γ * n⌋₊ : ℕ) : ℝ) / n) atTop (𝓝 γ) :=
  tendsto_nat_floor_mul_div_atTop hγ |>.comp tendsto_natCast_atTop_atTop

omit hα hβ hr in
theorem le_floor_ratio {γ : ℝ} (hγ : 1 ≤ γ) (n : ℕ) : n ≤ ⌊γ * n⌋₊ :=
  Nat.le_floor (le_mul_of_one_le_left (Nat.cast_nonneg _) hγ)

/-- The mass near `0` in the frequency cannot be smaller than its limit for all large `n`. -/
theorem no_deficit {γ : ℝ} (hγ : 1 ≤ γ) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 angM)
    (hA : ∀ᵐ θ ∂angM, ψ θ ^ 2 ≤ adens r θ) {l : Filter ℕ} [l.NeBot] [l.IsCountablyGenerated] {g : ℕ → ℝ → ℝ}
    (hgm : ∀ n, Measurable (g n)) (hg0 : ∀ n ξ, 0 ≤ g n ξ) (hg4 : ∀ n ξ, g n ξ ≤ 4 * ∫ θ, ψ θ ^ 2 ∂angM)
    (hup : ∀ᵐ ξ : ℝ, ∀ ε > 0, ∀ᶠ n in l, g n ξ ≤ phiLim r γ ψ ξ + ε) {τ ε C X L : ℝ} (hτ : 0 < τ) (hε : 0 < ε)
    (hC : 0 ≤ C) (hX : 0 < X) (hτX : τ ≤ X) (hbad : ∀ᵐ ξ : ℝ, |ξ| < τ → ∀ᶠ n in l, g n ξ ≤ phiLim r γ ψ ξ - ε)
    (htail : ∀ᶠ n in l, ∫⁻ ξ in {ξ : ℝ | X < |ξ|}, ENNReal.ofReal (g n ξ) ≤ ENNReal.ofReal (C / X ^ 2))
    (hmass : ∀ᶠ n in l, ENNReal.ofReal L ≤ ∫⁻ ξ, ENNReal.ofReal (g n ξ)) : L + 2 * τ * ε ≤ γ - 1 + C / X ^ 2 := by
  obtain ⟨hFm, hF⟩ := phiLim_facts hr hγ hψ
  set F := phiLim r γ ψ with hFdef
  set I : ℝ → ℝ := (Set.Ioo (-τ) τ).indicator fun _ => ε with hI
  have hI0 : ∀ ξ, 0 ≤ I ξ := fun ξ => Set.indicator_nonneg (fun _ _ => hε.le) ξ
  have hIe : ∀ ξ, I ξ ≤ ε := fun ξ => Set.indicator_le_self' (fun _ _ => hε.le) ξ
  have hIm : Measurable I := measurable_const.indicator measurableSet_Ioo
  set S := {ξ : ℝ | |ξ| ≤ X} with hS
  have hSm : MeasurableSet S := (isClosed_le continuous_abs continuous_const).measurableSet
  have hSI : S = Set.Icc (-X) X := by ext; simp [hS, abs_le]
  have hSc : Sᶜ = {ξ : ℝ | X < |ξ|} := by ext; simp [hS]
  set h : ℕ → ℝ → ℝ := fun n ξ => max (g n ξ - F ξ + I ξ) 0 with hh
  have hhm : ∀ n, AEMeasurable (h n) volume := fun n =>
    ((((hgm n).aemeasurable.sub hFm).add hIm.aemeasurable).max aemeasurable_const)
  set N := ∫ θ, ψ θ ^ 2 ∂angM with hN
  have hN0 : 0 ≤ N := integral_nonneg fun θ => sq_nonneg _
  -- the positive part tends to zero
  have hlim : Tendsto (fun n => ∫⁻ ξ in S, ENNReal.ofReal (h n ξ)) l (𝓝 0) := by
    have h1 : Tendsto (fun n => ∫⁻ ξ in S, ENNReal.ofReal (h n ξ)) l (𝓝 (∫⁻ _ in S, 0)) := by
      refine tendsto_of_seq_tendsto fun q hq => ?_
      refine tendsto_lintegral_of_dominated_convergence' (fun _ => ENNReal.ofReal (4 * N + ε))
        (fun n => (hhm (q n)).ennreal_ofReal.restrict) (fun n =>
          Eventually.of_forall fun ξ => ENNReal.ofReal_le_ofReal ?_) ?_ ?_
      · exact max_le (by linarith [hg4 (q n) ξ, (hF ξ).1, hIe ξ]) (by positivity)
      · rw [setLIntegral_const, hSI, Real.volume_Icc]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      · refine ae_restrict_of_ae ?_
        filter_upwards [hup, hbad] with ξ a1 a2
        have h2 : Tendsto (fun n => h n ξ) l (𝓝 0) := by
          refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (le_max_right _ _),
            fun a ha => ?_⟩
          by_cases hξ : ξ ∈ Set.Ioo (-τ) τ
          · filter_upwards [a2 (abs_lt.2 hξ)] with n hn
            refine max_lt ?_ ha
            rw [hI, Set.indicator_of_mem hξ]
            linarith
          · filter_upwards [a1 (a / 2) (by positivity)] with n hn
            refine max_lt ?_ ha
            rw [hI, Set.indicator_of_notMem hξ]
            linarith
        have h3 := (ENNReal.continuous_ofReal.tendsto 0).comp (h2.comp hq)
        rwa [ENNReal.ofReal_zero] at h3
    rwa [lintegral_zero] at h1
  have hIint : ∫⁻ ξ in S, ENNReal.ofReal (I ξ) = ENNReal.ofReal (2 * τ * ε) := by
    have h1 : ∀ ξ, ENNReal.ofReal (I ξ) = (Set.Ioo (-τ) τ).indicator (fun _ => ENNReal.ofReal ε) ξ := fun ξ => by
      by_cases hξ : ξ ∈ Set.Ioo (-τ) τ
      · rw [hI, Set.indicator_of_mem hξ, Set.indicator_of_mem hξ]
      · rw [hI, Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, ENNReal.ofReal_zero]
    simp only [h1]
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo, setLIntegral_const,
      Set.inter_eq_left.2 (by rw [hSI]; exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩),
      Real.volume_Ioo, ← ENNReal.ofReal_mul hε.le]
    congr 1
    ring
  -- the inequality for each `n`
  have key : ∀ᶠ n in l, ENNReal.ofReal L + ENNReal.ofReal (2 * τ * ε) ≤
      (ENNReal.ofReal (γ - 1) + ∫⁻ ξ in S, ENNReal.ofReal (h n ξ)) + ENNReal.ofReal (C / X ^ 2) := by
    filter_upwards [htail, hmass] with n h1 h2
    have h3 : ∫⁻ ξ in S, ENNReal.ofReal (g n ξ) + ENNReal.ofReal (I ξ) ≤
        ∫⁻ ξ in S, ENNReal.ofReal (F ξ) + ENNReal.ofReal (h n ξ) := by
      refine lintegral_mono fun ξ => ?_
      rw [← ENNReal.ofReal_add (hg0 n ξ) (hI0 ξ), ← ENNReal.ofReal_add (hF ξ).1 (le_max_right _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      linarith [le_max_left (g n ξ - F ξ + I ξ) 0]
    rw [lintegral_add_left (hgm n).ennreal_ofReal, hIint, lintegral_add_left' hFm.ennreal_ofReal.restrict] at h3
    have h4 : ∫⁻ ξ in S, ENNReal.ofReal (F ξ) ≤ ENNReal.ofReal (γ - 1) :=
      (setLIntegral_le_lintegral _ _).trans (lintegral_phiLim hr hγ hψ hA)
    rw [← lintegral_add_compl _ hSm, hSc] at h2
    calc _ ≤ ((∫⁻ ξ in S, ENNReal.ofReal (g n ξ)) + ∫⁻ ξ in {ξ : ℝ | X < |ξ|}, ENNReal.ofReal (g n ξ)) +
          ENNReal.ofReal (2 * τ * ε) := by gcongr
      _ = ((∫⁻ ξ in S, ENNReal.ofReal (g n ξ)) + ENNReal.ofReal (2 * τ * ε)) +
          ∫⁻ ξ in {ξ : ℝ | X < |ξ|}, ENNReal.ofReal (g n ξ) := by ring
      _ ≤ ((∫⁻ ξ in S, ENNReal.ofReal (F ξ)) + ∫⁻ ξ in S, ENNReal.ofReal (h n ξ)) + ENNReal.ofReal (C / X ^ 2) := by
          gcongr
      _ ≤ _ := by gcongr
  have hfin : ENNReal.ofReal L + ENNReal.ofReal (2 * τ * ε) ≤
      ENNReal.ofReal (γ - 1) + 0 + ENNReal.ofReal (C / X ^ 2) :=
    ge_of_tendsto ((hlim.const_add _).add_const _) key
  rw [add_zero, ← ENNReal.ofReal_add (p := γ - 1) (q := C / X ^ 2) (by linarith) (by positivity)] at hfin
  have h5 : ENNReal.ofReal (L + 2 * τ * ε) ≤ ENNReal.ofReal L + ENNReal.ofReal (2 * τ * ε) := ENNReal.ofReal_add_le
  exact (ENNReal.ofReal_le_ofReal_iff (by have : 0 ≤ C / X ^ 2 := by positivity
                                          linarith)).1 (h5.trans hfin)

include hs

/-- Lemma 8 of the written proof in the form that is used: at one admissible frequency near `0`, and
for infinitely many `n`, the null polynomials capture almost the mass that the limit gives. The
function `ψ` is a cut-off of the square root of the density. -/
theorem exists_frequency {γ : ℝ} (hγ : 1 < γ) {φ : ℕ → ℝ[X]} (hφ : IsOrthonormal (jacobi α β) φ) {closed : Bool}
    {x : ∀ n : ℕ, Fin n → ℝ} (hx : ∀ n, 2 ≤ n → IsNodes r closed n (x n)) {P : ℕ → Prop} (hP : ∃ᶠ n in atTop, P n)
    {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) : ∃ ψ : ℝ → ℝ, MemLp ψ 2 angM ∧
      (∀ᵐ θ ∂angM, 0 ≤ ψ θ ∧ ψ θ ^ 2 ≤ adens r θ) ∧ ∫ θ, (√(adens r θ) - ψ θ) ^ 2 ∂angM ≤ ε ∧
      ∃ ξ : ℝ, |ξ| < τ ∧ (∀ᵐ θ ∂angM, AdmF ξ (mrat r γ θ)) ∧ ∃ᶠ n : ℕ in atTop, P n ∧
        ∃ (j : ℕ) (u : Fin j → ℝ[X]), IsNullSys α β (x n) ⌊γ * n⌋₊ u ∧
          phiLim r γ ψ ξ - ε ≤ phiN r α β closed n ψ u ξ := by
  obtain ⟨k, c, hc, hk⟩ := exists_reg hα hβ
  set η := min ε (τ * ε / (2 * γ)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨ψ, χ, χ', a, b, hcut, h1, h2⟩ := exists_cut hα hβ hr k hη0
  have hψ := hcut.memLp hα hβ hr
  have hψA : ∀ᵐ θ ∂angM, 0 ≤ ψ θ ∧ ψ θ ^ 2 ≤ adens r θ :=
    ae_angM.2 (Eventually.of_forall fun θ hθ => ⟨hcut.nonneg θ hθ, hcut.sq_le θ hθ⟩)
  refine ⟨ψ, hψ, hψA, h2.trans (min_le_left _ _), ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨C, hC0, hC⟩ := hcut.tail hα hβ hr hc hk hγ.le
  have hnp := le_floor_ratio hγ.le
  choose u hu hku using fun n => exists_nullSys hα hβ hφ (hnp n) (x n)
  set l : Filter ℕ := atTop ⊓ 𝓟 {n | P n} with hl
  have hlN : l.NeBot := frequently_mem_iff_neBot.1 hP
  have hle : l ≤ atTop := inf_le_left
  have hlP : ∀ᶠ n in l, P n := mem_inf_of_right (mem_principal_self _)
  have hple : ∀ n : ℕ, ((⌊γ * n⌋₊ : ℕ) : ℝ) ≤ γ * n := fun n => Nat.floor_le (by positivity)
  have hadm := ae_ae_adm hr hγ.le
  set X := max τ (√(4 * C / (τ * ε)) + 1) with hX
  have hX0 : 0 < X := hτ.trans_le (le_max_left _ _)
  have hXC : C / X ^ 2 ≤ τ * ε / 4 := by
    have h3 : √(4 * C / (τ * ε)) ≤ X := by linarith [le_max_right τ (√(4 * C / (τ * ε)) + 1)]
    have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
    rw [Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)] at h4
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hγη : γ * η ≤ τ * ε / 2 := by
    calc γ * η ≤ γ * (τ * ε / (2 * γ)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      _ = τ * ε / 2 := by field_simp
  have key := no_deficit hα hβ hr hγ.le hψ (hψA.mono fun θ h => h.2) (l := l)
    (g := fun n => phiN r α β closed n ψ (u n)) (fun n => measurable_phiN hα hβ hr closed n hψ (u n))
    (fun n ξ => phiN_nonneg _ _ _ _ _) (fun n ξ => phiN_le hα hβ hr closed hψ (hu n) ξ) ?_ hτ hε hC0 hX0
    (le_max_left _ _) ?_ ?_ (hle (total_mass hα hβ hr hφ hγ.le (tendsto_floor_ratio (by linarith)) hnp hcut h1
      (e := τ * ε / 4) (by positivity) |>.mono fun n h => h closed (x n) (u n) (hu n) (hku n)))
  · nlinarith [mul_pos hτ hε]
  · filter_upwards [hadm] with ξ hξ ε' hε'
    refine hle ?_
    filter_upwards [projection_bound hα hβ hr hs hγ.le hξ hψ hε', eventually_ge_atTop 2] with n h3 h4
    obtain ⟨a', b', -, -, -, h5⟩ := h3 closed (x n) _ _ (u n) (hx n h4) (hnp n) (hple n) (hu n)
    have h6 := (integral_nonneg fun θ => add_nonneg (sq_nonneg _) (sq_nonneg _)).trans h5
    rw [phiLim, phiN]
    linarith
  · filter_upwards [hadm] with ξ hξ hξτ
    have h3 := hle (hno ξ hξτ hξ)
    filter_upwards [h3, hlP] with n h4 h5
    exact (h4 h5 _ (u n) (hu n)).le
  · refine hle ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact hC closed n hn (x n) _ _ (u n) (hple n) (Nat.sub_le _ _) (hu n) X hX0

end

end ExponentialWindow
