/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.ArcsinePotential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The design density, its distribution function and its quantile nodes

The bounds of the ratio `r`, the distribution function `∫_{-1}^{x} ρ`, and the existence, uniqueness
and order of the quantile nodes.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

theorem IsDesign.nonneg {r : ℝ → ℝ} (hr : IsDesign r) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ r x := by
  have hc : Set.Icc (-1 : ℝ) 1 ⊆ closure (Set.Ioo (-1) 1) := by
    rw [closure_Ioo (by norm_num)]
  have h := (hr.continuousOn x hx).mono Set.Ioo_subset_Icc_self
  have : (𝓝[Set.Ioo (-1 : ℝ) 1] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hc hx)
  exact ge_of_tendsto h (eventually_mem_nhdsWithin.mono fun y hy => (hr.pos y hy).le)

theorem IsDesign.isLeast {r : ℝ → ℝ} (hr : IsDesign r) :
    IsLeast (r '' Set.Icc (-1) 1) (ratioMin r) :=
  (isCompact_Icc.image_of_continuousOn hr.continuousOn).isLeast_sInf
    ((Set.nonempty_Icc.2 (by norm_num)).image r)

theorem IsDesign.isGreatest {r : ℝ → ℝ} (hr : IsDesign r) :
    IsGreatest (r '' Set.Icc (-1) 1) (ratioMax r) :=
  (isCompact_Icc.image_of_continuousOn hr.continuousOn).isGreatest_sSup
    ((Set.nonempty_Icc.2 (by norm_num)).image r)

theorem IsDesign.ratioMin_le {r : ℝ → ℝ} (hr : IsDesign r) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) : ratioMin r ≤ r x := hr.isLeast.2 ⟨x, hx, rfl⟩

theorem IsDesign.le_ratioMax {r : ℝ → ℝ} (hr : IsDesign r) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) : r x ≤ ratioMax r := hr.isGreatest.2 ⟨x, hx, rfl⟩

theorem intervalIntegrable_mul_arcsine {r : ℝ → ℝ} (hr : ContinuousOn r (Set.Icc (-1) 1)) :
    IntervalIntegrable (fun x => r x * arcsine x) volume (-1) 1 :=
  intervalIntegrable_arcsine.continuousOn_mul (by rwa [Set.uIcc_of_le (by norm_num)])

theorem IsDesign.intervalIntegrable_rho {r : ℝ → ℝ} (hr : IsDesign r) :
    IntervalIntegrable (rho r) volume (-1) 1 := intervalIntegrable_mul_arcsine hr.continuousOn

/-- A continuous function that is nonnegative and positive somewhere has a positive integral
against `η`. -/
theorem integral_mul_arcsine_pos {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-1) 1))
    (h0 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ g x) (h1 : ∃ x ∈ Set.Icc (-1 : ℝ) 1, 0 < g x) :
    0 < ∫ x in (-1 : ℝ)..1, g x * arcsine x := by
  rw [integral_mul_arcsine]
  have hc : ContinuousOn (fun θ => g (Real.cos θ)) (Set.Icc 0 Real.pi) :=
    hg.comp Real.continuous_cos.continuousOn fun θ _ => Real.cos_mem_Icc θ
  obtain ⟨x, hx, hpos⟩ := h1
  refine mul_pos (by positivity) ?_
  refine intervalIntegral.integral_pos Real.pi_pos hc (fun θ _ => h0 _ (Real.cos_mem_Icc θ))
    ⟨Real.arccos x, ⟨Real.arccos_nonneg x, Real.arccos_le_pi x⟩, ?_⟩
  rwa [Real.cos_arccos hx.1 hx.2]

/-- **The ends of the window.** For a design density `ρ = r η` the numbers `γ₋` and `γ₊` are the
least and the greatest value of `r` on `[-1, 1]`, and `0 ≤ γ₋ ≤ 1 ≤ γ₊`. If `r` is not `1`
everywhere on `[-1, 1]`, that is `ρ ≠ η`, then `γ₋ < 1 < γ₊`. -/
theorem ratio_bounds (r : ℝ → ℝ) (hr : IsDesign r) :
    IsLeast (r '' Set.Icc (-1) 1) (ratioMin r) ∧ IsGreatest (r '' Set.Icc (-1) 1) (ratioMax r) ∧
      0 ≤ ratioMin r ∧ ratioMin r ≤ 1 ∧ 1 ≤ ratioMax r ∧
      ((∃ x ∈ Set.Icc (-1 : ℝ) 1, r x ≠ 1) → ratioMin r < 1 ∧ 1 < ratioMax r) := by
  have hi1 := hr.intervalIntegrable_rho
  have key : ∀ c : ℝ, ∫ x in (-1 : ℝ)..1, (r x - c) * arcsine x = 1 - c := fun c => by
    have : ∀ x, (r x - c) * arcsine x = rho r x - c * arcsine x := fun x => by rw [rho]; ring
    simp only [this]
    rw [intervalIntegral.integral_sub hi1 (intervalIntegrable_arcsine.const_mul c), hr.mass,
      intervalIntegral.integral_const_mul, integral_arcsine, mul_one]
  have key' : ∀ c : ℝ, ∫ x in (-1 : ℝ)..1, (c - r x) * arcsine x = c - 1 := fun c => by
    rw [show (fun x => (c - r x) * arcsine x) = fun x => -((r x - c) * arcsine x) by
      ext x; ring, intervalIntegral.integral_neg, key]
    ring
  have hc := hr.continuousOn
  have strict1 : (∃ x ∈ Set.Icc (-1 : ℝ) 1, r x ≠ ratioMin r) → ratioMin r < 1 := by
    rintro ⟨x, hx, hne⟩
    have := integral_mul_arcsine_pos (g := fun x => r x - ratioMin r)
      (hc.sub continuousOn_const) (fun x hx => sub_nonneg.2 (hr.ratioMin_le hx))
      ⟨x, hx, sub_pos.2 (lt_of_le_of_ne (hr.ratioMin_le hx) hne.symm)⟩
    rw [key] at this
    linarith
  have strict2 : (∃ x ∈ Set.Icc (-1 : ℝ) 1, r x ≠ ratioMax r) → 1 < ratioMax r := by
    rintro ⟨x, hx, hne⟩
    have := integral_mul_arcsine_pos (g := fun x => ratioMax r - r x)
      (continuousOn_const.sub hc) (fun x hx => sub_nonneg.2 (hr.le_ratioMax hx))
      ⟨x, hx, sub_pos.2 (lt_of_le_of_ne (hr.le_ratioMax hx) hne)⟩
    rw [key'] at this
    linarith
  have const : ∀ c : ℝ, (∀ x ∈ Set.Icc (-1 : ℝ) 1, r x = c) → c = 1 := fun c h => by
    have h2 := key c
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun x hx => by
      rw [Set.uIcc_of_le (by norm_num)] at hx
      simp only [h x hx, sub_self, zero_mul]] at h2
    simp only [intervalIntegral.integral_zero] at h2
    linarith
  obtain ⟨u, hu, hu'⟩ := hr.isLeast.1
  refine ⟨hr.isLeast, hr.isGreatest, hu' ▸ hr.nonneg hu, ?_, ?_, ?_⟩
  · by_cases h : ∃ x ∈ Set.Icc (-1 : ℝ) 1, r x ≠ ratioMin r
    · exact (strict1 h).le
    · push Not at h
      exact (const _ h).le
  · by_cases h : ∃ x ∈ Set.Icc (-1 : ℝ) 1, r x ≠ ratioMax r
    · exact (strict2 h).le
    · push Not at h
      exact (const _ h).ge
  · rintro ⟨x, hx, hne⟩
    constructor
    · refine strict1 ?_
      by_contra h
      push Not at h
      exact hne ((h x hx).trans (const _ h))
    · refine strict2 ?_
      by_contra h
      push Not at h
      exact hne ((h x hx).trans (const _ h))

/-! ## The distribution function -/

/-- The distribution function `∫_{-1}^{x} ρ`. -/
def cdf (r : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (-1 : ℝ)..x, rho r t

theorem cdf_neg_one (r : ℝ → ℝ) : cdf r (-1) = 0 := intervalIntegral.integral_same

theorem IsDesign.cdf_one {r : ℝ → ℝ} (hr : IsDesign r) : cdf r 1 = 1 := hr.mass

theorem IsDesign.rho_pos {r : ℝ → ℝ} (hr : IsDesign r) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < rho r x := mul_pos (hr.pos x hx) (arcsine_pos hx)

theorem IsDesign.intervalIntegrable {r : ℝ → ℝ} (hr : IsDesign r) {a b : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    IntervalIntegrable (rho r) volume a b :=
  hr.intervalIntegrable_rho.mono_set (by
    rw [Set.uIcc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]
    exact Set.uIcc_subset_Icc ha hb)

theorem IsDesign.cdf_sub {r : ℝ → ℝ} (hr : IsDesign r) {a b : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    cdf r b - cdf r a = ∫ t in a..b, rho r t :=
  intervalIntegral.integral_interval_sub_left
    (hr.intervalIntegrable (by norm_num) hb) (hr.intervalIntegrable (by norm_num) ha)

theorem IsDesign.strictMonoOn_cdf {r : ℝ → ℝ} (hr : IsDesign r) :
    StrictMonoOn (cdf r) (Set.Icc (-1) 1) := by
  intro a ha b hb hab
  rw [← sub_pos, hr.cdf_sub ha hb]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (hr.intervalIntegrable ha hb)
    (fun x hx => hr.rho_pos ⟨ha.1.trans_lt hx.1, hx.2.trans_le hb.2⟩) hab

theorem IsDesign.continuousOn_cdf {r : ℝ → ℝ} (hr : IsDesign r) :
    ContinuousOn (cdf r) (Set.Icc (-1) 1) := by
  have h := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
    hr.intervalIntegrable_rho (a := -1) (by simp)
  rwa [Set.uIcc_of_le (by norm_num)] at h

theorem IsDesign.surjOn_cdf {r : ℝ → ℝ} (hr : IsDesign r) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1, cdf r x = t := by
  have h := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hr.continuousOn_cdf
  rw [cdf_neg_one, hr.cdf_one] at h
  exact h ht

theorem level_mem_Icc (closed : Bool) {n i : ℕ} (hn : 2 ≤ n) (hi : i < n) :
    level closed n i ∈ Set.Icc (0 : ℝ) 1 := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  unfold level
  split_ifs
  · exact ⟨div_nonneg h0 (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  · exact ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩

theorem level_strictMono (closed : Bool) {n i j : ℕ} (hn : 2 ≤ n) (hij : i < j) :
    level closed n i < level closed n j := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (i : ℝ) < j := by exact_mod_cast hij
  unfold level
  split_ifs
  · exact div_lt_div_of_pos_right h3 (by linarith)
  · exact div_lt_div_of_pos_right (by linarith) (by linarith)

theorem isNodes_iff {r : ℝ → ℝ} {closed : Bool} {n : ℕ} {x : Fin n → ℝ} :
    IsNodes r closed n x ↔
      ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1 ∧ cdf r (x i) = level closed n i := Iff.rfl

theorem IsNodes.strictMono {r : ℝ → ℝ} (hr : IsDesign r) {closed : Bool} {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : IsNodes r closed n x) : StrictMono x := by
  intro i j hij
  refine (hr.strictMonoOn_cdf.lt_iff_lt (hx i).1 (hx j).1).1 ?_
  rw [(isNodes_iff.1 hx i).2, (isNodes_iff.1 hx j).2]
  exact level_strictMono closed hn hij

/-- **The nodes.** For a design density, either rule and `n ≥ 2` there is exactly one family of
nodes, and `x_0 < x_1 < ... < x_{n-1}`. -/
theorem nodes_spec (r : ℝ → ℝ) (hr : IsDesign r) (closed : Bool) (n : ℕ) (hn : 2 ≤ n) :
    (∃! x : Fin n → ℝ, IsNodes r closed n x) ∧
      ∀ x : Fin n → ℝ, IsNodes r closed n x → StrictMono x := by
  refine ⟨?_, fun x hx => hx.strictMono hr hn⟩
  choose x hx1 hx2 using fun i : Fin n => hr.surjOn_cdf (level_mem_Icc closed hn i.2)
  refine ⟨x, fun i => ⟨hx1 i, hx2 i⟩, fun y hy => ?_⟩
  ext i
  refine hr.strictMonoOn_cdf.injOn (hy i).1 (hx1 i) ?_
  rw [hx2 i]
  exact (hy i).2

end ExponentialWindow
