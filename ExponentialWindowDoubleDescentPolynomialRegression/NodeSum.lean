/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.NodeCells
public import ExponentialWindowDoubleDescentPolynomialRegression.CutPoly

/-!
# The error of the sum over the nodes

The three kinds of cells in the written proof's Lemma 13, with all errors multiplied by `N`: the cells that are not contained
in `[-1/2, 1/2]`, which contribute at most a constant times their lengths, the boundedly many cells near `x`, and the other
cells, whose error at the mass `k/N` from `x` is at most `C ω/k + C/k²`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

variable {r : ℝ → ℝ} (hr : IsDesign r)

/-- The constants of the density on `[-1/2, 1/2]` and of its oscillation `ω`. -/
structure CenterBounds (r : ℝ → ℝ) (m₀ M₀ ω δω : ℝ) : Prop where
  pos : 0 < m₀
  one_le : 1 ≤ M₀
  bounds : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), m₀ ≤ rho r t ∧ rho r t ≤ M₀
  omega_pos : 0 < ω
  delta_pos : 0 < δω
  osc : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), |s - t| ≤ δω → |rho r s - rho r t| ≤ ω / 2

include hr

theorem exists_centerBounds : ∃ m₀ M₀ : ℝ, ∀ ω : ℝ, 0 < ω → ∃ δω, CenterBounds r m₀ M₀ ω δω := by
  have hsub : Set.Icc (-1 / 2 : ℝ) (1 / 2) ⊆ Set.Ioo (-1 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcont : ContinuousOn (rho r) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    unfold rho arcsine
    refine (hr.continuousOn.mono (hsub.trans Set.Ioo_subset_Icc_self)).mul (ContinuousOn.div continuousOn_const (by fun_prop) fun t ht => ?_)
    have : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have := Real.pi_pos
    positivity
  have hne : (Set.Icc (-1 / 2 : ℝ) (1 / 2)).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨t₀, ht₀, h0⟩ := isCompact_Icc.exists_isMinOn hne hcont
  obtain ⟨t₁, ht₁, h1⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  refine ⟨rho r t₀, max 1 (rho r t₁), fun ω hω => ?_⟩
  obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hcont) (ω / 2) (by positivity)
  refine ⟨δ / 2, hr.rho_pos (hsub ht₀), le_max_left _ _, fun t ht => ⟨h0 ht, (h1 ht).trans (le_max_right _ _)⟩, hω, by positivity, fun s hs t ht hst => ?_⟩
  have := h2 s hs t ht (by rw [Real.dist_eq]; linarith)
  rw [Real.dist_eq] at this
  exact this.le

variable {m₀ M₀ ω δω : ℝ} (H : CenterBounds r m₀ M₀ ω δω)
include H

theorem CenterBounds.cdf_bounds {a b : ℝ} (ha : a ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) (hb : b ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) (hab : a ≤ b) :
    m₀ * (b - a) ≤ cdf r b - cdf r a ∧ cdf r b - cdf r a ≤ M₀ * (b - a) := by
  have ha' : a ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hb' : b ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  rw [hr.cdf_sub ha' hb']
  have hi := hr.intervalIntegrable ha' hb'
  have hin : ∀ t ∈ Set.Icc a b, t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
  constructor
  · have := intervalIntegral.integral_mono_on hab intervalIntegrable_const hi fun t ht => (H.bounds t (hin t ht)).1
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
  · have := intervalIntegral.integral_mono_on hab hi intervalIntegrable_const fun t ht => (H.bounds t (hin t ht)).2
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this

/-- The error of a cell in `[-1/2, 1/2]`. -/
theorem CenterBounds.cell_central {N x a b c : ℝ} (hN : 0 < N) (ha : a ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) (hb : b ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    (hac : a ≤ c) (hcb : c ≤ b) (h1 : cdf r c - cdf r a = 1 / (2 * N)) (h2 : cdf r b - cdf r c = 1 / (2 * N)) (hNω : 1 / (N * m₀) ≤ δω)
    (hx : |x| ≤ 1 / 4) :
    b - a ≤ 1 / (N * m₀) ∧ |∫ t in a..b, (flog (1 / (M₀ * N)) x c - flog (1 / (M₀ * N)) x t) * rho r t| ≤ M₀ / m₀ / N ∧
      ∀ k : ℝ, 2 * M₀ / m₀ + 2 ≤ k → k ≤ |N * cdf r c - N * cdf r x| →
        |∫ t in a..b, (flog (1 / (M₀ * N)) x c - flog (1 / (M₀ * N)) x t) * rho r t| ≤
          (3 * M₀ / (4 * (m₀ / 2) ^ 2) * ω / k + 4 * M₀ ^ 2 / m₀ ^ 2 / k ^ 2) / N := by
  have hm := H.pos
  have hM : 0 < M₀ := by linarith [H.one_le]
  have hab := hac.trans hcb
  have hI : ∀ t, t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) → t ∈ Set.Icc (-1 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hc : c ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨ha.1.trans hac, hcb.trans hb.2⟩
  have hin : ∀ t ∈ Set.Icc a b, t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
  have hmass : cdf r b - cdf r a = 1 / N := by
    have : 1 / N = 1 / (2 * N) + 1 / (2 * N) := by field_simp; norm_num
    linarith
  have hlen : b - a ≤ 1 / (N * m₀) := by
    have := (H.cdf_bounds hr ha hb hab).1
    rw [hmass] at this
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hN] at this
    linarith
  set δ := 1 / (M₀ * N) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨hlen, ?_, fun k hk hkx => ?_⟩
  · refine (cell_crude hr (hI a ha) (hI b hb) hab (B := M₀ / m₀) fun t ht => (flog_lipschitz hδ0 x c t).trans ?_).trans (by rw [hmass]; exact le_of_eq (by ring))
    have h3 : |c - t| ≤ 1 / (N * m₀) := (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩).trans hlen
    calc |c - t| / δ ≤ 1 / (N * m₀) / δ := by gcongr
      _ = M₀ / m₀ := by rw [hδ]; field_simp
  · -- a cell far from `x`
    have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
    have hxI : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      obtain ⟨h3, h4⟩ := abs_le.1 hx; exact ⟨by linarith, by linarith⟩
    have hdist : k ≤ N * M₀ * |c - x| := by
      refine hkx.trans ?_
      rw [← mul_sub, abs_mul, abs_of_pos hN, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hN.le
      rcases le_total x c with h | h
      · have h3 := H.cdf_bounds hr hxI hc h
        rw [abs_of_nonneg (by nlinarith [h3.1]), abs_of_nonneg (by linarith)]; exact h3.2
      · have h3 := H.cdf_bounds hr hc hxI h
        rw [abs_sub_comm, abs_sub_comm c x, abs_of_nonneg (by nlinarith [h3.1]), abs_of_nonneg (by linarith)]; exact h3.2
    set d := k / (2 * (N * M₀)) with hd
    have hd0 : 0 < d := by positivity
    have hd1 : 2 * d ≤ |c - x| := by
      rw [hd, ← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
    have hd2 : b - a ≤ d := by
      refine hlen.trans ?_
      rw [hd, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : 2 * M₀ ≤ k * m₀ := by
        rw [← div_le_iff₀ hm]; linarith
      nlinarith
    have hd3 : δ ≤ d := by
      rw [hδ, hd, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : 2 ≤ k := le_trans (by linarith [show 0 < 2 * M₀ / m₀ by positivity]) hk
      nlinarith [mul_pos hM hN]
    have hside : x + d ≤ a ∨ b + d ≤ x := by
      rcases le_total x c with h | h
      · left; rw [abs_of_nonneg (by linarith)] at hd1; linarith
      · right; rw [abs_of_nonpos (by linarith)] at hd1; linarith
    have hfar : ∀ t ∈ Set.Icc a b, δ ≤ |x - t| := fun t ht => by
      rcases hside with h | h
      · exact hd3.trans (le_trans (by linarith [ht.1]) (neg_le_abs _))
      · exact hd3.trans (le_trans (by linarith [ht.2]) (le_abs_self _))
    have e : ∫ t in a..b, (flog δ x c - flog δ x t) * rho r t = -∫ t in a..b, (Real.log |x - t| - Real.log |x - c|) * rho r t := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hab] at ht
      rw [flog_of_le (hfar c ⟨hac, hcb⟩), flog_of_le (hfar t ht)]
      ring
    have hω := H.omega_pos
    -- the local bounds of the density
    set m := max (m₀ / 2) (rho r c - ω / 2) with hmd
    have hm2 : 0 < m := lt_max_of_lt_left (by positivity)
    have hloc : ∀ t ∈ Set.Icc a b, m ≤ rho r t ∧ rho r t ≤ rho r c + ω / 2 := fun t ht => by
      have h3 := abs_le.1 (H.osc t (hin t ht) c hc ((abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩ : |t - c| ≤ b - a).trans (hlen.trans hNω)))
      exact ⟨max_le (by linarith [(H.bounds t (hin t ht)).1]) (by linarith), by linarith⟩
    have h4 := cell_error (μ := 1 / (2 * N)) hac hcb hm2 (hr.intervalIntegrable (hI a ha) (hI b hb)) hloc (by rw [← hr.cdf_sub (hI a ha) (hI c hc)]; exact h1)
      (by rw [← hr.cdf_sub (hI c hc) (hI b hb)]; exact h2) hd0 hside
    rw [e, abs_neg]
    refine h4.trans ?_
    have h5 : rho r c + ω / 2 - m ≤ ω := by linarith [le_max_right (m₀ / 2) (rho r c - ω / 2)]
    have h5' : 0 ≤ rho r c + ω / 2 - m := by
      have := hloc c ⟨hac, hcb⟩; linarith
    have h6 : m₀ / 2 ≤ m := le_max_left _ _
    have h7 : 3 * (rho r c + ω / 2 - m) * (1 / (2 * N)) ^ 2 / (2 * m ^ 2) / d ≤ 3 * ω * (1 / (2 * N)) ^ 2 / (2 * (m₀ / 2) ^ 2) / d := by gcongr
    have h8 : 2 * (1 / (2 * N)) * ((b - a) ^ 2 / d ^ 2) ≤ 2 * (1 / (2 * N)) * ((1 / (N * m₀)) ^ 2 / d ^ 2) := by
      have : 0 ≤ b - a := by linarith
      gcongr
    refine (add_le_add h7 h8).trans (le_of_eq ?_)
    rw [hd]
    field_simp
    ring

/-- The error of a cell that is not contained in `[-1/2, 1/2]`. -/
theorem CenterBounds.cell_outer {N x a b c : ℝ} (hN : 0 < N) (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1)
    (hac : a ≤ c) (hcb : c ≤ b) (hmass : cdf r b - cdf r a ≤ 1 / N) (hNm : 8 < N * m₀) (hNM : 1 / (M₀ * N) ≤ 1 / 8)
    (hx : |x| ≤ 1 / 4) (h : ¬(-1 / 2 ≤ a ∧ b ≤ 1 / 2)) :
    |∫ t in a..b, (flog (1 / (M₀ * N)) x c - flog (1 / (M₀ * N)) x t) * rho r t| ≤ 8 * (b - a) / N := by
  have hm := H.pos
  have hab := hac.trans hcb
  have hmono := hr.strictMonoOn_cdf.monotoneOn
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  -- the cell has no point in `(-3/8, 3/8)`
  have hside : b ≤ -3 / 8 ∨ 3 / 8 ≤ a := by
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    have h1 : 1 / N < m₀ / 8 := by rw [div_lt_div_iff₀ hN (by norm_num)]; linarith
    rw [not_and_or, not_le, not_le] at h
    rcases h with h | h
    · have h2 := (H.cdf_bounds hr (a := -1 / 2) (b := -3 / 8) (by norm_num) (by norm_num) (by norm_num)).1
      have h3 := hmono ha (by norm_num : (-1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) h.le
      have h4 := hmono (by norm_num : (-3 / 8 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) hb hcon.1.le
      linarith
    · have h2 := (H.cdf_bounds hr (a := 3 / 8) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)).1
      have h3 := hmono ha (by norm_num : (3 / 8 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) hcon.2.le
      have h4 := hmono (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) hb h.le
      linarith
  have hfar : ∀ t ∈ Set.Icc a b, 1 / 8 ≤ |x - t| := fun t ht => by
    rcases hside with h | h
    · exact le_trans (by linarith [ht.2]) (le_abs_self _)
    · exact le_trans (by linarith [ht.1]) (neg_le_abs _)
  have hfl : ∀ t ∈ Set.Icc a b, flog (1 / (M₀ * N)) x t = flog (1 / 8) x t := fun t ht => by
    rw [flog_of_le (hfar t ht), flog_of_le (hNM.trans (hfar t ht))]
  refine (cell_crude hr ha hb hab (B := 8 * (b - a)) fun t ht => ?_).trans ?_
  · rw [hfl c ⟨hac, hcb⟩, hfl t ht]
    refine (flog_lipschitz (by norm_num) x c t).trans ?_
    have h3 : |c - t| ≤ b - a := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
    linarith
  · calc _ ≤ 8 * (b - a) * (1 / N) := mul_le_mul_of_nonneg_left hmass (by linarith)
      _ = _ := by ring

end

end ExponentialWindow
