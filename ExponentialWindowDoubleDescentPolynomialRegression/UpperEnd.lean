/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.OuterRate
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The rate near the upper end of the window

Let `ρ = r η` be a design density with `r` even, nonincreasing on `[0, 1]` and not constant, so `γ₊ = r(0)`. If
`(r(0) - r(x))/x^q → κ` as `x` decreases to `0`, with `q, κ > 0`, then `r(0) - G(a) = κ m_q a^q (1 + o(1))` as `a` decreases
to `0`, so `a(s)` is close to `((γ₊ - s)/(κ m_q))^{1/q}` for `s` near `γ₊`, and the explicit rate gives its asymptotics at `γ₊`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

variable {r : ℝ → ℝ} {q κ : ℝ}

theorem sinMoment_pos (hq : 0 < q) : 0 < sinMoment q := by
  have hpi := Real.pi_pos
  rw [sinMoment]
  refine mul_pos (by positivity) (intervalIntegral.integral_pos (by positivity) ?_ ?_ ?_)
  · exact (Real.continuous_sin.rpow_const fun _ => Or.inr hq.le).continuousOn
  · intro s hs
    exact Real.rpow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le (by linarith [hs.2])) _
  · exact ⟨Real.pi / 2, ⟨by positivity, le_rfl⟩, by rw [Real.sin_pi_div_two, Real.one_rpow]; exact one_pos⟩

/-- The peak condition, as two inequalities near `0`. -/
theorem HasPowerPeak.bounds (hk : HasPowerPeak r q κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x, 0 < x → x < δ →
      (κ - ε) * x ^ q ≤ r 0 - r x ∧ r 0 - r x ≤ (κ + ε) * x ^ q := by
  have h1 := Metric.tendsto_nhdsWithin_nhds.1 hk ε hε
  obtain ⟨δ, hδ, h⟩ := h1
  refine ⟨δ, hδ, fun x hx hxδ => ?_⟩
  have h2 := h (Set.mem_Ioi.2 hx) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hx])
  rw [Real.dist_eq, abs_lt] at h2
  have h3 : 0 < x ^ q := Real.rpow_pos_of_pos hx q
  have h4 : (r 0 - r x) / x ^ q * x ^ q = r 0 - r x := div_mul_cancel₀ _ h3.ne'
  constructor <;> nlinarith [h2.1, h2.2]

theorem intervalIntegrable_sin_rpow (hq : 0 < q) (c d : ℝ) :
    IntervalIntegrable (fun s => Real.sin s ^ q) volume c d :=
  (Real.continuous_sin.rpow_const fun _ => Or.inr hq.le).intervalIntegrable _ _

/-- `r(0) - G(a)` lies between `(κ ± ε) m_q a^q` for small `a`. -/
theorem innerMean_bounds (hr : IsDesign r) (hq : 0 < q) (hk : HasPowerPeak r q κ) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, δ ≤ 1 ∧ ∀ a, 0 < a → a < δ →
      (κ - ε) * sinMoment q * a ^ q ≤ r 0 - innerMean r a ∧
        r 0 - innerMean r a ≤ (κ + ε) * sinMoment q * a ^ q := by
  have hpi := Real.pi_pos
  obtain ⟨δ, hδ, h⟩ := hk.bounds hε
  refine ⟨min δ 1, by positivity, min_le_right _ _, fun a ha haδ => ?_⟩
  have ha1 : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.le, (haδ.trans_le (min_le_right _ _)).le⟩
  have hi := intervalIntegrable_clamp_sin hr.continuousOn a 0 (Real.pi / 2)
  have h1 : r 0 - innerMean r a = 2 / Real.pi * ∫ s in (0 : ℝ)..(Real.pi / 2),
      (r 0 - clampRatio r (a * Real.sin s)) := by
    rw [innerMean_eq_clamp ha1, intervalIntegral.integral_sub intervalIntegrable_const hi,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp
  have h2 : ∀ c : ℝ, c * sinMoment q * a ^ q =
      2 / Real.pi * ∫ s in (0 : ℝ)..(Real.pi / 2), c * a ^ q * Real.sin s ^ q := fun c => by
    rw [intervalIntegral.integral_const_mul, sinMoment]
    ring
  have h3 : ∀ s ∈ Set.Ioo 0 (Real.pi / 2),
      (κ - ε) * a ^ q * Real.sin s ^ q ≤ r 0 - clampRatio r (a * Real.sin s) ∧
        r 0 - clampRatio r (a * Real.sin s) ≤ (κ + ε) * a ^ q * Real.sin s ^ q := fun s hs => by
    have h4 : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2])
    rw [clampRatio_eq (Icc_zero_one_sub (mul_sin_mem ha1 (Set.Ioo_subset_Icc_self hs)))]
    have h5 := h (a * Real.sin s) (mul_pos ha h4)
      ((mul_le_of_le_one_right ha.le (Real.sin_le_one s)).trans_lt (haδ.trans_le (min_le_left _ _)))
    rw [Real.mul_rpow ha.le h4.le] at h5
    constructor <;> linarith [h5.1, h5.2]
  have hj := fun c : ℝ => (intervalIntegrable_sin_rpow hq 0 (Real.pi / 2)).const_mul (c * a ^ q)
  rw [h1, h2, h2]
  constructor
  · refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on_of_le_Ioo (by positivity)
      (hj _) (intervalIntegrable_const.sub hi) fun s hs => (h3 s hs).1) (by positivity)
  · refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on_of_le_Ioo (by positivity)
      (intervalIntegrable_const.sub hi) (hj _) fun s hs => (h3 s hs).2) (by positivity)

/-- `a(s) → 0` as `s` increases to `γ₊`. -/
theorem IsInnerInv.small (hr : IsDesign r) (hp : IsPeaked r) (hq : 0 < q) (hκ : 0 < κ)
    (hk : HasPowerPeak r q κ) {a : ℝ → ℝ} (ha : IsInnerInv r a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s₀ ∈ Set.Ioo 1 (r 0), ∀ s ∈ Set.Ioo s₀ (r 0), a s < δ := by
  obtain ⟨δ', hδ', h1, h⟩ := innerMean_bounds hr hq hk (half_pos hκ)
  set b := min δ δ' / 2 with hb
  have hb0 : 0 < b := by positivity
  have hbδ : b < δ := by
    have := min_le_left δ δ'
    have : 0 < min δ δ' := by positivity
    linarith
  have hbδ' : b < δ' := by
    have := min_le_right δ δ'
    have : 0 < min δ δ' := by positivity
    linarith
  have hb1 : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb0.le, (hbδ'.trans_le h1).le⟩
  have h2 : innerMean r b < r 0 := by
    have h3 := (h b hb0 hbδ').1
    have h4 : 0 < (κ - κ / 2) * sinMoment q * b ^ q := by
      have := sinMoment_pos hq
      have := Real.rpow_pos_of_pos hb0 q
      have : 0 < κ - κ / 2 := by linarith
      positivity
    linarith
  have h3 := (hp.lt_one_lt hr).2
  refine ⟨(max 1 (innerMean r b) + r 0) / 2, ⟨?_, ?_⟩, fun s hs => ?_⟩
  · linarith [le_max_left 1 (innerMean r b)]
  · linarith [max_lt h3 h2]
  · have h4 := max_lt h3 h2
    have h5 : max 1 (innerMean r b) < s := by linarith [hs.1]
    have h6 : innerMean r b < s := (le_max_right _ _).trans_lt h5
    exact ((ha.lt_iff hr hp ⟨(le_max_left _ _).trans_lt h5, hs.2⟩ hb1 h6.ne').2 h6).trans hbδ

theorem artanh_ge {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) : x ≤ Real.artanh x := by
  have h1 : Real.tanh (Real.artanh x) = x := Real.tanh_artanh ⟨by linarith [hx.1], hx.2⟩
  have h2 := Real.artanh_nonneg hx.1
  have h3 := Real.cosh_pos (Real.artanh x)
  rw [Real.tanh_eq_sinh_div_cosh, div_eq_iff h3.ne'] at h1
  by_contra h4
  -- `sinh y ≤ y cosh y` for `y ≥ 0`
  have h5 : Real.sinh (Real.artanh x) ≤ Real.artanh x * Real.cosh (Real.artanh x) := by
    have h6 : MonotoneOn (fun y => y * Real.cosh y - Real.sinh y) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun y hy => ?_
      rw [interior_Ici] at hy
      have h7 : HasDerivAt (fun y => y * Real.cosh y - Real.sinh y)
          (1 * Real.cosh y + y * Real.sinh y - Real.cosh y) y :=
        ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
      rw [h7.deriv]
      have := mul_nonneg (le_of_lt hy) (Real.sinh_nonneg_iff.2 (le_of_lt hy))
      linarith
    have h7 := h6 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h2) h2
    simp only [zero_mul, Real.sinh_zero, sub_zero] at h7
    linarith
  rw [h1] at h5
  exact h4 (le_of_mul_le_mul_right h5 h3)

/-- `artanh x ≤ x/(1-x)` for `0 ≤ x < 1`. -/
theorem artanh_le {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) : Real.artanh x ≤ x / (1 - x) := by
  have h1 : 0 < 1 - x := by linarith [hx.2]
  rw [Real.artanh_eq_half_log ⟨by linarith [hx.1], hx.2.le⟩]
  have h2 : (1 + x) / (1 - x) = 1 + 2 * x / (1 - x) := by
    field_simp
    ring
  have h3 := Real.log_le_sub_one_of_pos (show 0 < (1 + x) / (1 - x) by
    have := hx.1
    positivity)
  rw [h2] at h3 ⊢
  have h4 : 2 * x / (1 - x) = 2 * (x / (1 - x)) := by ring
  linarith

/-- `artanh a(s)` lies between `(1 ± ε)` times `((γ₊ - s)/(κ m_q))^{1/q}` near `γ₊`. -/
theorem artanh_bounds (hr : IsDesign r) (hp : IsPeaked r) (hq : 0 < q) (hκ : 0 < κ)
    (hk : HasPowerPeak r q κ) {a : ℝ → ℝ} (ha : IsInnerInv r a) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ ∈ Set.Ioo 1 (r 0), ∀ s ∈ Set.Ioo s₀ (r 0),
      (1 - ε) * ((r 0 - s) / (κ * sinMoment q)) ^ (1 / q) ≤ Real.artanh (a s) ∧
        Real.artanh (a s) ≤ (1 + ε) * ((r 0 - s) / (κ * sinMoment q)) ^ (1 / q) := by
  have hm := sinMoment_pos hq
  -- choose the accuracy of the constant
  have hc1 : ContinuousAt (fun e : ℝ => ((1 + e)⁻¹) ^ (1 / q)) 0 := by
    refine ContinuousAt.rpow_const ?_ (Or.inl (by norm_num))
    exact (continuousAt_const.add continuousAt_id).inv₀ (by norm_num)
  have hc2 : ContinuousAt (fun e : ℝ => ((1 - e)⁻¹) ^ (1 / q) / (1 - e)) 0 := by
    refine ContinuousAt.div (ContinuousAt.rpow_const ?_ (Or.inl (by norm_num)))
      (continuousAt_const.sub continuousAt_id) (by norm_num)
    exact (continuousAt_const.sub continuousAt_id).inv₀ (by norm_num)
  have h1 : ∀ᶠ e in 𝓝 (0 : ℝ), 1 - ε < ((1 + e)⁻¹) ^ (1 / q) :=
    hc1.eventually (lt_mem_nhds (by simp; exact hε))
  have h2 : ∀ᶠ e in 𝓝 (0 : ℝ), ((1 - e)⁻¹) ^ (1 / q) / (1 - e) < 1 + ε :=
    hc2.eventually (gt_mem_nhds (by simp; exact hε))
  obtain ⟨e₀, he₀, h3⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  set e := min (e₀ / 2) (1 / 2) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 / 2 := min_le_right _ _
  obtain ⟨h4, h5⟩ := h3 (y := e) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos he0]
    linarith [min_le_left (e₀ / 2) (1 / 2 : ℝ)])
  obtain ⟨δ, hδ, hδ1, h6⟩ := innerMean_bounds hr hq hk (mul_pos hκ he0)
  obtain ⟨s₀, hs₀, h7⟩ := ha.small hr hp hq hκ hk (lt_min hδ he0)
  refine ⟨s₀, hs₀, fun s hs => ?_⟩
  have hs' : s ∈ Set.Ioo 1 (r 0) := ⟨hs₀.1.trans hs.1, hs.2⟩
  obtain ⟨h8, h9⟩ := ha s hs'
  have h10 := h7 s hs
  obtain ⟨h11, h12⟩ := h6 (a s) h8.1 (h10.trans_le (min_le_left _ _))
  rw [h9] at h11 h12
  have hK : 0 < κ * sinMoment q := by positivity
  set X := (r 0 - s) / (κ * sinMoment q) with hX
  have hX0 : 0 < X := div_pos (by linarith [hs.2]) hK
  have hXe : r 0 - s = κ * sinMoment q * X := by rw [hX]; field_simp
  have hpw : 0 < a s ^ q := Real.rpow_pos_of_pos h8.1 q
  have h13 : (1 - e) * a s ^ q ≤ X := by
    rw [hX, le_div_iff₀ hK]
    linarith
  have h14 : X ≤ (1 + e) * a s ^ q := by
    rw [hX, div_le_iff₀ hK]
    linarith
  have hroot : (a s ^ q) ^ (1 / q) = a s := by
    rw [← Real.rpow_mul h8.1.le, mul_one_div_cancel hq.ne', Real.rpow_one]
  have hq' : 0 ≤ 1 / q := by positivity
  have hXr : 0 ≤ X ^ (1 / q) := Real.rpow_nonneg hX0.le _
  have hae : a s < e := h10.trans_le (min_le_right _ _)
  constructor
  · have h15 : (1 + e)⁻¹ * X ≤ a s ^ q := by
      rw [inv_mul_le_iff₀ (by linarith)]
      exact h14
    have h16 := Real.rpow_le_rpow (by positivity) h15 hq'
    rw [hroot, Real.mul_rpow (by positivity) hX0.le] at h16
    calc (1 - ε) * X ^ (1 / q) ≤ ((1 + e)⁻¹) ^ (1 / q) * X ^ (1 / q) := by gcongr
      _ ≤ a s := h16
      _ ≤ Real.artanh (a s) := artanh_ge ⟨h8.1.le, h8.2⟩
  · have h1e : 0 < 1 - e := by linarith
    have h15 : a s ^ q ≤ (1 - e)⁻¹ * X := by
      rw [le_inv_mul_iff₀ h1e]
      exact h13
    have h16 := Real.rpow_le_rpow hpw.le h15 hq'
    rw [hroot, Real.mul_rpow (by positivity) hX0.le] at h16
    calc Real.artanh (a s) ≤ a s / (1 - a s) := artanh_le ⟨h8.1.le, h8.2⟩
      _ ≤ a s / (1 - e) := div_le_div_of_nonneg_left h8.1.le h1e (by linarith)
      _ ≤ ((1 - e)⁻¹) ^ (1 / q) * X ^ (1 / q) / (1 - e) := by gcongr
      _ = ((1 - e)⁻¹) ^ (1 / q) / (1 - e) * X ^ (1 / q) := by ring
      _ ≤ (1 + ε) * X ^ (1 / q) := by gcongr

/-- `∫_γ^{c} ((c - s)/K)^{1/q} ds`. -/
theorem integral_root (hq : 0 < q) {K c γ : ℝ} (hK : 0 < K) (hγ : γ < c) :
    IntervalIntegrable (fun s => ((c - s) / K) ^ (1 / q)) volume γ c ∧
      ∫ s in γ..c, ((c - s) / K) ^ (1 / q) = q / (q + 1) * K ^ (-(1 / q)) * (c - γ) ^ (1 + 1 / q) := by
  have hq' : 0 < 1 / q := by positivity
  constructor
  · refine Continuous.intervalIntegrable ?_ _ _
    exact ((continuous_const.sub continuous_id).div_const K).rpow_const fun _ => Or.inr hq'.le
  · have h1 : ∫ s in γ..c, ((c - s) / K) ^ (1 / q) = ∫ s in γ..c, K ^ (-(1 / q)) * (c - s) ^ (1 / q) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hγ.le] at hs
      rw [Real.div_rpow (by linarith [hs.2]) hK.le, Real.rpow_neg hK.le]
      ring
    rw [h1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (1 / q)) c, sub_self,
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
      show 1 + 1 / q = 1 / q + 1 by ring, show 1 / q + 1 = (q + 1) / q by field_simp; ring]
    field_simp

/-- **Part (3), the rate near the upper end.** Let `ρ = r η` be a design density with `r` even,
nonincreasing on `[0, 1]` and not constant, and let `(r(0) - r(x))/x^q → κ` as `x` decreases to `0`,
with `q, κ > 0`. Then `Λ(γ) / [(2q/(q+1)) (κ m_q)^{-1/q} (γ₊ - γ)^{1+1/q}] → 1` as `γ` increases to
`γ₊`. -/
theorem rate_at_upper_end (r : ℝ → ℝ) (hr : IsDesign r) (hp : IsPeaked r) (q κ : ℝ) (hq : 0 < q)
    (hκ : 0 < κ) (hk : HasPowerPeak r q κ) :
    Tendsto (fun γ : ℝ => rate r γ /
        (2 * q / (q + 1) * (κ * sinMoment q) ^ (-(1 / q)) * (ratioMax r - γ) ^ (1 + 1 / q)))
      (𝓝[<] ratioMax r) (𝓝 1) := by
  have hm := sinMoment_pos hq
  have hK : 0 < κ * sinMoment q := by positivity
  rw [hp.ratioMax_eq hr]
  -- a choice of `a(s)`
  have hex : ∀ s, ∃ y, s ∈ Set.Ioo 1 (r 0) → y ∈ Set.Ioo (0 : ℝ) 1 ∧ innerMean r y = s := fun s => by
    by_cases hs : s ∈ Set.Ioo 1 (r 0)
    · obtain ⟨y, hy, -⟩ := exists_innerMean hr hp hs
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose a ha' using hex
  have ha : IsInnerInv r a := fun s hs => ha' s hs
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨s₀, hs₀, h1⟩ := artanh_bounds hr hp hq hκ hk ha (half_pos hε)
  refine ⟨r 0 - s₀, by linarith [hs₀.2], fun γ hγ hd => ?_⟩
  have hγ1 : γ < r 0 := hγ
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)] at hd
  have hγ' : γ ∈ Set.Ioo 1 (r 0) := ⟨by linarith [hs₀.1], hγ1⟩
  obtain ⟨h2, h3⟩ := rate_inner hr hp ha hγ'
  obtain ⟨h4, h5⟩ := integral_root hq hK hγ1
  have h6 : ∀ s ∈ Set.Ioo γ (r 0), s ∈ Set.Ioo s₀ (r 0) := fun s hs => ⟨by linarith [hs.1], hs.2⟩
  have h7 := intervalIntegral.integral_mono_on_of_le_Ioo hγ1.le (h4.const_mul (1 - ε / 2)) h2
    fun s hs => (h1 s (h6 s hs)).1
  have h8 := intervalIntegral.integral_mono_on_of_le_Ioo hγ1.le h2 (h4.const_mul (1 + ε / 2))
    fun s hs => (h1 s (h6 s hs)).2
  rw [intervalIntegral.integral_const_mul, h5] at h7 h8
  set D := q / (q + 1) * (κ * sinMoment q) ^ (-(1 / q)) * (r 0 - γ) ^ (1 + 1 / q) with hD
  have hD0 : 0 < D := by
    have h9 : 0 < r 0 - γ := by linarith
    have := Real.rpow_pos_of_pos hK (-(1 / q))
    have := Real.rpow_pos_of_pos h9 (1 + 1 / q)
    positivity
  have h10 : 2 * q / (q + 1) * (κ * sinMoment q) ^ (-(1 / q)) * (r 0 - γ) ^ (1 + 1 / q) = 2 * D := by
    rw [hD]
    ring
  rw [h10, h3, mul_div_mul_left _ _ two_ne_zero, Real.dist_eq]
  have h11 : |(∫ s in γ..r 0, Real.artanh (a s)) / D - 1| ≤ ε / 2 := by
    rw [abs_le]
    constructor
    · have := (le_div_iff₀ hD0).2 h7
      linarith
    · have := (div_le_iff₀ hD0).2 h8
      linarith
  linarith

end ExponentialWindow
