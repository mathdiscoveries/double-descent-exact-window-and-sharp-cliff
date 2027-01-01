/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Kernel
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Potentials near a Lebesgue point

At a point `φ` where `m` is approximated by its value `m φ` in the mean, the potential grows off the
circle like `(s/2) m φ`. This is the vertical growth estimate (0.2) of the proof, in the angle. It
gives `LebPt.le_cavg` in `CircleCompare.lean`, the bound for `m φ` at a point where the potential is maximal.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

theorem cavg_eq_symm {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) :
    cavg f = (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, f θ := by
  rw [cavg]
  have := hf.intervalIntegral_add_eq (-Real.pi) 0
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at this
  rw [this]

/-- `lk s - lk 0`, a nonnegative kernel with the average `s/2`. -/
def dk (s t : ℝ) : ℝ := lk s t - lk 0 t

theorem dk_periodic (s : ℝ) : Function.Periodic (dk s) (2 * Real.pi) := fun t => by
  simp only [dk, lk_periodic s t, lk_periodic 0 t]

theorem intervalIntegrable_dk (s a b : ℝ) : IntervalIntegrable (dk s) volume a b :=
  (intervalIntegrable_lk s a b).sub (intervalIntegrable_lk 0 a b)

theorem dk_nonneg {s : ℝ} (hs : 0 ≤ s) {t : ℝ} (ht : Real.cos t ≠ 1) : 0 ≤ dk s t :=
  sub_nonneg.2 (lk_mono le_rfl hs ht)

theorem cavg_dk {s : ℝ} (hs : 0 ≤ s) : cavg (dk s) = s / 2 := by
  unfold dk
  rw [cavg_sub (intervalIntegrable_lk s _ _) (intervalIntegrable_lk 0 _ _), cavg_lk hs,
    cavg_lk le_rfl]
  ring

theorem cosh_sub_one_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : Real.cosh s - 1 ≤ s ^ 2 := by
  have h := Real.cosh_le_exp_half_sq s
  have h4 : 0 ≤ s ^ 2 := sq_nonneg s
  have h2 : s ^ 2 / 2 ≤ 1 / 2 := by nlinarith
  have h3 := Real.abs_exp_sub_one_le (x := s ^ 2 / 2) (by
    rw [abs_of_nonneg (by positivity)]; linarith)
  rw [abs_of_nonneg (by positivity : 0 ≤ s ^ 2 / 2)] at h3
  linarith [(abs_le.1 h3).2]

theorem one_add_sq_half_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have h1 := Real.cosh_two_mul (x / 2)
  have h2 := Real.cosh_sq (x / 2)
  rw [mul_div_cancel₀ x two_ne_zero] at h1
  have h3 : (x / 2) ^ 2 ≤ Real.sinh (x / 2) ^ 2 := by
    rw [← sq_abs, ← sq_abs (Real.sinh (x / 2)), Real.abs_sinh]
    gcongr
    exact Real.self_le_sinh_iff.2 (abs_nonneg _)
  linarith

theorem half_sub_cos_ge {t : ℝ} (ht : |t| ≤ Real.pi) :
    4 * (t / Real.pi) ^ 2 ≤ 2 - 2 * Real.cos t := by
  have h1 := Real.cos_le_one_sub_mul_cos_sq (x := t) ht
  have : 2 / Real.pi ^ 2 * t ^ 2 = 2 * (t / Real.pi) ^ 2 := by ring
  linarith

/-- For `0 ≤ s ≤ 1` and `t ≠ 0` the kernel is at most of the size `s²/t²`. -/
theorem dk_le {s t : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (ht0 : t ≠ 0) (ht : |t| ≤ Real.pi) :
    dk s t ≤ 3 * s ^ 2 / t ^ 2 := by
  have hpi := Real.pi_pos
  have h2 := half_sub_cos_ge ht
  have h3 : 0 < 4 * (t / Real.pi) ^ 2 := by positivity
  have h4 : 0 < 2 - 2 * Real.cos t := h3.trans_le h2
  have h5 := Real.one_le_cosh s
  have h6 := cosh_sub_one_le h0 h1
  have e : dk s t = Real.log (1 + (2 * Real.cosh s - 2) / (2 - 2 * Real.cos t)) / 2 := by
    rw [dk, lk, lk, Real.cosh_zero, mul_one, ← sub_div, ← Real.log_div (by linarith) h4.ne']
    congr 2
    rw [eq_comm, ← add_right_inj (-1 : ℝ)]
    have h' := h4.ne'
    rw [show -1 + (1 + (2 * Real.cosh s - 2) / (2 - 2 * Real.cos t)) =
      (2 * Real.cosh s - 2) / (2 - 2 * Real.cos t) by ring, neg_add_eq_sub, div_sub_one h']
    congr 1
    ring
  have h7 : (2 * Real.cosh s - 2) / (2 - 2 * Real.cos t) ≤ 2 * s ^ 2 / (4 * (t / Real.pi) ^ 2) := by
    gcongr
    linarith
  have h8 : 2 * s ^ 2 / (4 * (t / Real.pi) ^ 2) = s ^ 2 / t ^ 2 * (Real.pi ^ 2 / 2) := by
    field_simp
    ring
  have h9 : 0 ≤ (2 * Real.cosh s - 2) / (2 - 2 * Real.cos t) := div_nonneg (by linarith) h4.le
  have h10 := Real.log_le_sub_one_of_pos (x := 1 + (2 * Real.cosh s - 2) / (2 - 2 * Real.cos t))
    (by linarith)
  have h11 : Real.pi ^ 2 ≤ 12 := by nlinarith [Real.pi_lt_d2]
  have h12 : 0 ≤ s ^ 2 / t ^ 2 := by positivity
  rw [e, mul_div_assoc]
  nlinarith

/-- The kernel splits into one with the small average `s'/2` and a bounded one. -/
theorem dk_le_add {s s' t : ℝ} (hs' : 0 < s') (hs : s' ≤ s) :
    dk s t ≤ dk s' t + Real.log ((Real.cosh s - 1) / (Real.cosh s' - 1)) / 2 := by
  have h1 := Real.one_lt_cosh.2 hs'.ne'
  have h2 : Real.cosh s' ≤ Real.cosh s :=
    Real.cosh_le_cosh.2 (by rwa [abs_of_pos hs', abs_of_pos (hs'.trans_le hs)])
  have h3 := Real.cos_le_one t
  have h4 : lk s t - lk s' t ≤ Real.log ((Real.cosh s - 1) / (Real.cosh s' - 1)) / 2 := by
    rw [lk, lk, ← sub_div, ← Real.log_div (by linarith) (by linarith)]
    refine div_le_div_of_nonneg_right (Real.log_le_log (div_pos (by linarith) (by linarith)) ?_)
      two_pos.le
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  unfold dk
  linarith

variable {m : ℝ → ℝ} {B : ℝ}

/-- `φ` is a Lebesgue point of `m`, and `|m φ| ≤ B`. -/
def LebPt (m : ℝ → ℝ) (B φ : ℝ) : Prop :=
  |m φ| ≤ B ∧ Tendsto (fun δ : ℝ => δ⁻¹ * ∫ v in (-δ)..δ, |m (φ + v) - m φ|) (𝓝[>] 0) (𝓝 0)

theorem ae_lebPt (hm : IsCirc m B) : ∀ᵐ φ : ℝ, LebPt m B φ := by
  have hloc : LocallyIntegrable m volume := by
    refine (locallyIntegrable_const B).mono hm.aesm ?_
    filter_upwards [hm.bdd] with t ht
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hm.bound_nonneg]
    exact ht
  filter_upwards [hm.bdd, IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hloc 1]
    with φ h1 h2
  refine ⟨h1, ?_⟩
  have h3 := (h2 (l := 𝓝[>] (0 : ℝ)) (fun _ => φ) (fun δ => δ) tendsto_id
    (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) => by
      rw [one_mul]; exact Metric.mem_closedBall_self hδ.le)).const_mul 2
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : (0 : ℝ) < δ := hδ
  rw [setAverage_eq, Real.closedBall_eq_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), smul_eq_mul, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)]
  have h4 := intervalIntegral.integral_comp_add_left (a := -δ) (b := δ) (fun y => |m y - m φ|) φ
  rw [h4]
  simp only [Real.norm_eq_abs, ← sub_eq_add_neg]
  rw [show φ + δ - (φ - δ) = 2 * δ by ring, mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ two_ne_zero,
    one_mul]

theorem cpot_sub_eq (hm : IsCirc m B) (s φ : ℝ) :
    cpot s m φ - cpot 0 m φ = cavg fun t => dk s t * m (φ + t) := by
  rw [cpot, cpot, ← cavg_sub (cpot_integrable hm s φ _ _) (cpot_integrable hm 0 φ _ _)]
  congr 1
  ext t
  rw [dk]
  ring

theorem dk_mul_integrable (hm : IsCirc m B) (s φ a b : ℝ) :
    IntervalIntegrable (fun t => dk s t * m (φ + t)) volume a b :=
  (hm.shift φ).mul_integrable (intervalIntegrable_dk s a b)

theorem ae_ne_zero : ∀ᵐ t : ℝ, t ≠ 0 := by
  simp [ae_iff]

/-- The part of the average away from `0` is small. -/
theorem integral_tail_le {s δ : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ Real.pi) :
    (∫ t in δ..Real.pi, dk s t) ≤ 3 * s ^ 2 / δ ∧
      (∫ t in (-Real.pi)..(-δ), dk s t) ≤ 3 * s ^ 2 / δ := by
  have hd : ∀ t ∈ Set.uIcc δ Real.pi, HasDerivAt (fun t : ℝ => -(3 * s ^ 2) * t⁻¹)
      (3 * s ^ 2 / t ^ 2) t := fun t ht => by
    rw [Set.uIcc_of_le hδ'] at ht
    have ht0 : t ≠ 0 := (hδ.trans_le ht.1).ne'
    have := (hasDerivAt_inv ht0).const_mul (-(3 * s ^ 2))
    convert this using 1
    field_simp
  have hc : IntervalIntegrable (fun t : ℝ => 3 * s ^ 2 / t ^ 2) volume δ Real.pi := by
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [Set.uIcc_of_le hδ'] at ht
    have ht0 : t ≠ 0 := (hδ.trans_le ht.1).ne'
    exact (continuousAt_const.div (by fun_prop) (by positivity)).continuousWithinAt
  have key : (∫ t in δ..Real.pi, dk s t) ≤ 3 * s ^ 2 / δ := by
    calc (∫ t in δ..Real.pi, dk s t) ≤ ∫ t in δ..Real.pi, 3 * s ^ 2 / t ^ 2 := by
          refine intervalIntegral.integral_mono_on hδ' (intervalIntegrable_dk s _ _) hc fun t ht => ?_
          exact dk_le h0 h1 (hδ.trans_le ht.1).ne'
            (by rw [abs_of_pos (hδ.trans_le ht.1)]; exact ht.2)
      _ = -(3 * s ^ 2) * Real.pi⁻¹ - -(3 * s ^ 2) * δ⁻¹ :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc
      _ ≤ 3 * s ^ 2 / δ := by
          have : 0 ≤ 3 * s ^ 2 * Real.pi⁻¹ := by have := Real.pi_pos; positivity
          rw [div_eq_mul_inv]
          linarith
  refine ⟨key, ?_⟩
  have h := intervalIntegral.integral_comp_neg (a := δ) (b := Real.pi) (dk s)
  rw [← h]
  simpa only [dk, lk_neg] using key

/-- The part of the average near `0`, split with `dk_le_add`. -/
theorem integral_near_le {g : ℝ → ℝ} {B' L e s a : ℝ} (hgc : IsCirc g B')
    (hgB : ∀ᵐ u : ℝ, |g u| ≤ 2 * B) (hB : 0 ≤ B) (he0 : 0 < e) (he1 : e ≤ 1) (hs0 : 0 < s)
    (hL : Real.log ((Real.cosh s - 1) / (Real.cosh (e * s) - 1)) / 2 ≤ L) (ha : 0 < a)
    (ha' : a ≤ Real.pi) :
    ∫ u in (-a)..a, dk s u * |g u| ≤ 2 * Real.pi * (B * e * s) + L * ∫ u in (-a)..a, |g u| := by
  have hes : 0 < e * s := by positivity
  have hgi : ∀ a b, IntervalIntegrable (fun u => |g u|) volume a b := fun a b =>
    (hgc.intervalIntegrable a b).abs
  have hgc' : IsCirc (fun u => |g u|) (2 * B) := by
    refine ⟨fun u => by simp only [hgc.periodic u], hgc.aesm.norm, ?_⟩
    simpa using hgB
  have hdi : ∀ a b, IntervalIntegrable (fun u => dk (e * s) u * (2 * B)) volume a b := fun a b =>
    (intervalIntegrable_dk _ a b).mul_const _
  have hpi := Real.pi_pos
  have q1 : ∫ u in (-a)..a, dk s u * |g u| ≤
      ∫ u in (-a)..a, (dk (e * s) u * (2 * B) + L * |g u|) := by
    refine intervalIntegral.integral_mono_ae (by linarith)
      (hgc'.mul_integrable (intervalIntegrable_dk s _ _))
      ((hdi _ _).add ((hgi _ _).const_mul _)) ?_
    filter_upwards [ae_cos_ne_one, hgB] with u h1 h2
    have h3 := dk_le_add (t := u) hes (by nlinarith : e * s ≤ s)
    have h5 := dk_nonneg hes.le h1
    have h6 := abs_nonneg (g u)
    calc dk s u * |g u| ≤ (dk (e * s) u + L) * |g u| := by gcongr; linarith
      _ = dk (e * s) u * |g u| + L * |g u| := by ring
      _ ≤ _ := by gcongr
  have q2 : ∫ u in (-a)..a, dk (e * s) u * (2 * B) ≤ 2 * Real.pi * (B * e * s) := by
    have r1 : ∫ u in (-a)..a, dk (e * s) u ≤ ∫ u in (-Real.pi)..Real.pi, dk (e * s) u := by
      refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
        (ae_restrict_of_ae (ae_cos_ne_one.mono fun u hu => dk_nonneg hes.le hu))
        (intervalIntegrable_dk _ _ _)
    have r2 := cavg_eq_symm (dk_periodic (e * s))
    rw [cavg_dk hes.le, eq_comm, inv_mul_eq_iff_eq_mul₀ (by positivity)] at r2
    rw [intervalIntegral.integral_mul_const]
    calc _ ≤ (2 * Real.pi * (e * s / 2)) * (2 * B) :=
          mul_le_mul_of_nonneg_right (r1.trans r2.le) (by positivity)
      _ = 2 * Real.pi * (B * e * s) := by ring
  rw [intervalIntegral.integral_add (hdi _ _) ((hgi _ _).const_mul _),
    intervalIntegral.integral_const_mul] at q1
  linarith

/-- The constants in the proof of `vertical_growth`. -/
theorem log_cosh_ratio_le {e s : ℝ} (he0 : 0 < e) (h0 : 0 < s) (h1 : s ≤ 1) :
    Real.log ((Real.cosh s - 1) / (Real.cosh (e * s) - 1)) / 2 ≤ 1 + 1 / e ^ 2 := by
  have a1 : s ^ 2 * e ^ 2 / 2 ≤ Real.cosh (e * s) - 1 := by
    have := one_add_sq_half_le_cosh (e * s)
    nlinarith
  have a2 := cosh_sub_one_le h0.le h1
  have a3 : 0 < s ^ 2 * e ^ 2 / 2 := by positivity
  have a4 : (Real.cosh s - 1) / (Real.cosh (e * s) - 1) ≤ 2 / e ^ 2 := by
    calc (Real.cosh s - 1) / (Real.cosh (e * s) - 1) ≤ s ^ 2 / (s ^ 2 * e ^ 2 / 2) := by
          gcongr
      _ = 2 / e ^ 2 := by field_simp
  have a5 : 0 < Real.cosh s - 1 := by linarith [Real.one_lt_cosh.2 h0.ne']
  have a6 := Real.log_le_sub_one_of_pos (div_pos a5 (a3.trans_le a1))
  have a7 : 2 / e ^ 2 = 2 * (1 / e ^ 2) := by ring
  linarith

/-- **Vertical growth.** Near a Lebesgue point `φ` of `m`, uniformly in a square of the size `τ`, the
potential at the height `s` exceeds the one at the height `0` by `(s/2) m φ + o(τ)`. -/
theorem vertical_growth (hm : IsCirc m B) {φ : ℝ} (hφ : LebPt m B φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ₀ > 0, ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ t s : ℝ, |t| ≤ τ → 0 ≤ s → s ≤ τ →
      |cpot s m (φ + t) - cpot 0 m (φ + t) - s / 2 * m φ| ≤ ε * τ := by
  have hB := hm.bound_nonneg
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  -- the three small quantities
  set e := min 1 (ε / (4 * (B + 1))) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : B * e ≤ ε / 4 := by
    have : e ≤ ε / (4 * (B + 1)) := min_le_right _ _
    calc B * e ≤ (B + 1) * (ε / (4 * (B + 1))) := by gcongr; linarith
      _ = ε / 4 := by field_simp
  set M := 1 + 16 * B / ε with hMdef
  have hM : 1 ≤ M := by
    have : 0 ≤ 16 * B / ε := by positivity
    linarith
  have hM2 : 4 * B / M ≤ ε / 4 := by
    rw [div_le_iff₀ (by linarith), hMdef]
    have : ε / 4 * (1 + 16 * B / ε) = ε / 4 + 4 * B := by field_simp; ring
    linarith
  set L := 1 + 1 / e ^ 2 with hL
  have hL0 : 0 < L := by positivity
  have hlog : ∀ s : ℝ, 0 < s → s ≤ 1 →
      Real.log ((Real.cosh s - 1) / (Real.cosh (e * s) - 1)) / 2 ≤ L := fun s h0 h1 =>
    log_cosh_ratio_le he0 h0 h1
  obtain ⟨δ₀, hδ₀, hδ⟩ : ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      (∫ v in (-δ)..δ, |m (φ + v) - m φ|) ≤ ε / (4 * L * (M + 1)) * δ := by
    have h := hφ.2.eventually (gt_mem_nhds (by positivity : 0 < ε / (4 * L * (M + 1))))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
    obtain ⟨δ₀, h1, h2⟩ := h
    refine ⟨δ₀, h1, fun δ h3 h4 => ?_⟩
    have := h2 (y := δ) (by rwa [Real.dist_eq, sub_zero, abs_of_pos h3]) h3
    rw [inv_mul_lt_iff₀ h3] at this
    linarith
  refine ⟨min (min 1 (1 / M)) (δ₀ / (2 * (M + 1))), by positivity, fun τ hτ hτ' t s ht hs hsτ => ?_⟩
  have hτ1 : τ ≤ 1 := hτ'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτ2 : M * τ ≤ 1 := by
    have := hτ'.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  have hτ3 : (M + 1) * τ < δ₀ := by
    have := hτ'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  rcases hs.eq_or_lt with h0 | hs0
  · subst h0
    simp
    positivity
  have hs1 : s ≤ 1 := hsτ.trans hτ1
  set g : ℝ → ℝ := fun u => m (φ + t + u) - m φ with hg
  have hgc : IsCirc g (B + |m φ|) := (hm.shift (φ + t)).sub (IsCirc.const (m φ))
  have hgB : ∀ᵐ u : ℝ, |g u| ≤ 2 * B := by
    filter_upwards [hgc.bdd] with u hu
    linarith [hφ.1]
  have hgc' : IsCirc (fun u => |g u|) (2 * B) := by
    refine ⟨fun u => by simp only [hgc.periodic u], hgc.aesm.norm, ?_⟩
    simpa using hgB
  have hgi : ∀ a b, IntervalIntegrable (fun u => dk s u * |g u|) volume a b := fun a b =>
    hgc'.mul_integrable (intervalIntegrable_dk s a b)
  have hdi : ∀ s a b, IntervalIntegrable (fun u => dk s u * (2 * B)) volume a b := fun s a b =>
    (intervalIntegrable_dk s a b).mul_const _
  have e1 : cpot s m (φ + t) - cpot 0 m (φ + t) - s / 2 * m φ = cavg fun u => dk s u * g u := by
    rw [cpot_sub_eq hm, ← cavg_dk hs, mul_comm, ← cavg_const_mul,
      ← cavg_sub (dk_mul_integrable hm s _ _ _) ((intervalIntegrable_dk s _ _).const_mul _)]
    congr 1
    ext u
    simp only [hg]
    ring
  have e2 : |cavg fun u => dk s u * g u| ≤ cavg fun u => dk s u * |g u| := by
    refine (abs_cavg_le _).trans (le_of_eq (cavg_congr_ae ?_))
    filter_upwards [ae_cos_ne_one] with u hu
    rw [abs_mul, abs_of_nonneg (dk_nonneg hs hu)]
  have hper : Function.Periodic (fun u => dk s u * |g u|) (2 * Real.pi) := fun u => by
    simp only [dk_periodic s u, hgc.periodic u]
  rw [e1]
  refine e2.trans ?_
  rw [cavg_eq_symm hper]
  have hMτ : 0 < M * τ := by positivity
  have split : ∫ u in (-Real.pi)..Real.pi, dk s u * |g u| =
      (∫ u in (-Real.pi)..(-(M * τ)), dk s u * |g u|) +
        (∫ u in (-(M * τ))..(M * τ), dk s u * |g u|) +
          ∫ u in (M * τ)..Real.pi, dk s u * |g u| := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hgi _ _) (hgi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hgi _ _) (hgi _ _)]
  have hae : ∀ᵐ u : ℝ, dk s u * |g u| ≤ dk s u * (2 * B) := by
    filter_upwards [ae_cos_ne_one, hgB] with u h1 h2
    exact mul_le_mul_of_nonneg_left h2 (dk_nonneg hs h1)
  obtain ⟨t1, t2⟩ := integral_tail_le hs hs1 hMτ (by linarith)
  have htail : 3 * s ^ 2 / (M * τ) ≤ 3 * τ / M := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : s ^ 2 ≤ τ ^ 2 := by gcongr
    nlinarith [mul_pos hτ (by linarith : 0 < M)]
  have p1 : ∫ u in (-Real.pi)..(-(M * τ)), dk s u * |g u| ≤ 3 * τ / M * (2 * B) := by
    refine (intervalIntegral.integral_mono_ae (by linarith) (hgi _ _) (hdi s _ _) hae).trans ?_
    rw [intervalIntegral.integral_mul_const]
    exact mul_le_mul_of_nonneg_right (t2.trans htail) (by positivity)
  have p3 : ∫ u in (M * τ)..Real.pi, dk s u * |g u| ≤ 3 * τ / M * (2 * B) := by
    refine (intervalIntegral.integral_mono_ae (by linarith) (hgi _ _) (hdi s _ _) hae).trans ?_
    rw [intervalIntegral.integral_mul_const]
    exact mul_le_mul_of_nonneg_right (t1.trans htail) (by positivity)
  have hes : 0 < e * s := by positivity
  have p2 : ∫ u in (-(M * τ))..(M * τ), dk s u * |g u| ≤
      2 * Real.pi * (B * e * τ) + L * (ε / (4 * L * (M + 1)) * ((M + 1) * τ)) := by
    have q1 := integral_near_le hgc hgB hB he0 he1 hs0 (hlog s hs0 hs1) hMτ (by linarith)
    have q3 : ∫ u in (-(M * τ))..(M * τ), |g u| ≤ ε / (4 * L * (M + 1)) * ((M + 1) * τ) := by
      have r1 := intervalIntegral.integral_comp_add_left (a := -(M * τ)) (b := M * τ)
        (fun v => |m (φ + v) - m φ|) t
      have r2 : ∫ u in (-(M * τ))..(M * τ), |g u| =
          ∫ v in (t + -(M * τ))..(t + M * τ), |m (φ + v) - m φ| := by
        rw [← r1]
        simp only [hg, add_assoc]
      have ht' := abs_le.1 ht
      rw [r2]
      refine (intervalIntegral.integral_mono_interval (c := -((M + 1) * τ)) (d := (M + 1) * τ)
        (by linarith) (by linarith) (by linarith)
        (Eventually.of_forall fun v => abs_nonneg _) ?_).trans (hδ _ (by positivity) hτ3)
      exact (((hm.shift φ).sub (IsCirc.const (m φ))).intervalIntegrable _ _).abs
    have q4 : 2 * Real.pi * (B * e * s) ≤ 2 * Real.pi * (B * e * τ) := by gcongr
    linarith [mul_le_mul_of_nonneg_left q3 hL0.le]
  have e5 : L * (ε / (4 * L * (M + 1)) * ((M + 1) * τ)) = ε / 4 * τ := by
    field_simp
  have e6 : 3 * τ / M * (2 * B) = 3 / 2 * (4 * B / M) * τ := by ring
  rw [e5] at p2
  rw [e6] at p1 p3
  rw [split, inv_mul_le_iff₀ (by positivity)]
  have b1 : 4 * B / M * τ ≤ ε / 4 * τ := by gcongr
  have b2 : B * e * τ ≤ ε / 4 * τ := by gcongr
  have b3 : 0 ≤ ε * τ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left b2 hpi.le, mul_le_mul_of_nonneg_right hpi3.le b3]

end ExponentialWindow
