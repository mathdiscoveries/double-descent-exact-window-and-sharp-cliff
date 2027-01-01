/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.MaxPrinciple
public import ExponentialWindowDoubleDescentPolynomialRegression.Lebesgue

/-!
# Extremal functions on the circle: comparison

`Upper R m` says that `m ≥ R` and that the potential of `m` is maximal almost everywhere where
`m > R`. In the angle this is the extremal problem for `γ > 1`, and the problem for `γ < 1` is the
same one for `-R` and `-m`. Lemma 1 of the written proof has an inequality with the
Green function on all of `ℂ`. In its place this file compares two potentials on the circle, that is on `[-1, 1]`
only (`Upper.cpot_sub_le`). It has the statements of Lemma 1 on the densities, among them the bound
`m ≤ max(R, γ)`, and the behaviour of the oscillation of the potential. Uniqueness is
`Upper.unique` in `CircleExistence.lean`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

theorem LebPt.neg {m : ℝ → ℝ} {B φ : ℝ} (h : LebPt m B φ) : LebPt (fun t => -m t) B φ := by
  refine ⟨by rw [abs_neg]; exact h.1, ?_⟩
  refine h.2.congr fun δ => ?_
  congr 1
  refine intervalIntegral.integral_congr fun v _ => ?_
  simp only [neg_sub_neg]
  exact abs_sub_comm _ _

theorem IsCirc.neg {m : ℝ → ℝ} {B : ℝ} (h : IsCirc m B) : IsCirc (fun t => -m t) B :=
  ⟨fun t => by simp only [h.periodic t], h.aesm.neg, by simpa using h.bdd⟩

theorem cpot_neg (m : ℝ → ℝ) (s φ : ℝ) : cpot s (fun t => -m t) φ = -cpot s m φ := by
  have := cpot_const_mul (m := m) (-1) s φ
  simpa using this

theorem cavg_neg_fun (m : ℝ → ℝ) : cavg (fun t => -m t) = -cavg m := by
  have := cavg_const_mul (-1) m
  simpa using this

variable {m : ℝ → ℝ} {B : ℝ}

/-- At a Lebesgue point where the potential is maximal, `m` is at most its average. -/
theorem LebPt.le_cavg (hm : IsCirc m B) {φ : ℝ} (hφ : LebPt m B φ)
    (hmax : ∀ ψ, cpot 0 m ψ ≤ cpot 0 m φ) : m φ ≤ cavg m := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨τ, hτ, h⟩ := vertical_growth hm hφ (half_pos hε)
  have h1 := h τ hτ le_rfl 0 τ (by simpa using hτ.le) hτ.le le_rfl
  rw [add_zero] at h1
  have h2 := cpot_le_of_isMax hm hmax hτ.le
  have h3 := (abs_le.1 h1).1
  have h4 : τ * m φ ≤ τ * (cavg m + ε) := by linarith
  exact le_of_mul_le_mul_left h4 hτ

theorem LebPt.cavg_le (hm : IsCirc m B) {φ : ℝ} (hφ : LebPt m B φ)
    (hmin : ∀ ψ, cpot 0 m φ ≤ cpot 0 m ψ) : cavg m ≤ m φ := by
  have := LebPt.le_cavg hm.neg hφ.neg fun ψ => by
    rw [cpot_neg, cpot_neg]
    exact neg_le_neg (hmin ψ)
  rw [cavg_neg_fun] at this
  linarith

/-- If the potential is maximal at `φ` and `m ≥ c` near `φ`, then `c` is at most the average. -/
theorem le_cavg_of_near (hm : IsCirc m B) {φ c δ : ℝ} (hδ : 0 < δ)
    (hmax : ∀ ψ, cpot 0 m ψ ≤ cpot 0 m φ) (hc : ∀ᵐ t : ℝ, |t| < δ → c ≤ m (φ + t)) :
    c ≤ cavg m := by
  have hpi := Real.pi_pos
  wlog hδ' : δ ≤ Real.pi generalizing δ
  · exact this (δ := Real.pi) hpi (hc.mono fun t ht h => ht (h.trans (not_le.1 hδ'))) le_rfl
  have hB := hm.bound_nonneg
  set K := B + |c| with hK
  have hg : IsCirc (fun t => m (φ + t) - c) K := (hm.shift φ).sub (IsCirc.const c)
  have key : ∀ s : ℝ, 0 < s → s ≤ 1 → c ≤ cavg m + s * (2 * Real.pi)⁻¹ * (12 * K / δ) := by
    intro s hs hs1
    have h1 := cpot_le_of_isMax hm hmax hs.le
    rw [cpot_sub_eq hm] at h1
    have hi : ∀ a b, IntervalIntegrable (fun t => dk s t * (m (φ + t) - c)) volume a b := fun a b =>
      hg.mul_integrable (intervalIntegrable_dk s a b)
    have h2 : (cavg fun t => dk s t * m (φ + t)) =
        s / 2 * c + cavg fun t => dk s t * (m (φ + t) - c) := by
      rw [← cavg_dk hs.le, mul_comm, ← cavg_const_mul,
        ← cavg_add ((intervalIntegrable_dk s _ _).const_mul _) (hi _ _)]
      congr 1
      ext t
      ring
    have hper : Function.Periodic (fun t => dk s t * (m (φ + t) - c)) (2 * Real.pi) := fun t => by
      simp only [dk_periodic s t, hg.periodic t]
    have h3 : -(2 * (3 * s ^ 2 / δ * K)) ≤
        ∫ t in (-Real.pi)..Real.pi, dk s t * (m (φ + t) - c) := by
      have hsplit : ∫ t in (-Real.pi)..Real.pi, dk s t * (m (φ + t) - c) =
          (∫ t in (-Real.pi)..(-δ), dk s t * (m (φ + t) - c)) +
            (∫ t in (-δ)..δ, dk s t * (m (φ + t) - c)) +
              ∫ t in δ..Real.pi, dk s t * (m (φ + t) - c) := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
          intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
      have hlow : ∀ᵐ t : ℝ, dk s t * (-K) ≤ dk s t * (m (φ + t) - c) := by
        filter_upwards [ae_cos_ne_one, hg.bdd] with t h1 h2
        exact mul_le_mul_of_nonneg_left (abs_le.1 h2).1 (dk_nonneg hs.le h1)
      have hKi : ∀ a b, IntervalIntegrable (fun t => dk s t * (-K)) volume a b := fun a b =>
        (intervalIntegrable_dk s a b).mul_const _
      obtain ⟨t1, t2⟩ := integral_tail_le hs.le hs1 hδ hδ'
      have hK0 : 0 ≤ K := hg.bound_nonneg
      have a1 := intervalIntegral.integral_mono_ae (by linarith : -Real.pi ≤ -δ) (hKi _ _) (hi _ _)
        hlow
      have a3 := intervalIntegral.integral_mono_ae hδ' (hKi _ _) (hi _ _) hlow
      have a2 : 0 ≤ ∫ t in (-δ)..δ, dk s t * (m (φ + t) - c) := by
        rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
        refine setIntegral_nonneg_of_ae_restrict ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae ae_cos_ne_one,
          ae_restrict_of_ae hc] with t h1 h2 h3
        exact mul_nonneg (dk_nonneg hs.le h2) (sub_nonneg.2 (h3 (abs_lt.2 h1)))
      rw [intervalIntegral.integral_mul_const] at a1 a3
      rw [hsplit]
      have b1 := mul_le_mul_of_nonneg_right t1 hK0
      have b2 := mul_le_mul_of_nonneg_right t2 hK0
      linarith
    rw [h2, cavg_eq_symm hper] at h1
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)
    have h5 : s / 2 * c ≤ s / 2 * (cavg m + s * (2 * Real.pi)⁻¹ * (12 * K / δ)) := by
      have : s / 2 * (cavg m + s * (2 * Real.pi)⁻¹ * (12 * K / δ)) =
        s / 2 * cavg m + (2 * Real.pi)⁻¹ * (2 * (3 * s ^ 2 / δ * K)) := by ring
      rw [this]
      linarith
    exact le_of_mul_le_mul_left h5 (by positivity)
  have hlim : Tendsto (fun s : ℝ => cavg m + s * (2 * Real.pi)⁻¹ * (12 * K / δ)) (𝓝[>] 0)
      (𝓝 (cavg m)) := by
    have : Tendsto (fun s : ℝ => cavg m + s * (2 * Real.pi)⁻¹ * (12 * K / δ)) (𝓝 0)
        (𝓝 (cavg m + 0 * (2 * Real.pi)⁻¹ * (12 * K / δ))) := Continuous.tendsto (by fun_prop) 0
    rw [zero_mul, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with s hs using key s hs.1 hs.2

/-! ## Maxima of periodic continuous functions -/

theorem exists_max_periodic {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) : ∃ φ, ∀ ψ, f ψ ≤ f φ := by
  obtain ⟨φ, -, hφ⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.2 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) hf.continuousOn
  refine ⟨φ, fun ψ => ?_⟩
  obtain ⟨y, hy, h⟩ := hp.exists_mem_Ico₀ (by positivity) ψ
  rw [h]
  exact hφ ⟨hy.1, hy.2.le⟩

/-- The maximum of the potential. -/
def pmax (m : ℝ → ℝ) : ℝ := sSup (Set.range (cpot 0 m))

/-- The minimum of the potential. -/
def pmin (m : ℝ → ℝ) : ℝ := sInf (Set.range (cpot 0 m))

theorem isGreatest_pmax (hm : IsCirc m B) : IsGreatest (Set.range (cpot 0 m)) (pmax m) := by
  obtain ⟨φ, hφ⟩ := exists_max_periodic (continuous_cpot_zero hm) (cpot_periodic hm 0)
  have h : IsGreatest (Set.range (cpot 0 m)) (cpot 0 m φ) :=
    ⟨⟨φ, rfl⟩, by rintro _ ⟨ψ, rfl⟩; exact hφ ψ⟩
  rwa [pmax, h.csSup_eq]

theorem pmin_eq_neg (m : ℝ → ℝ) : pmin m = -pmax fun t => -m t := by
  have : Set.range (cpot 0 fun t => -m t) = -Set.range (cpot 0 m) := by
    ext y
    simp only [Set.mem_range, Set.mem_neg, cpot_neg]
    exact exists_congr fun φ => neg_eq_iff_eq_neg
  rw [pmax, this, Real.sSup_neg, neg_neg, pmin]

theorem isLeast_pmin (hm : IsCirc m B) : IsLeast (Set.range (cpot 0 m)) (pmin m) := by
  obtain ⟨⟨φ, hφ⟩, h2⟩ := isGreatest_pmax hm.neg
  rw [pmin_eq_neg]
  refine ⟨⟨φ, by rw [← hφ, cpot_neg, neg_neg]⟩, ?_⟩
  rintro _ ⟨ψ, rfl⟩
  have := h2 ⟨ψ, rfl⟩
  rw [cpot_neg] at this
  linarith

theorem cpot_le_pmax (hm : IsCirc m B) (φ : ℝ) : cpot 0 m φ ≤ pmax m := (isGreatest_pmax hm).2 ⟨φ, rfl⟩

theorem pmin_le_cpot (hm : IsCirc m B) (φ : ℝ) : pmin m ≤ cpot 0 m φ := (isLeast_pmin hm).2 ⟨φ, rfl⟩

/-- The oscillation of the potential. -/
def osc (m : ℝ → ℝ) : ℝ := pmax m - pmin m

theorem osc_neg (m : ℝ → ℝ) : osc (fun t => -m t) = osc m := by
  have h1 := pmin_eq_neg m
  have h2 := pmin_eq_neg fun t => -m t
  simp only [neg_neg] at h2
  rw [osc, osc, h1, h2]
  ring

theorem osc_nonneg (hm : IsCirc m B) : 0 ≤ osc m :=
  sub_nonneg.2 ((pmin_le_cpot hm 0).trans (cpot_le_pmax hm 0))

/-! ## Extremal functions -/

/-- `m ≥ R`, and the potential of `m` is maximal almost everywhere where `m > R`. -/
structure Upper (R m : ℝ → ℝ) : Prop where
  /-- `R ≤ m`. -/
  le : ∀ᵐ θ : ℝ, R θ ≤ m θ
  /-- The potential is maximal where `R < m`. -/
  isMax : ∀ᵐ θ : ℝ, R θ < m θ → ∀ φ, cpot 0 m φ ≤ cpot 0 m θ

variable {R m₁ m₂ : ℝ → ℝ} {B₁ B₂ : ℝ}

theorem Upper.eq_pmax (hm : IsCirc m B) (h : Upper R m) :
    ∀ᵐ θ : ℝ, R θ < m θ → cpot 0 m θ = pmax m := by
  filter_upwards [h.isMax] with θ hθ hlt
  refine le_antisymm (cpot_le_pmax hm θ) ?_
  obtain ⟨⟨φ, hφ⟩, -⟩ := isGreatest_pmax hm
  rw [← hφ]
  exact hθ hlt φ

/-- At every point either the potential of `m` is maximal, or `m = R` almost everywhere near the point. -/
theorem Upper.eq_or_near (hm : IsCirc m B) (h : Upper R m) (φ : ℝ) :
    cpot 0 m φ = pmax m ∨ ∃ δ > 0, ∀ᵐ t : ℝ, |t| < δ → m (φ + t) = R (φ + t) := by
  by_cases hφ : cpot 0 m φ = pmax m
  · exact Or.inl hφ
  refine Or.inr ?_
  have h1 := (continuous_cpot_zero hm).continuousAt.eventually_ne (x := φ) hφ
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [ae_shift (h.eq_pmax hm) φ, ae_shift h.le φ] with t h3 h4 ht
  refine le_antisymm (not_lt.1 fun h5 => ?_) h4
  exact h2 (y := φ + t) (by rwa [Real.dist_eq, add_sub_cancel_left]) (h3 h5)

/-- The difference of the potentials for two averages `γ₁ < γ₂`. -/
theorem Upper.cpot_sub_le (hm₁ : IsCirc m₁ B₁) (hm₂ : IsCirc m₂ B₂) (h₁ : Upper R m₁)
    (h₂ : Upper R m₂) (hlt : cavg m₁ < cavg m₂) (φ : ℝ) :
    cpot 0 m₁ φ - cpot 0 m₂ φ ≤ pmax m₁ - pmax m₂ := by
  have hd := hm₁.sub hm₂
  obtain ⟨φ₀, h0⟩ := exists_max_periodic (continuous_cpot_zero hd) (cpot_periodic hd 0)
  have h1 := h0 φ
  rw [cpot_sub hm₁ hm₂, cpot_sub hm₁ hm₂] at h1
  refine h1.trans ?_
  rcases h₂.eq_or_near hm₂ φ₀ with h | ⟨δ, hδ, h⟩
  · rw [h]
    linarith [cpot_le_pmax hm₁ φ₀]
  · exfalso
    have := le_cavg_of_near (c := 0) hd hδ h0 (by
      filter_upwards [h, ae_shift h₁.le φ₀] with t h2 h3 ht
      rw [h2 ht]
      linarith)
    rw [cavg_sub (hm₁.intervalIntegrable _ _) (hm₂.intervalIntegrable _ _)] at this
    linarith

/-- **Lemma 1(a).** If `m₂` has the larger average, then almost everywhere where `m₁ > R` the difference `m₂ - m₁` is at least
that of the averages. -/
theorem Upper.add_le (hm₁ : IsCirc m₁ B₁) (hm₂ : IsCirc m₂ B₂) (h₁ : Upper R m₁)
    (h₂ : Upper R m₂) (hlt : cavg m₁ < cavg m₂) :
    ∀ᵐ θ : ℝ, R θ < m₁ θ → m₁ θ + (cavg m₂ - cavg m₁) ≤ m₂ θ := by
  have hd := hm₁.sub hm₂
  filter_upwards [h₁.eq_pmax hm₁, ae_lebPt hd] with θ h3 h4 h5
  have h6 := h4.le_cavg hd fun ψ => by
    rw [cpot_sub hm₁ hm₂, cpot_sub hm₁ hm₂, h3 h5]
    linarith [Upper.cpot_sub_le hm₁ hm₂ h₁ h₂ hlt ψ, cpot_le_pmax hm₂ θ]
  rw [cavg_sub (hm₁.intervalIntegrable _ _) (hm₂.intervalIntegrable _ _)] at h6
  linarith

theorem Upper.mono (hm₁ : IsCirc m₁ B₁) (hm₂ : IsCirc m₂ B₂) (h₁ : Upper R m₁)
    (h₂ : Upper R m₂) (hlt : cavg m₁ < cavg m₂) : ∀ᵐ θ : ℝ, m₁ θ ≤ m₂ θ := by
  filter_upwards [Upper.add_le hm₁ hm₂ h₁ h₂ hlt, h₁.le, h₂.le] with θ h3 h4 h5
  rcases h4.eq_or_lt with h | h
  · rwa [← h]
  · linarith [h3 h]

/-- **Lemma 1(c).** -/
theorem Upper.le_max (hm : IsCirc m B) (h : Upper R m) : ∀ᵐ θ : ℝ, m θ ≤ max (R θ) (cavg m) := by
  filter_upwards [h.isMax, h.le, ae_lebPt hm] with θ h1 h2 h3
  rcases h2.eq_or_lt with h | h
  · rw [← h]
    exact le_max_left _ _
  · exact (h3.le_cavg hm (h1 h)).trans (le_max_right _ _)

/-- A constant that is at least `R` is extremal. -/
theorem Upper.of_const {c : ℝ} (h : ∀ᵐ θ : ℝ, R θ ≤ c) : Upper R fun _ => c :=
  ⟨h, Eventually.of_forall fun θ _ φ => by rw [cpot_const le_rfl, cpot_const le_rfl]⟩

/-- The potential of an extremal function is constant only if the function is. -/
theorem eq_cavg_of_osc (hm : IsCirc m B) (h : osc m = 0) : ∀ᵐ θ : ℝ, m θ = cavg m := by
  have h1 : ∀ φ ψ, cpot 0 m φ ≤ cpot 0 m ψ := fun φ ψ => by
    have := cpot_le_pmax hm φ
    have := pmin_le_cpot hm ψ
    rw [osc] at h
    linarith
  filter_upwards [ae_lebPt hm] with θ h3
  exact le_antisymm (h3.le_cavg hm fun ψ => h1 ψ θ) (h3.cavg_le hm fun ψ => h1 θ ψ)

/-- **Strict monotonicity of the oscillation**, where it is positive. -/
theorem Upper.osc_lt (hm₁ : IsCirc m₁ B₁) (hm₂ : IsCirc m₂ B₂) (h₁ : Upper R m₁)
    (h₂ : Upper R m₂) (hlt : cavg m₁ < cavg m₂) (hpos : 0 < osc m₂) : osc m₂ < osc m₁ := by
  obtain ⟨⟨φ, hφ⟩, -⟩ := isLeast_pmin hm₂
  have h1 := Upper.cpot_sub_le hm₁ hm₂ h₁ h₂ hlt
  have h2 := pmin_le_cpot hm₁ φ
  have h3 := h1 φ
  have hle : osc m₂ ≤ osc m₁ := by
    rw [osc, osc]
    linarith
  refine lt_of_le_of_ne hle fun he => ?_
  have hd := hm₁.sub hm₂
  have h4 : cpot 0 m₁ φ - cpot 0 m₂ φ = pmax m₁ - pmax m₂ := by
    rw [osc, osc] at he
    linarith
  have h5 : cpot 0 m₁ φ ≠ pmax m₁ := fun h => by
    rw [osc] at hpos
    linarith
  have h6 : cpot 0 m₂ φ ≠ pmax m₂ := fun h => by
    rw [osc] at hpos
    linarith
  obtain ⟨δ₁, hδ₁, a1⟩ := (h₁.eq_or_near hm₁ φ).resolve_left h5
  obtain ⟨δ₂, hδ₂, a2⟩ := (h₂.eq_or_near hm₂ φ).resolve_left h6
  have := le_cavg_of_near (c := 0) hd (lt_min hδ₁ hδ₂) (φ := φ) (fun ψ => by
    rw [cpot_sub hm₁ hm₂, cpot_sub hm₁ hm₂, h4]
    exact h1 ψ) (by
    filter_upwards [a1, a2] with t b1 b2 ht
    rw [b1 (ht.trans_le (min_le_left _ _)), b2 (ht.trans_le (min_le_right _ _)), sub_self])
  rw [cavg_sub (hm₁.intervalIntegrable _ _) (hm₂.intervalIntegrable _ _)] at this
  linarith

/-! ## Continuity of the potential in `m` -/

theorem abs_lk_le {s : ℝ} (hs : 0 < s) (t : ℝ) :
    |lk s t| ≤ Real.log (2 * Real.cosh s + 2) + |Real.log (2 * Real.cosh s - 2)| := by
  have h1 := Real.one_lt_cosh.2 hs.ne'
  have h2 := Real.cos_le_one t
  have h3 := Real.neg_one_le_cos t
  have h4 : 0 ≤ Real.log (2 * Real.cosh s + 2) := Real.log_nonneg (by linarith)
  have h5 := Real.log_le_log (by linarith : 0 < 2 * Real.cosh s - 2 * Real.cos t)
    (by linarith : 2 * Real.cosh s - 2 * Real.cos t ≤ 2 * Real.cosh s + 2)
  have h6 := Real.log_le_log (by linarith : 0 < 2 * Real.cosh s - 2)
    (by linarith : 2 * Real.cosh s - 2 ≤ 2 * Real.cosh s - 2 * Real.cos t)
  have h7 := neg_abs_le (Real.log (2 * Real.cosh s - 2))
  have h8 := abs_nonneg (Real.log (2 * Real.cosh s - 2))
  rw [lk, abs_le]
  constructor <;> linarith

/-- The potential is small if the function is bounded and small in the mean. -/
theorem exists_cpot_bound (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℝ → ℝ, IsCirc m B → ∀ φ, |cpot 0 m φ| ≤ ε + C * cavg fun t => |m t| := by
  set s := 2 * ε / (|B| + 1) with hs
  have hs0 : 0 < s := by positivity
  set C := Real.log (2 * Real.cosh s + 2) + |Real.log (2 * Real.cosh s - 2)| with hC
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (abs_lk_le hs0 0)
  refine ⟨C, hC0, fun m hm φ => ?_⟩
  have h1 := abs_cpot_sub_le hm hs0.le φ
  have h2 : |cpot s m φ| ≤ C * cavg fun t => |m t| := by
    have e : (cavg fun t => |m t|) = cavg fun t => |m (φ + t)| :=
      (cavg_shift (f := fun t => |m t|) (fun t => by simp only [hm.periodic t]) φ).symm
    rw [e, ← cavg_const_mul]
    refine (abs_cavg_le _).trans (cavg_mono_ae (cpot_integrable hm s φ _ _).abs
      (((hm.shift φ).intervalIntegrable _ _).abs.const_mul _) (Eventually.of_forall fun t => ?_))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_lk_le hs0 t) (abs_nonneg _)
  have h3 : B * (s / 2) ≤ ε := by
    have : B ≤ |B| + 1 := (le_abs_self B).trans (by linarith)
    calc B * (s / 2) ≤ (|B| + 1) * (s / 2) := by gcongr
      _ = ε := by rw [hs]; field_simp
  have h4 := abs_sub_abs_le_abs_sub (cpot 0 m φ) (cpot s m φ)
  rw [abs_sub_comm] at h4
  linarith

end ExponentialWindow
