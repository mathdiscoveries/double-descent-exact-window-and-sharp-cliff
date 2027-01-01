/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.ExplicitRate

/-!
# The explicit rate below `γ = 1`, and the proof of part (3)

Let `r` have one peak, as in part (3), and let `c₀ > γ₊`. For `γ < 1` the density `ρ* = (c₀ η - ρ)/(c₀ - 1)` is turned by a
quarter of the circle. The ratio becomes `r̂(x) = (c₀ - r(√(1 - x²)))/(c₀ - 1)`, which again has one peak, at `0`. Its function
`G` is `(c₀ - H(b))/(c₀ - 1)` at `√(1 - b²)`. So the second formula of part (3) follows from the first.
This replaces formula (2.3) of the written proof.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

variable {r : ℝ → ℝ}

/-! ## A turn of the circle -/

theorem Upper.shift {R m : ℝ → ℝ} (h : Upper R m) (c : ℝ) :
    Upper (fun θ => R (c + θ)) fun θ => m (c + θ) := by
  constructor
  · exact ae_shift h.le c
  · filter_upwards [ae_shift h.isMax c] with θ h1 h2 φ
    rw [cpot_shift, cpot_shift]
    exact h1 h2 _

theorem osc_shift (m : ℝ → ℝ) (c : ℝ) : osc (fun θ => m (c + θ)) = osc m := by
  have h1 : Set.range (cpot 0 fun θ => m (c + θ)) = Set.range (cpot 0 m) := by
    ext v
    constructor
    · rintro ⟨φ, rfl⟩
      exact ⟨c + φ, (cpot_shift 0 c φ).symm⟩
    · rintro ⟨φ, rfl⟩
      exact ⟨φ - c, by rw [cpot_shift, add_sub_cancel]⟩
  rw [osc, osc, pmax, pmax, pmin, pmin, h1]

/-- Two design densities whose ratios differ by a turn of the circle have the same rate at every `γ ≥ 1`. -/
theorem rate_eq_of_turn {r₁ r₂ : ℝ → ℝ} (h₁ : IsDesign r₁) (h₂ : IsDesign r₂) {c : ℝ}
    (h : ∀ θ, circRatio r₁ θ = circRatio r₂ (c + θ)) {γ : ℝ} (hγ : 1 ≤ γ) :
    rate r₁ γ = rate r₂ γ := by
  have h0 : 0 < γ := by linarith
  have h3 := Upper.unique h₁.isCirc (isCirc_dens h₁ h0) ((isCirc_dens h₂ h0).shift c)
    (dens_upper h₁ hγ) (((dens_upper h₂ hγ).shift c).congr
      (Eventually.of_forall fun θ => (h θ).symm) (Eventually.of_forall fun _ => rfl))
    (by rw [cavg_dens h₁ h0, cavg_shift (isCirc_dens h₂ h0).periodic, cavg_dens h₂ h0])
  rw [rate_eq h₁ h0, rate_eq h₂ h0, osc_congr h3, osc_shift]

/-! ## The turned dual ratio -/

/-- `r̂(x) = (c₀ - r(√(1 - x²)))/(c₀ - 1)`. -/
def turnRatio (c₀ : ℝ) (r : ℝ → ℝ) (x : ℝ) : ℝ := (c₀ - r √(1 - x ^ 2)) / (c₀ - 1)

theorem sqrt_mem (x : ℝ) : √(1 - x ^ 2) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 (by nlinarith [sq_nonneg x])⟩

theorem circRatio_turn (hp : IsPeaked r) (c₀ θ : ℝ) :
    circRatio (turnRatio c₀ r) θ = circRatio (dualRatio c₀ r) (-(Real.pi / 2) + θ) := by
  rw [circRatio, turnRatio, circRatio, dualRatio, ← Real.sin_sq, Real.sqrt_sq_eq_abs,
    neg_add_eq_sub, Real.cos_sub_pi_div_two, hp.abs ⟨Real.neg_one_le_sin θ, Real.sin_le_one θ⟩]

theorem isDesign_turnRatio (hr : IsDesign r) (hp : IsPeaked r) {c₀ : ℝ} (hc : ratioMax r < c₀) :
    IsDesign (turnRatio c₀ r) := by
  have h1 : 1 < c₀ := (ratio_bounds r hr).2.2.2.2.1.trans_lt hc
  have h2 : 0 < c₀ - 1 := by linarith
  have hd := isDesign_dualRatio hr hc
  refine ⟨?_, fun x _ => ?_, ?_⟩
  · refine (continuousOn_const.sub ?_).div_const _
    exact (hr.continuousOn.comp_continuous (f := fun x : ℝ => √(1 - x ^ 2)) (by fun_prop)
      fun x => Icc_zero_one_sub (sqrt_mem x)).continuousOn
  · exact div_pos (by linarith [hr.le_ratioMax (Icc_zero_one_sub (sqrt_mem x))]) h2
  · rw [integral_eq_cavg, cavg_congr_ae (ang_rho _), ← hd.cavg_circRatio,
      ← cavg_shift hd.isCirc.periodic (-(Real.pi / 2))]
    exact cavg_congr_ae (Eventually.of_forall fun θ => circRatio_turn hp c₀ θ)

theorem isPeaked_turnRatio (hr : IsDesign r) (hp : IsPeaked r) {c₀ : ℝ} (hc : 1 < c₀) :
    IsPeaked (turnRatio c₀ r) := by
  have h2 : 0 < c₀ - 1 := by linarith
  refine ⟨fun x _ => by rw [turnRatio, turnRatio, neg_sq], fun x hx y hy hxy => ?_, 1,
    ⟨by norm_num, le_rfl⟩, ?_⟩
  · rw [turnRatio, turnRatio]
    refine div_le_div_of_nonneg_right (sub_le_sub_left ?_ _) h2.le
    refine hp.antitoneOn (sqrt_mem y) (sqrt_mem x) (Real.sqrt_le_sqrt ?_)
    nlinarith [hx.1]
  · have h3 := hp.lt_one_lt hr
    rw [turnRatio, turnRatio, one_pow, sub_self, Real.sqrt_zero, zero_pow two_ne_zero, sub_zero,
      Real.sqrt_one]
    intro h
    rw [div_left_inj' h2.ne'] at h
    linarith

theorem innerMean_turnRatio (hr : IsDesign r) {c₀ : ℝ} (hc : 1 < c₀) {b : ℝ}
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    innerMean (turnRatio c₀ r) √(1 - b ^ 2) = (c₀ - outerMean r b) / (c₀ - 1) := by
  have hpi := Real.pi_pos
  have h2 : 0 < c₀ - 1 := by linarith
  have hb2 : 0 ≤ 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
  have hc1 : Continuous fun s => clampRatio r √(b ^ 2 + (1 - b ^ 2) * Real.sin s ^ 2) :=
    (continuous_clampRatio hr.continuousOn).comp (by fun_prop)
  have hmem : ∀ s, √(b ^ 2 + (1 - b ^ 2) * Real.sin s ^ 2) ∈ Set.Icc (-1 : ℝ) 1 := fun s =>
    ⟨by linarith [Real.sqrt_nonneg (b ^ 2 + (1 - b ^ 2) * Real.sin s ^ 2)],
      Real.sqrt_le_one.2 (by nlinarith [Real.sin_sq_le_one s])⟩
  have h3 := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi / 2)
    (fun s => clampRatio r √(b ^ 2 + (1 - b ^ 2) * Real.sin s ^ 2)) (Real.pi / 2)
  rw [sub_zero, sub_self] at h3
  have h4 : ∀ s, turnRatio c₀ r (√(1 - b ^ 2) * Real.sin s) =
      (c₀ - 1)⁻¹ * (c₀ - clampRatio r √(b ^ 2 + (1 - b ^ 2) * Real.sin (Real.pi / 2 - s) ^ 2)) :=
    fun s => by
      rw [clampRatio_eq (hmem _), turnRatio, mul_pow, Real.sq_sqrt hb2, Real.sin_pi_div_two_sub,
        Real.cos_sq', show b ^ 2 + (1 - b ^ 2) * (1 - Real.sin s ^ 2) =
          1 - (1 - b ^ 2) * Real.sin s ^ 2 by ring]
      ring
  have hc2 : Continuous fun s =>
      clampRatio r √(b ^ 2 + (1 - b ^ 2) * Real.sin (Real.pi / 2 - s) ^ 2) :=
    hc1.comp (g := fun s => clampRatio r √(b ^ 2 + (1 - b ^ 2) * Real.sin s ^ 2))
      (f := fun s => Real.pi / 2 - s) (by fun_prop)
  rw [innerMean, outerMean]
  simp only [h4]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
    (hc2.intervalIntegrable _ _), h3, intervalIntegral.integral_const]
  simp only [clampRatio_eq (hmem _), sub_zero, smul_eq_mul]
  field_simp

theorem artanh_sqrt {b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    Real.artanh √(1 - b ^ 2) = Real.arcosh (1 / b) := by
  have h1 : 1 ≤ 1 / b := (one_le_div hb.1).2 hb.2.le
  have h2 : Real.tanh (Real.arcosh (1 / b)) = √(1 - b ^ 2) := by
    rw [Real.tanh_arcosh h1]
    have h3 : (1 / b) ^ 2 - 1 = (1 - b ^ 2) / b ^ 2 := by
      have := hb.1.ne'
      field_simp
    rw [h3, Real.sqrt_div' _ (sq_nonneg b), Real.sqrt_sq hb.1.le]
    have := hb.1.ne'
    field_simp
  rw [← h2, Real.artanh_tanh]

theorem sqrt_one_sub_mem {b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1) : √(1 - b ^ 2) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.sqrt_pos.2 (by nlinarith [hb.1, hb.2]),
    (Real.sqrt_lt' one_pos).2 (by nlinarith [pow_pos hb.1 2])⟩

theorem sqrt_sqrt_one_sub {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) : √(1 - √(1 - b ^ 2) ^ 2) = b := by
  rw [Real.sq_sqrt (by nlinarith [hb.1, hb.2]), sub_sub_cancel, Real.sqrt_sq hb.1]

/-- `b(s)` solves `H(b(s)) = s` for `r(1) < s < 1`. -/
def IsOuterInv (r b : ℝ → ℝ) : Prop :=
  ∀ s ∈ Set.Ioo (r 1) 1, b s ∈ Set.Ioo (0 : ℝ) 1 ∧ outerMean r (b s) = s

section

variable (hr : IsDesign r) (hp : IsPeaked r)
include hr hp

theorem exists_outerMean {γ : ℝ} (hγ : γ ∈ Set.Ioo (r 1) 1) :
    ∃! b : ℝ, b ∈ Set.Ioo (0 : ℝ) 1 ∧ outerMean r b = γ := by
  set c₀ := ratioMax r + 1 with hc₀
  have hc : ratioMax r < c₀ := lt_add_one _
  have h1 : 1 < c₀ := (ratio_bounds r hr).2.2.2.2.1.trans_lt hc
  have h2 : 0 < c₀ - 1 := by linarith
  have hd := isDesign_turnRatio hr hp hc
  have hq := isPeaked_turnRatio hr hp h1
  have h0 : turnRatio c₀ r 0 = (c₀ - r 1) / (c₀ - 1) := by
    rw [turnRatio, zero_pow two_ne_zero, sub_zero, Real.sqrt_one]
  have hγ' : (c₀ - γ) / (c₀ - 1) ∈ Set.Ioo 1 (turnRatio c₀ r 0) := by
    rw [h0]
    exact ⟨(one_lt_div h2).2 (by linarith [hγ.2]),
      div_lt_div_of_pos_right (by linarith [hγ.1]) h2⟩
  have hinj : ∀ y : ℝ, (c₀ - y) / (c₀ - 1) = (c₀ - γ) / (c₀ - 1) → y = γ := fun y h => by
    rw [div_left_inj' h2.ne'] at h
    linarith
  obtain ⟨a, ⟨ha, h3⟩, h4⟩ := exists_innerMean hd hq hγ'
  have hab := sqrt_sqrt_one_sub (Set.Ioo_subset_Icc_self ha)
  refine ⟨√(1 - a ^ 2), ⟨sqrt_one_sub_mem ha, hinj _ ?_⟩, fun b ⟨hb, h5⟩ => ?_⟩
  · rw [← innerMean_turnRatio hr h1 (Set.Ioo_subset_Icc_self (sqrt_one_sub_mem ha)), hab, h3]
  · have := h4 √(1 - b ^ 2) ⟨sqrt_one_sub_mem hb, by
      rw [innerMean_turnRatio hr h1 (Set.Ioo_subset_Icc_self hb), h5]⟩
    rw [← this, sqrt_sqrt_one_sub (Set.Ioo_subset_Icc_self hb)]

/-- **The second formula of part (3).** -/
theorem rate_outer {b : ℝ → ℝ} (hb : IsOuterInv r b) {γ : ℝ} (hγ : γ ∈ Set.Ioo (r 1) 1) :
    IntervalIntegrable (fun s => Real.arcosh (1 / b s)) volume (r 1) γ ∧
      rate r γ = 2 * ∫ s in r 1..γ, Real.arcosh (1 / b s) := by
  set c₀ := ratioMax r + 1 with hc₀
  have hc : ratioMax r < c₀ := lt_add_one _
  have h1 : 1 < c₀ := (ratio_bounds r hr).2.2.2.2.1.trans_lt hc
  have h2 : 0 < c₀ - 1 := by linarith
  have hd := isDesign_turnRatio hr hp hc
  have hq := isPeaked_turnRatio hr hp h1
  have h0 : turnRatio c₀ r 0 = (c₀ - r 1) / (c₀ - 1) := by
    rw [turnRatio, zero_pow two_ne_zero, sub_zero, Real.sqrt_one]
  have hr1 : 0 ≤ r 1 := hr.nonneg ⟨by norm_num, le_rfl⟩
  have hγ0 : 0 < γ := hr1.trans_lt hγ.1
  have hγ' : (c₀ - γ) / (c₀ - 1) ∈ Set.Ioo 1 (turnRatio c₀ r 0) := by
    rw [h0]
    exact ⟨(one_lt_div h2).2 (by linarith [hγ.2]),
      div_lt_div_of_pos_right (by linarith [hγ.1]) h2⟩
  set a : ℝ → ℝ := fun s => √(1 - b (c₀ - (c₀ - 1) * s) ^ 2) with ha
  have hmem : ∀ s ∈ Set.Ioo 1 (turnRatio c₀ r 0), c₀ - (c₀ - 1) * s ∈ Set.Ioo (r 1) 1 := fun s hs => by
    rw [h0] at hs
    have h3 := (lt_div_iff₀ h2).1 hs.2
    constructor <;> nlinarith [hs.1]
  have hai : IsInnerInv (turnRatio c₀ r) a := fun s hs => by
    obtain ⟨h3, h4⟩ := hb _ (hmem s hs)
    refine ⟨sqrt_one_sub_mem h3, ?_⟩
    rw [innerMean_turnRatio hr h1 (Set.Ioo_subset_Icc_self h3), h4]
    field_simp
    ring
  obtain ⟨h3, h4⟩ := rate_inner hd hq hai hγ'
  set F : ℝ → ℝ := fun u => Real.arcosh (1 / b u) with hF
  have h5 : ∀ s ∈ Set.Ioo 1 (turnRatio c₀ r 0), Real.artanh (a s) = F (c₀ - (c₀ - 1) * s) :=
    fun s hs => artanh_sqrt (hb _ (hmem s hs)).1
  have e1 : c₀ - (c₀ - 1) * ((c₀ - γ) / (c₀ - 1)) = γ := by
    field_simp
    ring
  have e2 : c₀ - (c₀ - 1) * turnRatio c₀ r 0 = r 1 := by
    rw [h0]
    field_simp
    ring
  have h6 : IntervalIntegrable (fun s => F (c₀ - (c₀ - 1) * s)) volume ((c₀ - γ) / (c₀ - 1))
      (turnRatio c₀ r 0) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hγ'.2.le] at h3 ⊢
    exact h3.congr_fun (fun s hs => h5 s ⟨hγ'.1.trans hs.1, hs.2⟩) measurableSet_Ioo
  have h7 : ∫ s in (c₀ - γ) / (c₀ - 1)..turnRatio c₀ r 0, Real.artanh (a s) =
      (c₀ - 1)⁻¹ * ∫ s in r 1..γ, F s := by
    have h8 : ∫ s in (c₀ - γ) / (c₀ - 1)..turnRatio c₀ r 0, Real.artanh (a s) =
        ∫ s in (c₀ - γ) / (c₀ - 1)..turnRatio c₀ r 0, F (c₀ - (c₀ - 1) * s) := by
      rw [intervalIntegral.integral_of_le hγ'.2.le, intervalIntegral.integral_of_le hγ'.2.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs => h5 s ⟨hγ'.1.trans hs.1, hs.2⟩
    rw [h8, intervalIntegral.integral_comp_sub_mul F h2.ne', e1, e2, smul_eq_mul]
  constructor
  · have h8 := (h6.comp_mul_left (c := (c₀ - 1)⁻¹)).symm
    have h9 := h8.comp_sub_left c₀
    have e3 : c₀ - turnRatio c₀ r 0 / (c₀ - 1)⁻¹ = r 1 := by
      rw [div_inv_eq_mul, mul_comm]
      exact e2
    have e4 : c₀ - (c₀ - γ) / (c₀ - 1) / (c₀ - 1)⁻¹ = γ := by
      rw [div_inv_eq_mul, mul_comm]
      exact e1
    rw [e3, e4] at h9
    refine h9.congr fun u _ => ?_
    congr 1
    field_simp
    ring
  · have hcγ : γ < c₀ := by linarith [hγ.2]
    have h8 := ((rate_duality r hr c₀ hc).2.2 γ hγ0 hcγ).1
    rw [h8, ← rate_eq_of_turn hd (isDesign_dualRatio hr hc) (circRatio_turn hp c₀) hγ'.1.le, h4, h7]
    field_simp

end

/-- **Part (3), the explicit rate.** Let `ρ = r η` be a design density with `r` even, nonincreasing
on `[0, 1]` and not constant. Then `γ₊ = r(0)` and `γ₋ = r(1)`. For `1 < γ < γ₊` there is exactly
one `a ∈ (0, 1)` with `G(a) = γ`, and for `γ₋ < γ < 1` exactly one `b ∈ (0, 1)` with `H(b) = γ`. If
`a(s)` and `b(s)` denote these solutions for the value `s`, then

* `Λ(γ) = 2 ∫_γ^{γ₊} artanh(a(s)) ds` for `1 < γ < γ₊`,
* `Λ(γ) = 2 ∫_{γ₋}^γ arcosh(1/b(s)) ds` for `γ₋ < γ < 1`,

and both integrands are integrable. -/
theorem explicit_rate (r : ℝ → ℝ) (hr : IsDesign r) (hp : IsPeaked r) :
    ratioMax r = r 0 ∧ ratioMin r = r 1 ∧
      (∀ γ ∈ Set.Ioo 1 (ratioMax r), ∃! a : ℝ, a ∈ Set.Ioo (0 : ℝ) 1 ∧ innerMean r a = γ) ∧
      (∀ γ ∈ Set.Ioo (ratioMin r) 1, ∃! b : ℝ, b ∈ Set.Ioo (0 : ℝ) 1 ∧ outerMean r b = γ) ∧
      (∀ a : ℝ → ℝ,
        (∀ s ∈ Set.Ioo 1 (ratioMax r), a s ∈ Set.Ioo (0 : ℝ) 1 ∧ innerMean r (a s) = s) →
        ∀ γ ∈ Set.Ioo 1 (ratioMax r),
          IntervalIntegrable (fun s => Real.artanh (a s)) volume γ (ratioMax r) ∧
            rate r γ = 2 * ∫ s in γ..ratioMax r, Real.artanh (a s)) ∧
      ∀ b : ℝ → ℝ,
        (∀ s ∈ Set.Ioo (ratioMin r) 1, b s ∈ Set.Ioo (0 : ℝ) 1 ∧ outerMean r (b s) = s) →
        ∀ γ ∈ Set.Ioo (ratioMin r) 1,
          IntervalIntegrable (fun s => Real.arcosh (1 / b s)) volume (ratioMin r) γ ∧
            rate r γ = 2 * ∫ s in ratioMin r..γ, Real.arcosh (1 / b s) := by
  have h1 := hp.ratioMax_eq hr
  have h2 := hp.ratioMin_eq hr
  rw [h1, h2]
  exact ⟨rfl, rfl, fun γ hγ => exists_innerMean hr hp hγ, fun γ hγ => exists_outerMean hr hp hγ,
    fun a ha γ hγ => rate_inner hr hp ha hγ, fun b hb γ hγ => rate_outer hr hp hb hγ⟩

end ExponentialWindow
