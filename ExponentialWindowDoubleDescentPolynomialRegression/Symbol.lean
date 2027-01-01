/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.InvInterpProps
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Toeplitz matrix of the limit (4.1)

For real `m ≥ 1` let `t(l) = sin(π m l)/(π l)` and `t(0) = m`. These are the Fourier coefficients of
the function `N_m`, which is `⌊m⌋ + 1` on a set of measure `m - ⌊m⌋` and `⌊m⌋` on the rest of a period. The
truncated Fourier series `u` of `1/N_m` solves `T u = e_0` up to a small error, and `⟨u, T u⟩` is close to
`v(m)`. The matrix of Section 4 of the written proof has the further factor `ρ(x)/w(x)`, which is left
out here. This replaces the statement `(T⁻¹)_{00} = (w(x)/ρ(x)) v(m)` there.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-- The entries of the Toeplitz matrix. -/
def tz (m : ℝ) (l : ℤ) : ℝ := if l = 0 then m else Real.sin (Real.pi * m * l) / (Real.pi * l)

/-- The Fourier coefficients of `1/N_m`. -/
def ug (m : ℝ) (l : ℤ) : ℝ := if l = 0 then invInterp m else
  (1 / ((⌊m⌋₊ : ℝ) + 1) - 1 / (⌊m⌋₊ : ℝ)) * (Real.sin (Real.pi * m * l) / (Real.pi * l))

theorem tz_neg (m : ℝ) (l : ℤ) : tz m (-l) = tz m l := by
  unfold tz
  simp only [neg_eq_zero]
  split_ifs
  · rfl
  · push_cast
    rw [mul_neg, Real.sin_neg, mul_neg, neg_div_neg_eq]

theorem ug_neg (m : ℝ) (l : ℤ) : ug m (-l) = ug m l := by
  unfold ug
  simp only [neg_eq_zero]
  split_ifs
  · rfl
  · push_cast
    rw [mul_neg, Real.sin_neg, mul_neg, neg_div_neg_eq]

/-- The exponential `exp(2πi l (s - m/2))`. -/
def ee (m : ℝ) (l : ℤ) (s : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (l * (s - m / 2)))

/-- The function `N_m` on a period. -/
def nm (m s : ℝ) : ℝ := if s ≤ m - ⌊m⌋₊ then (⌊m⌋₊ : ℝ) + 1 else ⌊m⌋₊

theorem continuous_ee (m : ℝ) (l : ℤ) : Continuous (ee m l) := by unfold ee; fun_prop

theorem ee_add (m : ℝ) (j k : ℤ) (s : ℝ) : ee m (j + k) s = ee m j s * ee m k s := by
  rw [ee, ee, ee, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem conj_ee (m : ℝ) (l : ℤ) (s : ℝ) : (starRingEnd ℂ) (ee m l s) = ee m (-l) s := by
  rw [ee, ee, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_sub, map_div₀, map_ofNat,
    map_intCast]
  push_cast
  ring

theorem ee_zero (m s : ℝ) : ee m 0 s = 1 := by simp [ee]

theorem integral_ee (m : ℝ) {l : ℤ} (hl : l ≠ 0) (a b : ℝ) :
    ∫ s in a..b, ee m l s = (ee m l b - ee m l a) / (2 * Real.pi * Complex.I * l) := by
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  have hc : (2 * Real.pi * Complex.I * l : ℂ) ≠ 0 := mul_ne_zero Complex.two_pi_I_ne_zero hl'
  have hd : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ => ee m l s / (2 * Real.pi * Complex.I * l)) (ee m l s) s := fun s _ => by
    have h1 : HasDerivAt (fun s : ℝ => 2 * Real.pi * Complex.I * (l * ((s : ℂ) - m / 2)))
        (2 * Real.pi * Complex.I * (l * 1)) s :=
      (((Complex.ofRealCLM.hasDerivAt.sub_const _).const_mul _).const_mul _)
    refine (h1.cexp.div_const _).congr_deriv ?_
    rw [mul_one, mul_div_assoc, div_self hc, mul_one]
    rfl
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_ee m l).intervalIntegrable _ _),
    sub_div]

theorem integral_ee_one (m : ℝ) (l : ℤ) : ∫ s in (0 : ℝ)..1, ee m l s = if l = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    simp [ee_zero]
  · rw [integral_ee m h]
    have : ee m l 1 = ee m l 0 := by
      rw [ee, ee, show (2 * Real.pi * Complex.I * (l * (((1 : ℝ) : ℂ) - m / 2)) : ℂ) =
        2 * Real.pi * Complex.I * (l * (((0 : ℝ) : ℂ) - m / 2)) + l * (2 * Real.pi * Complex.I) by
          push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [this, sub_self, zero_div]

section

variable {m : ℝ} (hm : 1 ≤ m)

include hm

theorem fl_facts : 0 ≤ m - ⌊m⌋₊ ∧ m - ⌊m⌋₊ < 1 ∧ (1 : ℝ) ≤ ⌊m⌋₊ := by
  have h1 := Nat.floor_le (by linarith : 0 ≤ m)
  have h2 := Nat.lt_floor_add_one m
  exact ⟨by linarith, by linarith, by exact_mod_cast Nat.le_floor (by exact_mod_cast hm)⟩

omit hm in
theorem integral_ee_part {l : ℤ} (hl : l ≠ 0) :
    ∫ s in (0 : ℝ)..(m - ⌊m⌋₊), ee m l s =
      ((Real.sin (Real.pi * m * l) / (Real.pi * l) : ℝ) : ℂ) := by
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [integral_ee m hl]
  have h1 : ee m l (m - ⌊m⌋₊) = Complex.exp ((Real.pi * m * l : ℝ) * Complex.I) := by
    rw [ee, show (2 * Real.pi * Complex.I * (l * (((m - ⌊m⌋₊ : ℝ) : ℂ) - m / 2)) : ℂ) =
      (Real.pi * m * l : ℝ) * Complex.I + (-(l * ⌊m⌋₊) : ℤ) * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h2 : ee m l 0 = Complex.exp (-(Real.pi * m * l : ℝ) * Complex.I) := by
    rw [ee]
    congr 1
    push_cast
    ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  push_cast
  field_simp
  ring

theorem integral_step (a b : ℝ) (l : ℤ) :
    (∀ f : ℝ → ℝ, (∀ s ∈ Set.Ioc 0 (m - ⌊m⌋₊), f s = a) → (∀ s ∈ Set.Ioc (m - ⌊m⌋₊) 1, f s = b) →
      ∫ s in (0 : ℝ)..1, (f s : ℂ) * ee m l s = if l = 0 then ((a * (m - ⌊m⌋₊) + b * (1 - (m - ⌊m⌋₊)) :
        ℝ) : ℂ) else (((a - b) * (Real.sin (Real.pi * m * l) / (Real.pi * l)) : ℝ) : ℂ)) := by
  intro f hf1 hf2
  obtain ⟨h0, h1, -⟩ := fl_facts hm
  have hc := continuous_ee m l
  have e1 : ∫ s in (0 : ℝ)..(m - ⌊m⌋₊), (f s : ℂ) * ee m l s =
      ∫ s in (0 : ℝ)..(m - ⌊m⌋₊), (a : ℂ) * ee m l s :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => by
      rw [Set.uIoc_of_le h0] at hs
      rw [hf1 s hs])
  have e2 : ∫ s in (m - ⌊m⌋₊)..1, (f s : ℂ) * ee m l s =
      ∫ s in (m - ⌊m⌋₊)..1, (b : ℂ) * ee m l s :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => by
      rw [Set.uIoc_of_le h1.le] at hs
      rw [hf2 s hs])
  have i1 : IntervalIntegrable (fun s => (f s : ℂ) * ee m l s) volume 0 (m - ⌊m⌋₊) :=
    ((hc.const_mul (a : ℂ)).intervalIntegrable _ _).congr fun s hs => by
      rw [Set.uIoc_of_le h0] at hs
      simp only [hf1 s hs]
  have i2 : IntervalIntegrable (fun s => (f s : ℂ) * ee m l s) volume (m - ⌊m⌋₊) 1 :=
    ((hc.const_mul (b : ℂ)).intervalIntegrable _ _).congr fun s hs => by
      rw [Set.uIoc_of_le h1.le] at hs
      simp only [hf2 s hs]
  have e3 : ∫ s in (m - ⌊m⌋₊)..1, ee m l s =
      (∫ s in (0 : ℝ)..1, ee m l s) - ∫ s in (0 : ℝ)..(m - ⌊m⌋₊), ee m l s := by
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, e1, e2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, e3, integral_ee_one]
  split_ifs with h
  · subst h
    simp only [ee_zero]
    rw [intervalIntegral.integral_const]
    simp
  · rw [integral_ee_part h]
    push_cast
    ring

theorem integral_nm_mul (l : ℤ) : ∫ s in (0 : ℝ)..1, (nm m s : ℂ) * ee m l s = (tz m l : ℂ) := by
  rw [integral_step hm (⌊m⌋₊ + 1) ⌊m⌋₊ l (nm m) (fun s hs => ite_eq_left hs.2)
    (fun s hs => ite_eq_right (not_le.2 hs.1)), tz]
  split_ifs
  · congr 1; ring
  · congr 1; ring

theorem invInterp_natFloor : invInterp m =
    1 / ((⌊m⌋₊ : ℝ) + 1) * (m - ⌊m⌋₊) + 1 / (⌊m⌋₊ : ℝ) * (1 - (m - ⌊m⌋₊)) := by
  have h : ((⌊m⌋ : ℤ) : ℝ) = (⌊m⌋₊ : ℝ) := (natCast_floor_eq_intCast_floor (by linarith)).symm
  rw [invInterp, h]
  ring

theorem integral_inv_nm_mul (l : ℤ) :
    ∫ s in (0 : ℝ)..1, ((1 / nm m s : ℝ) : ℂ) * ee m l s = (ug m l : ℂ) := by
  rw [integral_step hm (1 / (⌊m⌋₊ + 1)) (1 / ⌊m⌋₊) l (fun s => 1 / nm m s)
    (fun s hs => by rw [nm, ite_eq_left hs.2]) (fun s hs => by rw [nm, ite_eq_right (not_le.2 hs.1)]),
    ug]
  split_ifs
  · rw [invInterp_natFloor hm]
  · rfl

omit hm in
theorem measurable_nm : Measurable (nm m) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const

theorem nm_bounds (s : ℝ) : 1 ≤ nm m s ∧ nm m s ≤ m + 1 := by
  obtain ⟨h0, h1, h2⟩ := fl_facts hm
  unfold nm
  split_ifs <;> constructor <;> linarith

/-- Parseval's identity for a bounded measurable function on `(0, 1]`. -/
theorem bessel {h : ℝ → ℂ} (hmeas : AEStronglyMeasurable h (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    {B : ℝ} (hB : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖h s‖ ≤ B) :
    HasSum (fun k : ℤ => ‖∫ s in (0 : ℝ)..1, h s * ee m (-k) s‖ ^ 2) (∫ s in (0 : ℝ)..1, ‖h s‖ ^ 2) := by
  have hL : MemLp h 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    MemLp.of_bound hmeas B ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hB))
  have hS := hasSum_sq_fourierCoeffOn zero_lt_one hL
  simp only [sub_zero, inv_one, one_smul] at hS
  refine hS.congr_fun fun k => ?_
  congr 1
  have e0 : fourierCoeffOn zero_lt_one h k =
      ∫ s in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (-k * s)) * h s := by
    rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    beta_reduce
    rw [fourier_coe_apply, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [e0]
  have e : ∀ s : ℝ, h s * ee m (-k) s = Complex.exp (Real.pi * k * m * Complex.I) *
      (Complex.exp (2 * Real.pi * Complex.I * (-k * s)) * h s) := fun s => by
    have h1 : ee m (-k) s = Complex.exp (Real.pi * k * m * Complex.I) *
        Complex.exp (2 * Real.pi * Complex.I * (-k * s)) := by
      rw [ee, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h1]
    ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul, norm_mul,
    show (Real.pi * k * m * Complex.I : ℂ) = ((Real.pi * k * m : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The approximate solution of `T u = e_0`. -/
theorem exists_symbol {ε : ℝ} (hε : 0 < ε) : ∃ J : Finset ℤ, 0 ∈ J ∧
    (∀ F : Finset ℤ, ∑ k ∈ F, (∑ j ∈ J, ug m j * tz m (j - k) - if k = 0 then 1 else 0) ^ 2 ≤ ε) ∧
    |∑ k ∈ J, ∑ j ∈ J, ug m k * ug m j * tz m (j - k) - invInterp m| ≤ √ε := by
  classical
  have hmm := nm_bounds hm
  set g : ℝ → ℂ := fun s => ((1 / nm m s : ℝ) : ℂ) with hg
  have hgm : Measurable g :=
    Complex.measurable_ofReal.comp ((measurable_const (a := (1 : ℝ))).div measurable_nm)
  have hg1 : ∀ s, ‖g s‖ ≤ 1 := fun s => by
    rw [hg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by have := (hmm s).1; positivity),
      div_le_one (by linarith [(hmm s).1])]
    exact (hmm s).1
  have hsum : HasSum (fun k : ℤ => ug m k ^ 2) (∫ s in (0 : ℝ)..1, ‖g s‖ ^ 2) := by
    refine (bessel hm hgm.aestronglyMeasurable (fun s _ => hg1 s)).congr_fun fun k => ?_
    rw [integral_inv_nm_mul hm, Complex.norm_real, Real.norm_eq_abs, sq_abs, ug_neg]
  have hG1 : ∫ s in (0 : ℝ)..1, ‖g s‖ ^ 2 ≤ 1 := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
      (f := fun s => ‖g s‖ ^ 2) fun s _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_one₀ (norm_nonneg _) (hg1 s)
    rw [sub_zero, abs_one, mul_one] at h1
    exact (Real.le_norm_self _).trans h1
  set G := ∫ s in (0 : ℝ)..1, ‖g s‖ ^ 2 with hGdef
  -- the truncation
  have hη : 0 < ε / (m + 1) ^ 2 := by positivity
  obtain ⟨J₀, hJ₀⟩ := (hsum.eventually_const_lt (sub_lt_self G hη)).exists_forall_of_atTop
  set J := insert 0 J₀ with hJ
  have hJG := hJ₀ J (Finset.subset_insert _ _)
  have h0J : (0 : ℤ) ∈ J := Finset.mem_insert_self _ _
  have hJG1 : ∑ k ∈ J, ug m k ^ 2 ≤ G := sum_le_hasSum J (fun _ _ => sq_nonneg _) hsum
  set U : ℝ → ℂ := fun s => ∑ j ∈ J, (ug m j : ℂ) * ee m j s with hU
  have hUc : Continuous U := continuous_finsetSum _ fun j _ => (continuous_ee m j).const_mul _
  have hUB : ∀ s, ‖U s‖ ≤ ∑ j ∈ J, |ug m j| := fun s => by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ee,
      show (2 * Real.pi * Complex.I * (j * (s - m / 2)) : ℂ) =
        ((2 * Real.pi * (j * (s - m / 2)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hUg : ∀ s, ‖U s - g s‖ ≤ ∑ j ∈ J, |ug m j| + 1 := fun s =>
    (norm_sub_le _ _).trans (add_le_add (hUB s) (hg1 s))
  have hUgm : Measurable fun s => U s - g s := hUc.measurable.sub hgm
  have i0 : ∀ l : ℤ, IntervalIntegrable (ee m l) volume 0 1 := fun l =>
    (continuous_ee m l).intervalIntegrable _ _
  have i1 : ∀ (a : ℝ → ℂ), Measurable a → ∀ B : ℝ, (∀ s, ‖a s‖ ≤ B) → ∀ l : ℤ,
      IntervalIntegrable (fun s => a s * ee m l s) volume 0 1 := fun a ha B hB l => by
    refine (((continuous_ee m l).norm.const_mul B).intervalIntegrable 0 1).mono_fun
      (ha.mul (continuous_ee m l).measurable).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    change ‖a s * ee m l s‖ ≤ ‖B * ‖ee m l s‖‖
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hB s) (norm_nonneg _)).trans (Real.le_norm_self _)
  -- the error in the mean square
  have hE : ∫ s in (0 : ℝ)..1, ‖U s - g s‖ ^ 2 ≤ ε / (m + 1) ^ 2 := by
    have h1 := bessel hm hUgm.aestronglyMeasurable (fun s _ => hUg s)
    have h2 := hsum.sub (hasSum_sum_of_ne_finset_zero (s := J)
      (f := fun k => if k ∈ J then ug m k ^ 2 else 0) fun k hk => ite_eq_right hk)
    have h3 : (fun k : ℤ => ug m k ^ 2 - if k ∈ J then ug m k ^ 2 else 0) =
        fun k : ℤ => ‖∫ s in (0 : ℝ)..1, (U s - g s) * ee m (-k) s‖ ^ 2 := by
      funext k
      have a1 : ∫ s in (0 : ℝ)..1, U s * ee m (-k) s = if k ∈ J then (ug m k : ℂ) else 0 := by
        have a2 : ∀ s, U s * ee m (-k) s = ∑ j ∈ J, (ug m j : ℂ) * ee m (j + -k) s := fun s => by
          rw [hU, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by rw [ee_add]; ring
        simp only [a2]
        rw [intervalIntegral.integral_finsetSum fun j _ => (i0 _).const_mul _]
        have a3 : ∀ j ∈ J, ∫ s in (0 : ℝ)..1, (ug m j : ℂ) * ee m (j + -k) s =
            if k = j then (ug m j : ℂ) else 0 := fun j _ => by
          rw [intervalIntegral.integral_const_mul, integral_ee_one]
          by_cases h : k = j
          · rw [ite_eq_left h, ite_eq_left (by omega), mul_one]
          · rw [ite_eq_right h, ite_eq_right (by omega), mul_zero]
        rw [Finset.sum_congr rfl a3, Finset.sum_ite_eq]
      have a4 : ∫ s in (0 : ℝ)..1, (U s - g s) * ee m (-k) s =
          (if k ∈ J then (ug m k : ℂ) else 0) - ug m k := by
        simp only [sub_mul]
        rw [intervalIntegral.integral_sub (i1 U hUc.measurable _ hUB _) (i1 g hgm _ hg1 _), a1,
          integral_inv_nm_mul hm, ug_neg]
      rw [a4]
      split_ifs
      · simp
      · rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs, sub_zero]
    rw [h3] at h2
    have h4 := h1.unique h2
    rw [h4, Finset.sum_congr rfl fun k hk => ite_eq_left hk]
    linarith
  -- the residual
  have hres : ∀ k : ℤ, ∫ s in (0 : ℝ)..1, ((nm m s : ℂ) * (U s - g s)) * ee m (-k) s =
      ((∑ j ∈ J, ug m j * tz m (j - k) - if k = 0 then 1 else 0 : ℝ) : ℂ) := fun k => by
    have a2 : ∀ s, ((nm m s : ℂ) * (U s - g s)) * ee m (-k) s =
        ∑ j ∈ J, (ug m j : ℂ) * ((nm m s : ℂ) * ee m (j - k) s) - ee m (-k) s := fun s => by
      have h1 : (nm m s : ℂ) * g s = 1 := by
        rw [hg, ← Complex.ofReal_mul, mul_one_div_cancel (by linarith [(hmm s).1]),
          Complex.ofReal_one]
      rw [mul_sub, h1, sub_mul, one_mul, hU, Finset.mul_sum, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [sub_eq_add_neg, ee_add]; ring
    have hnmm : Measurable fun s => (nm m s : ℂ) := Complex.measurable_ofReal.comp measurable_nm
    have hnmB : ∀ s, ‖(nm m s : ℂ)‖ ≤ m + 1 := fun s => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hmm s).1])]
      exact (hmm s).2
    have i2 : ∀ j ∈ J, IntervalIntegrable
        (fun s => (ug m j : ℂ) * ((nm m s : ℂ) * ee m (j - k) s)) volume 0 1 := fun j _ =>
      (i1 _ hnmm _ hnmB _).const_mul _
    simp only [a2]
    rw [intervalIntegral.integral_sub ?_ (i0 _), intervalIntegral.integral_finsetSum i2,
      integral_ee_one]
    · have a3 : ∀ j ∈ J, ∫ s in (0 : ℝ)..1, (ug m j : ℂ) * ((nm m s : ℂ) * ee m (j - k) s) =
          ((ug m j * tz m (j - k) : ℝ) : ℂ) := fun j _ => by
        rw [intervalIntegral.integral_const_mul, integral_nm_mul hm]
        push_cast
        rfl
      rw [Finset.sum_congr rfl a3]
      simp only [neg_eq_zero]
      split_ifs <;> push_cast <;> rfl
    · have := IntervalIntegrable.sum J i2
      refine this.congr fun s _ => ?_
      simp only [Finset.sum_apply]
  have hF : ∀ F : Finset ℤ,
      ∑ k ∈ F, (∑ j ∈ J, ug m j * tz m (j - k) - if k = 0 then 1 else 0) ^ 2 ≤ ε := fun F => by
    set h : ℝ → ℂ := fun s => (nm m s : ℂ) * (U s - g s) with hh
    have hhm : Measurable h := (Complex.measurable_ofReal.comp measurable_nm).mul hUgm
    have hhn : ∀ s, ‖h s‖ ≤ (m + 1) * ‖U s - g s‖ := fun s => by
      rw [hh, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hmm s).1])]
      exact mul_le_mul_of_nonneg_right (hmm s).2 (norm_nonneg _)
    have h1 := bessel hm hhm.aestronglyMeasurable (B := (m + 1) * (∑ j ∈ J, |ug m j| + 1))
      fun s _ => (hhn s).trans (mul_le_mul_of_nonneg_left (hUg s) (by linarith))
    have h2 := sum_le_hasSum F (fun _ _ => sq_nonneg _) h1
    have h3 : ∀ k ∈ F, ‖∫ s in (0 : ℝ)..1, h s * ee m (-k) s‖ ^ 2 =
        (∑ j ∈ J, ug m j * tz m (j - k) - if k = 0 then 1 else 0) ^ 2 := fun k _ => by
      rw [hres, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_congr rfl h3] at h2
    refine h2.trans ?_
    have h4 : ∀ {a : ℝ → ℂ}, Measurable a → ∀ B : ℝ, (∀ s, ‖a s‖ ≤ B) →
        IntervalIntegrable (fun s => ‖a s‖ ^ 2) volume 0 1 := fun {a} ha B hB => by
      refine (intervalIntegrable_const (c := B ^ 2)).mono_fun
        (ha.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
      change ‖‖a s‖ ^ 2‖ ≤ ‖B ^ 2‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB s) 2
    have h5 := intervalIntegral.integral_mono_on zero_le_one
      (h4 hhm _ fun s => (hhn s).trans (mul_le_mul_of_nonneg_left (hUg s) (by linarith)))
      ((h4 hUgm _ hUg).const_mul ((m + 1) ^ 2)) fun s _ => by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hhn s) 2
    rw [intervalIntegral.integral_const_mul] at h5
    refine h5.trans ((mul_le_mul_of_nonneg_left hE (by positivity)).trans (le_of_eq ?_))
    field_simp
  refine ⟨J, h0J, hF, ?_⟩
  set d : ℤ → ℝ := fun k => ∑ j ∈ J, ug m j * tz m (j - k) - if k = 0 then 1 else 0 with hd
  have h1 : ∑ k ∈ J, ∑ j ∈ J, ug m k * ug m j * tz m (j - k) - invInterp m = ∑ k ∈ J, ug m k * d k := by
    have h2 : ∀ k ∈ J, ug m k * d k =
        ∑ j ∈ J, ug m k * ug m j * tz m (j - k) - if k = 0 then ug m k else 0 := fun k _ => by
      rw [hd, mul_sub, Finset.mul_sum, mul_ite, mul_one, mul_zero]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left h0J, ug,
      ite_eq_left rfl]
  rw [h1]
  refine Real.abs_le_sqrt ?_
  calc (∑ k ∈ J, ug m k * d k) ^ 2 ≤ (∑ k ∈ J, ug m k ^ 2) * ∑ k ∈ J, d k ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ 1 * ε := mul_le_mul (hJG1.trans hG1) (hF J) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        zero_le_one
    _ = ε := one_mul _

end

end ExponentialWindow
