/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.LowerSeq
public import ExponentialWindowDoubleDescentPolynomialRegression.VarianceUpperEnd
public import ExponentialWindowDoubleDescentPolynomialRegression.VarianceAboveWindow

/-!
# The sharp place of the cliff

The written section 6.6, in the setting of `sharp_cliff`. If `T_n ≤ T'` for all large `n`, with `0 < T' < C_*`, the exponential term is
at most `n^{-1+o(1)} n^{(T'/C_*)^{1+1/q}} → 0`, and the variance tends to `V₊`; if `T_n → T ≥ C_*`, this term gives the
exponent. For `T_n → ∞` the uniform bound of part (6a) suffices.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

/-- A small `ζ` for the scales. -/
theorem exists_zeta {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) : ∃ ζ : ℝ, 0 < ζ ∧ 4 * ζ ≤ 1 / (q + 1) ∧ 1 / (q + 1) + ζ < 1 ∧ (2 * q + 7) * ζ < 1 - 1 / (q + 1) ∧
    (38 * q + 100) * ζ ≤ ε := by
  have he0 : 0 < 1 / (q + 1) := by positivity
  have he1 : 1 / (q + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  set M := min (1 / (q + 1)) (min (1 - 1 / (q + 1)) ε) with hM
  have hM0 : 0 < M := lt_min he0 (lt_min (by linarith) hε)
  have h1 : M ≤ 1 / (q + 1) := min_le_left _ _
  have h2 : M ≤ 1 - 1 / (q + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : M ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  have hζ : 0 < M / (38 * q + 100) := by positivity
  have h4 : (38 * q + 100) * (M / (38 * q + 100)) = M := by field_simp
  set ζ := M / (38 * q + 100)
  have h5 := mul_pos hq hζ
  exact ⟨ζ, hζ, by linarith, by linarith, by linarith, by linarith⟩

/-- `log n` is large. -/
theorem eventually_le_log (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ Real.log n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c

/-- The scale of the cliff is small against `n`. -/
theorem tendsto_cliffScale_div {q : ℝ} (hq : 0 < q) : Tendsto (fun n : ℕ => cliffScale q n / n) atTop (𝓝 0) := by
  have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).mul (((isLittleO_log_rpow_rpow_atTop (q / (q + 1)) (show 0 < 1 - 1 / (q + 1) by
    rw [sub_pos, div_lt_one (by linarith)]; linarith)).tendsto_div_nhds_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp, cliffScale]
  rw [Real.rpow_sub hn0, Real.rpow_one]; field_simp

/-- The scale of the cliff is large. -/
theorem tendsto_cliffScale {q : ℝ} (hq : 0 < q) : Tendsto (fun n : ℕ => cliffScale q n) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop (show 0 < 1 / (q + 1) by positivity)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 3] with n hn using rpow_le_cliffScale hq hn

/-- The whole numbers `⌊c n - C W_n⌋` on the scale of the cliff. -/
theorem cliff_floor_facts {q c : ℝ} (hq : 0 < q) (hc : 1 < c) (C : ℝ) :
    (∀ᶠ n : ℕ in atTop, n ≤ ⌊c * n - C * cliffScale q n⌋₊) ∧
      Tendsto (fun n : ℕ => (⌊c * n - C * cliffScale q n⌋₊ : ℝ) / n) atTop (𝓝 c) ∧
      Tendsto (fun n : ℕ => (c * n - ⌊c * n - C * cliffScale q n⌋₊) / cliffScale q n) atTop (𝓝 C) := by
  have h1 : Tendsto (fun n : ℕ => c - C * (cliffScale q n / n)) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.sub ((tendsto_cliffScale_div hq).const_mul C)
  have h2 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ c * n - C * cliffScale q n := by
    filter_upwards [h1.eventually_const_le hc, eventually_ge_atTop 1] with n h hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have := mul_le_mul_of_nonneg_left h hn0.le
    have e : n * (c - C * (cliffScale q n / n)) = c * n - C * cliffScale q n := by field_simp
    linarith
  have h3 : ∀ᶠ n : ℕ in atTop, (⌊c * n - C * cliffScale q n⌋₊ : ℝ) ≤ c * n - C * cliffScale q n ∧ c * n - C * cliffScale q n < ⌊c * n - C * cliffScale q n⌋₊ + 1 := by
    filter_upwards [h2] with n h
    exact ⟨Nat.floor_le ((Nat.cast_nonneg n).trans h), Nat.lt_floor_add_one _⟩
  refine ⟨h2.mono fun n h => Nat.le_floor h, ?_, ?_⟩
  · have h4 : Tendsto (fun n : ℕ => c - C * (cliffScale q n / n) - 1 / (n : ℝ)) atTop (𝓝 c) := by
      simpa using h1.sub tendsto_one_div_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h4 h1 ?_ ?_
    · filter_upwards [h3, eventually_ge_atTop 1] with n h hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [le_div_iff₀ hn0]
      have e : (c - C * (cliffScale q n / n) - 1 / (n : ℝ)) * n = c * n - C * cliffScale q n - 1 := by field_simp
      rw [e]; linarith [h.2]
    · filter_upwards [h3, eventually_ge_atTop 1] with n h hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_le_iff₀ hn0]
      have e : (c - C * (cliffScale q n / n)) * n = c * n - C * cliffScale q n := by field_simp
      rw [e]; exact h.1
  · have h4 : Tendsto (fun n : ℕ => C + (cliffScale q n)⁻¹) atTop (𝓝 C) := by
      simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp (tendsto_cliffScale hq))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 ?_ ?_
    · filter_upwards [h3, eventually_ge_atTop 2] with n h hn
      rw [le_div_iff₀ (cliffScale_pos q hn)]; linarith [h.1]
    · filter_upwards [h3, eventually_ge_atTop 2] with n h hn
      have hW := cliffScale_pos q hn
      rw [div_le_iff₀ hW, add_mul, inv_mul_cancel₀ hW.ne']; linarith [h.2]

variable {r : ℝ → ℝ} {q κ : ℝ} (hr : IsDesign r) (hp : IsPeaked r) (hq : 0 < q) (hκ : 0 < κ) (hk : HasPowerPeak r q κ)
  {closed : Bool} {x : ∀ n : ℕ, Fin n → ℝ} (hx : ∀ n, 2 ≤ n → IsNodes r closed n (x n))
  {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) {φ : ℕ → ℝ[X]} (hφ : IsOrthonormal (jacobi α β) φ)
  {p : ℕ → ℕ} (hnp : ∀ᶠ n : ℕ in atTop, n ≤ p n) (hpl : Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 (ratioMax r)))

omit hr hp hq hκ hk hx hα hβ hφ hnp hpl in
/-- Facts from `T_n → T > 0`. -/
theorem scaled_facts {c T : ℝ} (hT0 : 0 < T) (hT : Tendsto (fun n : ℕ => (c * n - p n) / cliffScale q n) atTop (𝓝 T)) :
    (∀ᶠ n : ℕ in atTop, (p n : ℝ) < c * n) ∧ (∀ᶠ n : ℕ in atTop, c * n - p n ≤ (T + 1) * cliffScale q n) ∧
      ∀ᶠ n : ℕ in atTop, T / 2 * cliffScale q n ≤ c * n - p n := by
  have h2 : ∀ᶠ n : ℕ in atTop, T / 2 * cliffScale q n ≤ c * n - p n := by
    filter_upwards [hT.eventually_const_le (show T / 2 < T by linarith), eventually_ge_atTop 2] with n h hn
    rwa [le_div_iff₀ (cliffScale_pos q hn)] at h
  refine ⟨?_, ?_, h2⟩
  · filter_upwards [h2, eventually_ge_atTop 2] with n h hn
    have := mul_pos (half_pos hT0) (cliffScale_pos q hn)
    linarith
  · filter_upwards [hT.eventually_le_const (show T < T + 1 by linarith), eventually_ge_atTop 2] with n h hn
    rwa [div_le_iff₀ (cliffScale_pos q hn)] at h

include hr hp hq hκ hk hx hα hβ hφ hnp hpl

/-- The upper bound before the cliff. -/
theorem variance_le_before {T : ℝ} (hT0 : 0 < T) (hTC : T < cliffConst q κ)
    (hT : Tendsto (fun n : ℕ => (ratioMax r * n - p n) / cliffScale q n) atTop (𝓝 T)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, variance φ (x n) (p n) ≤ varLimit r (jacobi α β) (ratioMax r) + ε := by
  obtain ⟨hlt, hT1, -⟩ := scaled_facts hT0 hT
  have hC := cliffConst_pos hq hκ
  have he0 : 0 < 1 / (q + 1) := by positivity
  have hrate := tendsto_rate_log hr hp hq hκ hk hpl hlt hT
  set τ := (T / cliffConst q κ) ^ (1 + 1 / q) with hτ
  have hτ1 : τ < 1 := Real.rpow_lt_one (by positivity) ((div_lt_one hC).2 hTC) (by positivity)
  obtain ⟨ζ, hζ, hζ1, hζ2, -, hζ4⟩ := exists_zeta (ε := min (1 / (q + 1)) ((1 - τ) / 2) / 2) hq (by
    have : 0 < min (1 / (q + 1)) ((1 - τ) / 2) := lt_min he0 (by linarith)
    positivity)
  have hz1 : (16 * q + 35) * ζ ≤ 1 / (q + 1) / 2 := by
    have := min_le_left (1 / (q + 1)) ((1 - τ) / 2)
    nlinarith [mul_pos hq hζ]
  have hz2 : (16 * q + 35) * ζ ≤ (1 - τ) / 4 := by
    have := min_le_right (1 / (q + 1)) ((1 - τ) / 2)
    nlinarith [mul_pos hq hζ]
  have hmax := hp.ratioMax_eq hr
  have hpl' := hpl
  have hlt' := hlt
  have hT1' := hT1
  rw [hmax] at hpl' hlt' hT1'
  obtain ⟨C, hC0, H⟩ := exists_variance_central hr hp hq hκ hk hx hα hβ hφ hpl' hlt' hT1' hnp hζ hζ1 hζ2 (half_pos hε)
  filter_upwards [H, hrate.eventually_le_const (show τ < (1 + τ) / 2 by linarith), eventually_neg_pow_le (show 0 < 1 / (q + 1) / 2 by positivity) (show 0 < ε / (4 * C) by positivity),
    eventually_neg_pow_le (show 0 < (1 - τ) / 4 by linarith) (show 0 < ε / (4 * C) by positivity), eventually_ge_atTop 2] with n h1 h2 h3 h4 hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hL := Real.log_pos hn1
  rw [div_le_iff₀ hL] at h2
  have h5 : Real.exp (n * rate r ((p n : ℝ) / n)) ≤ (n : ℝ) ^ ((1 + τ) / 2) := by
    rw [Real.rpow_def_of_pos hn0, mul_comm (Real.log n)]; exact Real.exp_le_exp.2 h2
  refine h1.trans ?_
  have h6 : (n : ℝ) ^ ((16 * q + 35) * ζ) * ((n : ℝ) ^ (-(1 / (q + 1))) + (n : ℝ) ^ (-1 : ℝ) * Real.exp (n * rate r ((p n : ℝ) / n))) ≤ ε / (4 * C) + ε / (4 * C) := by
    calc _ ≤ (n : ℝ) ^ ((16 * q + 35) * ζ) * ((n : ℝ) ^ (-(1 / (q + 1))) + (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ ((1 + τ) / 2)) := by gcongr
      _ = (n : ℝ) ^ ((16 * q + 35) * ζ + -(1 / (q + 1))) + (n : ℝ) ^ ((16 * q + 35) * ζ + -1 + (1 + τ) / 2) := by
          rw [Real.rpow_add hn0, Real.rpow_add hn0, Real.rpow_add hn0]; ring
      _ ≤ (n : ℝ) ^ (-(1 / (q + 1) / 2)) + (n : ℝ) ^ (-((1 - τ) / 4)) := by
          gcongr <;> first | exact hn1.le | linarith
      _ ≤ _ := add_le_add h3 h4
  have h7 := mul_le_mul_of_nonneg_left h6 hC0.le
  have e : C * (ε / (4 * C) + ε / (4 * C)) = ε / 2 := by field_simp; ring
  rw [e, ← mul_assoc] at h7
  linarith

/-- The limit before the cliff, if `T_n ≤ T'` for all large `n`, with `0 < T' < C_*`. -/
theorem variance_tendsto_before {T' : ℝ} (hT0 : 0 < T') (hTC : T' < cliffConst q κ)
    (hT : ∀ᶠ n : ℕ in atTop, (ratioMax r * n - p n) / cliffScale q n ≤ T') :
    Tendsto (fun n : ℕ => variance φ (x n) (p n)) atTop (𝓝 (varLimit r (jacobi α β) (ratioMax r))) := by
  have h1 : 1 < ratioMax r := by rw [hp.ratioMax_eq hr]; exact (hp.lt_one_lt hr).2
  obtain ⟨f1, f2, f3⟩ := cliff_floor_facts hq h1 T'
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [variance_ge_limit hr hx hα hβ hφ le_rfl hpl hnp (half_pos (sub_pos.2 ha))] with n h
    linarith
  · filter_upwards [variance_le_before hr hp hq hκ hk hx hα hβ hφ f1 f2 hT0 hTC f3 (half_pos (sub_pos.2 hb)), f1, hT, hnp, eventually_ge_atTop 2] with n h2 h3 h4 h5 hn
    have hle : ⌊ratioMax r * n - T' * cliffScale q n⌋₊ ≤ p n := by
      rw [div_le_iff₀ (cliffScale_pos q hn)] at h4
      have : ratioMax r * n - T' * cliffScale q n ≤ p n := by linarith
      exact (Nat.floor_mono this).trans (by rw [Nat.floor_natCast])
    have := variance_le_of_le (isWeight_jacobi hα hβ) hφ ((hx n hn).strictMono hr hn).injective h3 hle
    linarith

/-- The exponent beyond the cliff. -/
theorem variance_tendsto_beyond {T : ℝ} (hTC : cliffConst q κ ≤ T)
    (hT : Tendsto (fun n : ℕ => (ratioMax r * n - p n) / cliffScale q n) atTop (𝓝 T)) :
    Tendsto (fun n : ℕ => Real.log (variance φ (x n) (p n)) / Real.log n) atTop (𝓝 ((T / cliffConst q κ) ^ (1 + 1 / q) - 1)) := by
  have hC := cliffConst_pos hq hκ
  have hT0 : 0 < T := hC.trans_le hTC
  obtain ⟨hlt, hT1, hT2⟩ := scaled_facts hT0 hT
  have he0 : 0 < 1 / (q + 1) := by positivity
  have hrate := tendsto_rate_log hr hp hq hκ hk hpl hlt hT
  set τ := (T / cliffConst q κ) ^ (1 + 1 / q) with hτ
  have hτ1 : 1 ≤ τ := Real.one_le_rpow ((one_le_div hC).2 hTC) (by positivity)
  have hmax := hp.ratioMax_eq hr
  have hpl' := hpl
  have hlt' := hlt
  have hT1' := hT1
  have hT2' := hT2
  rw [hmax] at hpl' hlt' hT1' hT2'
  have hvpos : ∀ᶠ n : ℕ in atTop, 0 < variance φ (x n) (p n) := by
    filter_upwards [hnp, eventually_ge_atTop 2] with n h hn
    exact variance_pos (isWeight_jacobi hα hβ) hφ ((hx n hn).strictMono hr hn).injective (by omega) (show 1 ≤ p n by omega)
  have key : ∀ ε : ℝ, 0 < ε → (∀ᶠ n : ℕ in atTop, Real.log (variance φ (x n) (p n)) / Real.log n ≤ τ - 1 + ε) ∧
      ∀ᶠ n : ℕ in atTop, τ - 1 - ε ≤ Real.log (variance φ (x n) (p n)) / Real.log n := fun ε hε => by
    obtain ⟨ζ, hζ, hζ1, hζ2, hζ3, hζ4⟩ := exists_zeta (ε := ε / 4) hq (by positivity)
    have hqζ := mul_pos hq hζ
    constructor
    · obtain ⟨C, hC0, H⟩ := exists_variance_central hr hp hq hκ hk hx hα hβ hφ hpl' hlt' hT1' hnp hζ hζ1 hζ2 one_pos
      set V := |varLimit r (jacobi α β) (ratioMax r)| + 1 with hV
      have hV0 : 0 < V := by positivity
      filter_upwards [H, hvpos, hrate.eventually_le_const (show τ < τ + ε / 4 by linarith), eventually_le_log (Real.log (V + 2 * C) / (ε / 4)), eventually_ge_atTop 2] with n h1 h0 h2 h3 hn
      have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      have hn0 : (0 : ℝ) < n := by linarith
      have hL := Real.log_pos hn1
      rw [div_le_iff₀ hL] at h2
      rw [div_le_iff₀ (by positivity)] at h3
      have h5 : Real.exp (n * rate r ((p n : ℝ) / n)) ≤ (n : ℝ) ^ (τ + ε / 4) := by
        rw [Real.rpow_def_of_pos hn0, mul_comm (Real.log n)]; exact Real.exp_le_exp.2 h2
      set s := τ - 1 + ε / 2 with hs
      have hs0 : (1 : ℝ) ≤ (n : ℝ) ^ s := Real.one_le_rpow hn1.le (by linarith)
      have h6 : (n : ℝ) ^ ((16 * q + 35) * ζ) * ((n : ℝ) ^ (-(1 / (q + 1))) + (n : ℝ) ^ (-1 : ℝ) * Real.exp (n * rate r ((p n : ℝ) / n))) ≤ (n : ℝ) ^ s + (n : ℝ) ^ s := by
        calc _ ≤ (n : ℝ) ^ ((16 * q + 35) * ζ) * ((n : ℝ) ^ (-(1 / (q + 1))) + (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (τ + ε / 4)) := by gcongr
          _ = (n : ℝ) ^ ((16 * q + 35) * ζ + -(1 / (q + 1))) + (n : ℝ) ^ ((16 * q + 35) * ζ + -1 + (τ + ε / 4)) := by
              rw [Real.rpow_add hn0 (_ + -1), Real.rpow_add hn0 _ (-1), Real.rpow_add hn0 _ (-(1 / (q + 1)))]; ring
          _ ≤ _ := by gcongr <;> first | exact hn1.le | linarith
      have h7 := mul_le_mul_of_nonneg_left h6 hC0.le
      rw [← mul_assoc] at h7
      have h8 : variance φ (x n) (p n) ≤ (V + 2 * C) * (n : ℝ) ^ s := by
        have := le_abs_self (varLimit r (jacobi α β) (ratioMax r))
        have h9 := mul_le_mul_of_nonneg_left hs0 hV0.le
        linarith
      have h9 := Real.log_le_log h0 h8
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hn0] at h9
      rw [div_le_iff₀ hL]
      have e : (τ - 1 + ε) * Real.log n = Real.log n * (ε / 4) + s * Real.log n + ε / 4 * Real.log n := by rw [hs]; ring
      have := mul_pos (show 0 < ε / 4 by positivity) hL
      linarith
    · obtain ⟨c, hc, H⟩ := exists_variance_lower hr hp hq hκ hk hx hα hβ hφ hpl' hT1' (half_pos hT0) hT2' hnp hζ hζ1 hζ2 hζ3
      filter_upwards [H, hvpos, hrate.eventually_const_le (show τ - ε / 4 < τ by linarith), eventually_le_log (-Real.log c / (ε / 4)), eventually_ge_atTop 2] with n h1 h0 h2 h3 hn
      have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      have hn0 : (0 : ℝ) < n := by linarith
      have hL := Real.log_pos hn1
      rw [le_div_iff₀ hL] at h2
      rw [div_le_iff₀ (by positivity)] at h3
      have h9 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul hc.ne' (by positivity), Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_rpow hn0, Real.log_exp] at h9
      rw [le_div_iff₀ hL]
      have h10 : (38 * q + 69) * ζ * Real.log n ≤ ε / 4 * Real.log n := mul_le_mul_of_nonneg_right (by linarith) hL.le
      nlinarith
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [(key ((τ - 1 - a) / 2) (by linarith)).2] with n h
    linarith
  · filter_upwards [(key ((b - (τ - 1)) / 2) (by linarith)).1] with n h
    linarith

/-- Beyond the scale of the cliff. -/
theorem variance_tendsto_far (hT : Tendsto (fun n : ℕ => (ratioMax r * n - p n) / cliffScale q n) atTop atTop) :
    Tendsto (fun n : ℕ => Real.log (variance φ (x n) (p n)) / Real.log n) atTop atTop := by
  obtain ⟨C, H⟩ := variance_near_upper_end r hr hp α β hα hβ closed
  have h1 := tendsto_atTop_add_const_right atTop (-C) (tendsto_rate_log_atTop hr hp hq hκ hk hpl hT)
  refine tendsto_atTop_mono' atTop ?_ h1
  filter_upwards [hnp, hT.eventually_ge_atTop 0, eventually_ge_atTop 2] with n h2 h3 hn
  have hL := Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)
  have h4 : (p n : ℝ) ≤ ratioMax r * n := by
    rw [le_div_iff₀ (cliffScale_pos q hn), zero_mul] at h3; linarith
  have h5 := (abs_le.1 (H φ hφ n (x n) hn (hx n hn) (p n) h2 h4)).1
  rw [le_div_iff₀ hL, add_mul, div_mul_cancel₀ _ hL.ne']
  linarith

end

/-- **Part (6b), the sharp place of the cliff.** Let `ρ = r η` be a design density with `r` even,
nonincreasing on `[0, 1]` and not constant, and let `(r(0) - r(x))/x^q → κ` as `x` decreases to `0`,
with `q, κ > 0`. Let `x` be the nodes under one of the two rules and `φ` orthonormal for a Jacobi
weight `w` with exponents at least `-1/2`. Put `V₊ = ∫_{-1}^{1} v(γ₊/r(x)) w(x) dx`. Then `V₊ < 1`.
Let `p_n ≥ n` for all large `n` and `p_n/n → γ₊`, and put `T_n = (γ₊ n - p_n)/W_n`.

* If `T_n → T < C_*` or `T_n → -∞`, then `V(n, p_n) → V₊`.
* If `T_n → T ≥ C_*`, then `(log V(n, p_n))/log n → (T/C_*)^{1+1/q} - 1`.
* If `T_n → ∞`, then `(log V(n, p_n))/log n → ∞`. -/
theorem sharp_cliff (r : ℝ → ℝ) (hr : IsDesign r) (hp : IsPeaked r) (q κ : ℝ) (hq : 0 < q)
    (hκ : 0 < κ) (hk : HasPowerPeak r q κ) (α β : ℝ) (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β)
    (φ : ℕ → ℝ[X]) (hφ : IsOrthonormal (jacobi α β) φ) (closed : Bool) (x : ∀ n : ℕ, Fin n → ℝ)
    (hx : ∀ n, 2 ≤ n → IsNodes r closed n (x n)) :
    varLimit r (jacobi α β) (ratioMax r) < 1 ∧
      ∀ p : ℕ → ℕ, (∀ᶠ n in atTop, n ≤ p n) →
        Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 (ratioMax r)) →
        (∀ T : ℝ,
          Tendsto (fun n : ℕ => (ratioMax r * n - p n) / cliffScale q n) atTop (𝓝 T) →
            (T < cliffConst q κ →
              Tendsto (fun n : ℕ => variance φ (x n) (p n)) atTop
                (𝓝 (varLimit r (jacobi α β) (ratioMax r)))) ∧
            (cliffConst q κ ≤ T →
              Tendsto (fun n : ℕ => Real.log (variance φ (x n) (p n)) / Real.log n) atTop
                (𝓝 ((T / cliffConst q κ) ^ (1 + 1 / q) - 1)))) ∧
        (Tendsto (fun n : ℕ => (ratioMax r * n - p n) / cliffScale q n) atTop atBot →
          Tendsto (fun n : ℕ => variance φ (x n) (p n)) atTop
            (𝓝 (varLimit r (jacobi α β) (ratioMax r)))) ∧
        (Tendsto (fun n : ℕ => (ratioMax r * n - p n) / cliffScale q n) atTop atTop →
          Tendsto (fun n : ℕ => Real.log (variance φ (x n) (p n)) / Real.log n) atTop atTop) := by
  have h1 := (hp.lt_one_lt hr).2
  have hC := cliffConst_pos hq hκ
  refine ⟨?_, fun p hnp hpl => ⟨fun T hT => ⟨fun hTC => ?_, fun hTC => ?_⟩, fun hT => ?_, fun hT => ?_⟩⟩
  · exact varLimit_lt_one hr hα hβ le_rfl (exists_ratio_lt hr ⟨0, by norm_num, h1.ne'⟩)
  · obtain ⟨T', hT1, hT2⟩ := exists_between (max_lt hTC hC)
    exact variance_tendsto_before hr hp hq hκ hk hx hα hβ hφ hnp hpl ((le_max_right _ _).trans_lt hT1) hT2 (hT.eventually_le_const ((le_max_left _ _).trans_lt hT1))
  · exact variance_tendsto_beyond hr hp hq hκ hk hx hα hβ hφ hnp hpl hTC hT
  · exact variance_tendsto_before hr hp hq hκ hk hx hα hβ hφ hnp hpl (half_pos hC) (half_lt_self hC) (hT.eventually_le_atBot _)
  · exact variance_tendsto_far hr hp hq hκ hk hx hα hβ hφ hnp hpl hT

end ExponentialWindow
