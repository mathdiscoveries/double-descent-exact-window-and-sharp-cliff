/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.NullOrth

/-!
# The limit statement for null polynomials

The proof of (5.5) of the written proof on intervals, for locally Hölder continuous `r`: the window of width `n^{-1+e}` is used with a
small `e`, and all error terms of the quantitative bound tend to `0`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

theorem norm_cval_reg_le (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : ℝ[X]) (t y : ℝ), |y| ≤ 1 →
    ‖cval (reg k u) t y‖ ≤ B * ‖cval u t y‖ := by
  refine ⟨(1 + (Real.cosh 1) ^ 2) ^ k, by positivity, fun u t y hy => ?_⟩
  have h1 : cval (reg k u) t y = cval u t y * (1 - zpt y t ^ 2) ^ k := by
    simp [cval, reg]
  have h2 : ‖zpt y t‖ ≤ Real.cosh 1 := by
    have h3 : ‖zpt y t‖ ≤ Real.cosh y := by
      rw [zpt, Complex.cos, norm_div, Complex.norm_two, div_le_iff₀ (by norm_num)]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [Complex.norm_exp, Complex.norm_exp, Real.cosh_eq]
      simp
      ring
    refine h3.trans ?_
    rw [← Real.cosh_abs]
    exact Real.cosh_le_cosh.2 (by rw [abs_abs, abs_one]; exact hy)
  rw [h1, norm_mul, norm_pow, mul_comm]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ k) (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_pow]
  gcongr

theorem cval_C_mul (c : ℝ) (u : ℝ[X]) (t y : ℝ) : cval (Polynomial.C c * u) t y = c * cval u t y := by
  simp [cval]

variable {r : ℝ → ℝ} (hr : IsDesign r) (hs : IsLocallyHolder r) {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β)

/-- The interval about `θ₀` on which the ratio `r` is close to its value at `θ₀`. -/
theorem exists_radius {L b ρ1 ρ2 r₀ D δ H θ₀ : ℝ} (hb0 : 0 < b) (hρ1 : 0 < ρ1) (hρ2 : 0 < ρ2)
    (hr0 : 0 < r₀) (hδ0 : 0 < δ) (hH0 : 0 < H) (hr₀ : r (Real.cos θ₀) = r₀) (hD : 2 * r₀ * H = D + 7 * δ)
    (HH : ∀ s t, |s - θ₀| ≤ ρ2 → |t - θ₀| ≤ ρ2 → |r (Real.cos s) - r (Real.cos t)| ≤ L * |s - t| ^ b) :
    ∃ ρ > 0, ρ ≤ ρ1 ∧ ρ ≤ 1 ∧ ρ ≤ ρ2 / 2 ∧
      (∀ t, |t - θ₀| ≤ ρ → r₀ / 2 ≤ r (Real.cos t) ∧ r (Real.cos t) ≤ 2 * r₀) ∧
      ∀ t, |t - θ₀| ≤ ρ → D + 6 * δ ≤ 2 * r (Real.cos t) * H := by
  obtain ⟨ρ3, hρ3, Hρ3⟩ : ∃ ρ3 > 0, ∀ t, |t - θ₀| ≤ ρ3 → L * |t - θ₀| ^ b ≤ min (r₀ / 2) (δ / (2 * H)) := by
    have h1 : Tendsto (fun s : ℝ => L * s ^ b) (𝓝 0) (𝓝 (L * 0 ^ b)) :=
      ((Real.continuousAt_rpow_const 0 b (Or.inr hb0.le)).tendsto).const_mul L
    rw [Real.zero_rpow hb0.ne', mul_zero] at h1
    have h2 := (tendsto_order.1 h1).2 (min (r₀ / 2) (δ / (2 * H))) (by positivity)
    obtain ⟨e, he, h3⟩ := Metric.eventually_nhds_iff.1 h2
    refine ⟨e / 2, by positivity, fun t ht => (h3 (y := |t - θ₀|) ?_).le⟩
    rw [dist_zero_right, Real.norm_eq_abs, abs_abs]
    linarith
  set ρ := min (min ρ1 1) (min (ρ2 / 2) ρ3) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρc : ρ ≤ ρ2 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρd : ρ ≤ ρ3 := (min_le_right _ _).trans (min_le_right _ _)
  have hrb : ∀ t, |t - θ₀| ≤ ρ → |r (Real.cos t) - r₀| ≤ min (r₀ / 2) (δ / (2 * H)) := fun t ht => by
    rw [← hr₀]
    exact (HH t θ₀ (by linarith) (by rw [sub_self, abs_zero]; exact hρ2.le)).trans
      (by rw [hr₀]; exact Hρ3 t (by linarith))
  refine ⟨ρ, hρ0, (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), hρc,
    fun t ht => ?_, fun t ht => ?_⟩
  · have := abs_le.1 ((hrb t ht).trans (min_le_left _ _))
    constructor <;> linarith
  · have := (abs_le.1 ((hrb t ht).trans (min_le_right _ _))).1
    have h2 : δ / (2 * H) * (2 * H) = δ := div_mul_cancel₀ _ (by positivity)
    have h4 := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ 2 * H)
    nlinarith

include hr in
/-- The data of the local estimate at the nodes, for one `n`. Here `T = n^{b/8}`. -/
theorem win_nodes {L b ρ ρ2 r₀ T A G θ₀ : ℝ} {closed : Bool} {n : ℕ} (e10 : 2 ≤ n) (hb0 : 0 < b) (hL0 : 0 ≤ L)
    (hρ0 : 0 < ρ) (hρb : ρ ≤ 1) (hρc : ρ ≤ ρ2 / 2) (hρ2a : 0 < θ₀ - ρ2) (hρ2b : θ₀ + ρ2 < Real.pi)
    (hr0 : 0 < r₀) (hr1 : ∀ t, |t - θ₀| ≤ ρ → r₀ / 2 ≤ r (Real.cos t) ∧ r (Real.cos t) ≤ 2 * r₀)
    (HH : ∀ s t, |s - θ₀| ≤ ρ2 → |t - θ₀| ≤ ρ2 → |r (Real.cos s) - r (Real.cos t)| ≤ L * |s - t| ^ b)
    (hA : 0 ≤ A) (hG : 0 ≤ G) (e4 : 2 ≤ T) (e5 : 8 / (r₀ / (4 * Real.pi)) ≤ T) (e2 : T * (T / n) < ρ / 8)
    (e3 : n * (L * (T * (T / n)) ^ b * (T * (T / n))) ≤ r₀ / (4 * Real.pi) / (2 * (2 * r₀ / Real.pi)))
    (e9 : 1 / (2 * r₀ / Real.pi * ρ) ≤ n) {g : ℝ[X]}
    (hz : ∀ y ∈ Set.Ioo 0 Real.pi, (∃ j : ℤ, phs r closed n y = j) → trv g y = 0)
    (hgr : ∀ s y, |s - θ₀| ≤ ρ → |y| ≤ ρ → ‖cval g s y‖ ≤ A * Real.exp (G * |y|)) :
    Win g (phs r closed n) (phsSlope r closed n) θ₀ ρ (n * (r₀ / (4 * Real.pi))) (n * (2 * r₀ / Real.pi))
      (n * (L * (T * (T / n)) ^ b * (T * (T / n)))) (T / n) (T * (T / n)) A G := by
  have hpi := Real.pi_gt_three
  set K₀ := r₀ / (4 * Real.pi) with hK₀
  set K₁ := 2 * r₀ / Real.pi with hK₁
  have hK₀0 : 0 < K₀ := by positivity
  have hK₁0 : 0 < K₁ := by positivity
  have e7 : (2 : ℝ) ≤ n := by exact_mod_cast e10
  have hn0 : (0 : ℝ) < n := by linarith
  have ht0 : 0 < T := by linarith
  have hτ0 : 0 < T / n := by positivity
  set W := T * (T / n) with hW
  have hW0 : 0 < W := mul_pos ht0 hτ0
  set η := n * (L * W ^ b * W) with hη
  have hη0 : 0 ≤ η := by
    have : 0 ≤ W ^ b := Real.rpow_nonneg hW0.le _
    positivity
  obtain ⟨hN1, hN2⟩ := levN_bounds closed n
  have hN0 : 0 ≤ levN closed n := by linarith
  have hangle : ∀ t', |t' - θ₀| ≤ ρ → 0 ≤ t' ∧ t' ≤ Real.pi := fun t' h => by
    have := abs_le.1 h
    constructor <;> linarith
  have hlev : (n : ℝ) / 2 ≤ levN closed n := by linarith
  have h2 : 8 ≤ K₀ * T := by
    have := (div_le_iff₀ hK₀0).1 e5
    linarith
  have hed : 1 / (2 * (n * K₁)) ≤ ρ := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ (by positivity)).1 e9
    nlinarith [mul_pos hn0 (mul_pos hK₁0 hρ0)]
  refine ⟨hρ0, by positivity, ?_, hτ0, ?_, by linarith, ?_, ?_, hη0, ?_, hA, hG, by linarith, by linarith,
    continuous_phs hr closed n, ?_, ?_, ?_, ?_, hgr⟩
  · refine mul_le_mul_of_nonneg_left ?_ hn0.le
    rw [hK₀, hK₁, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hr0 (by linarith : 0 < Real.pi)]
  · exact mul_le_mul_of_nonneg_right e4 hτ0.le
  · have h1 : n * K₀ * W = K₀ * T * T := by
      rw [hW]
      field_simp
    rw [h1]
    nlinarith
  · have h1 : 2 * (T / n) * (n * K₀) = 2 * (K₀ * T) := by field_simp
    rw [h1]
    linarith
  · refine e3.trans (le_of_eq ?_)
    field_simp
  · intro x y hx' hy' hxy
    have h1 : ∀ s ∈ Set.Icc x y, |s - θ₀| ≤ ρ := fun s hs' => by
      have a1 := abs_le.1 hx'
      have a2 := abs_le.1 hy'
      exact abs_le.2 ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    obtain ⟨b1, b2⟩ := phs_sub_bounds hr (closed := closed) (n := n) (by omega) (hangle x hx').1 hxy
      (hangle y hy').2 (m := r₀ / 2) (M := 2 * r₀) (fun s hs' => (hr1 s (h1 s hs')).1)
      (fun s hs' => (hr1 s (h1 s hs')).2)
    have h2 : 0 ≤ (y - x) / Real.pi := div_nonneg (by linarith) (by linarith)
    constructor
    · refine le_trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hlev
        (by positivity : 0 ≤ r₀ / 2 * ((y - x) / Real.pi)))) b1
      rw [hK₀]
      field_simp
      ring
    · refine b2.trans (le_trans (mul_le_mul_of_nonneg_right hN2
        (by positivity : 0 ≤ 2 * r₀ * ((y - x) / Real.pi))) (le_of_eq ?_))
      rw [hK₁]
      ring
  · intro x hx'
    obtain ⟨h1, h2⟩ := hr1 x hx'
    unfold phsSlope
    constructor
    · rw [le_div_iff₀ (by linarith), hK₀]
      have : n * (r₀ / (4 * Real.pi)) * Real.pi = n / 2 * (r₀ / 2) := by
        field_simp
        ring
      rw [this]
      exact mul_le_mul hlev h1 (by positivity) hN0
    · rw [div_le_iff₀ (by linarith), hK₁]
      have : n * (2 * r₀ / Real.pi) * Real.pi = n * (2 * r₀) := by field_simp
      rw [this]
      exact mul_le_mul hN2 h2 (by linarith) hn0.le
  · intro x s hx' hs'
    have a1 := abs_le.1 hx'
    have a2 := abs_le.1 hs'
    have hxs : |x + s - θ₀| ≤ ρ := abs_le.2 ⟨by linarith, by linarith⟩
    have hx2 : |x - θ₀| ≤ ρ := by linarith
    have h1 := abs_phs_sub_le hr (closed := closed) (n := n) (by omega) (x := x) (t := s) (e := L * W ^ b)
      (hangle x hx2).1 (hangle x hx2).2 (hangle _ hxs).1 (hangle _ hxs).2
      (mul_nonneg hL0 (Real.rpow_nonneg hW0.le _)) fun v hv => by
        have b1 : |v - x| ≤ |s| := by
          have := Set.abs_sub_left_of_mem_uIcc hv
          simpa using this
        have b2 : |v - θ₀| ≤ ρ2 := by
          have b3 := abs_sub_le v x θ₀
          linarith
        refine (HH v x b2 (by linarith)).trans ?_
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (b1.trans hs') hb0.le) hL0
    refine h1.trans ?_
    rw [hη]
    have : 0 ≤ L * W ^ b := mul_nonneg hL0 (Real.rpow_nonneg hW0.le _)
    gcongr
  · intro y hy hj
    have a1 := abs_le.1 hy
    exact hz y ⟨by linarith, by linarith⟩ hj

/-- The two exponents of the error term. -/
theorem exponent_le {K₁ D δ H T κ' : ℝ} {n J₀ : ℕ} {closed : Bool} (hn0 : (0 : ℝ) < n) (ht0 : 0 < T)
    (hD0 : 0 ≤ D) (hδ0 : 0 < δ) (e6 : 4 * (D + 2 * Real.pi * K₁ * (J₀ + 1) + δ) ≤ T)
    (e8 : (D + 6 * δ) / (5 * δ) ≤ n) (h1 : D + 6 * δ ≤ 2 * κ' * H) :
    1 + n * D * (T / n) - 2 * Real.pi * (levN closed n * κ' / Real.pi) * H * (T / n) ≤ 1 - δ * T ∧
    1 + n * D * (T / n) + 2 * Real.pi * (n * K₁) * (J₀ + 1) * (T / n) -
      (T * (T / n) / (2 * (T / n))) ^ 2 ≤ 1 - δ * T := by
  have hpi := Real.pi_pos
  have h4 : n * D * (T / n) = D * T := by field_simp
  have hN1 := (levN_bounds closed n).1
  constructor
  · have h3 : 2 * Real.pi * (levN closed n * κ' / Real.pi) * H * (T / n) =
        levN closed n / n * (2 * κ' * H) * T := by field_simp
    rw [h3, h4]
    have h5 : 1 - 1 / n ≤ levN closed n / n := by
      rw [le_div_iff₀ hn0, sub_mul, one_div, inv_mul_cancel₀ hn0.ne']
      linarith
    have h6 : (D + 6 * δ) / n ≤ 5 * δ := by
      rw [div_le_iff₀ hn0]
      have := (div_le_iff₀ (by positivity)).1 e8
      linarith
    have h9 : (1 - 1 / (n : ℝ)) * (D + 6 * δ) = D + 6 * δ - (D + 6 * δ) / n := by ring
    have h7 : D + δ ≤ levN closed n / n * (2 * κ' * H) := by
      have h8 : (1 - 1 / (n : ℝ)) * (D + 6 * δ) ≤ levN closed n / n * (D + 6 * δ) :=
        mul_le_mul_of_nonneg_right h5 (by positivity)
      rcases le_total 0 (levN closed n / n) with h | h
      · have := mul_le_mul_of_nonneg_left h1 h
        linarith
      · have h10 : levN closed n / n * (D + 6 * δ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg h (by positivity)
        linarith
    have := mul_le_mul_of_nonneg_right h7 ht0.le
    linarith
  · have h5 : 2 * Real.pi * (n * K₁) * (J₀ + 1) * (T / n) = 2 * Real.pi * K₁ * (J₀ + 1) * T := by
      field_simp
    have h6 : T * (T / n) / (2 * (T / n)) = T / 2 := by field_simp
    rw [h4, h5, h6]
    nlinarith [mul_le_mul_of_nonneg_right e6 ht0.le]

include hr hα hβ in
/-- The normalized polynomial `λ u (1 - X²)^k`: its degree, its norm, and its growth. -/
theorem exists_normalized {γ : ℝ} (hγ : 1 ≤ γ) {k : ℕ} {c : ℝ} (hc : 0 < c)
    (hk : ∀ u : ℝ[X], ∫ θ in (0 : ℝ)..Real.pi, trv (reg k u) θ ^ 2 ≤ c * normSq (jacobi α β) u)
    {B θ₀ D : ℝ} (hL : LebPt (dens r γ) B θ₀) (hB : IsCirc (dens r γ) B) (hD : dens r γ θ₀ < D) :
    ∃ lam > 0, ∃ K C ρ : ℝ, 0 ≤ K ∧ 0 < ρ ∧ ∀ (closed : Bool) (n : ℕ), 2 ≤ n → ∀ x : Fin n → ℝ,
      IsNodes r closed n x → ∀ p : ℕ, n ≤ p → (p : ℝ) ≤ γ * n → ∀ u : ℝ[X], u.degree < p →
      (∀ i, u.eval (x i) = 0) → normSq (jacobi α β) u ≤ 1 →
        (Polynomial.C lam * reg k u).degree < ((p + 2 * k : ℕ) : WithBot ℕ) ∧
        (∫ θ in (0 : ℝ)..Real.pi, trv (Polynomial.C lam * reg k u) θ ^ 2 ≤ 1) ∧
        ∀ s y, |s - θ₀| ≤ ρ → |y| ≤ ρ → ‖cval (Polynomial.C lam * reg k u) s y‖ ≤
          K * Real.exp (C * Real.log n) * Real.exp (n * D * |y|) := by
  obtain ⟨C1, hC1, ρ1, hρ1, HG⟩ := exists_local_growth hr hγ hL hB hD
  obtain ⟨C2, hC2, HS⟩ := exists_sq_sup_le hα hβ γ
  obtain ⟨B1, hB1, HB⟩ := norm_cval_reg_le k
  set lam := (√c)⁻¹ with hlam
  have hlam0 : 0 < lam := inv_pos.2 (Real.sqrt_pos.2 hc)
  have hlam2 : lam ^ 2 * c = 1 := by
    rw [hlam, inv_pow, Real.sq_sqrt hc.le, inv_mul_cancel₀ hc.ne']
  refine ⟨lam, hlam0, lam * B1, C2 / 2 + C1, min ρ1 1, by positivity, by positivity, ?_⟩
  intro closed n hn x hx p hnp hpγ u hu hu0 hu1
  have hund : u.natDegree ≤ p := by
    rcases eq_or_ne u 0 with h | h
    · rw [h, natDegree_zero]
      exact Nat.zero_le _
    · exact ((natDegree_lt_iff_degree_lt h).2 hu).le
  have husup : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |u.eval y| ≤ Real.exp (C2 / 2 * Real.log n) := fun y hy => by
    refine abs_le_of_sq_le_sq ?_ (Real.exp_pos _).le
    have h1 := HS n hn u (le_trans (by exact_mod_cast hund) hpγ) y hy
    refine h1.trans ?_
    rw [← Real.exp_nat_mul]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le hu1).trans (le_of_eq ?_)
    congr 1
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [degree_C_mul hlam0.ne']
    exact degree_reg_lt hu
  · have htrg : ∀ θ, trv (Polynomial.C lam * reg k u) θ = lam * trv (reg k u) θ := fun θ => by simp [trv]
    simp only [htrg, mul_pow]
    rw [intervalIntegral.integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hk u) (sq_nonneg _)).trans ?_
    rw [← mul_assoc, hlam2, one_mul]
    exact hu1
  · intro s y hs' hy
    rw [cval_C_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0.le]
    have h1 := HB u s y (hy.trans (min_le_right _ _))
    have h2 := HG closed n hn x hx p hnp hpγ u hund hu0 _ (Real.exp_pos _).le husup s y
      (hs'.trans (min_le_left _ _)) (hy.trans (min_le_left _ _))
    calc lam * ‖cval (reg k u) s y‖ ≤ lam * (B1 * (Real.exp (C2 / 2 * Real.log n) *
          Real.exp (C1 * Real.log n) * Real.exp (n * D * |y|))) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hB1)) hlam0.le
      _ = _ := by
        rw [add_mul, Real.exp_add]
        ring

/-- The last error term. -/
theorem last_term_le {K₀ K₁ γ T η : ℝ} {n p k : ℕ} (hK₀0 : 0 < K₀) (hK₁0 : 0 < K₁) (e7 : (2 : ℝ) ≤ n)
    (hT : 0 < T) (hη0 : 0 ≤ η) (hpγ : (p : ℝ) ≤ γ * n) :
    24 * T * (η / (n * K₀) ^ 2) * (((p + 2 * k : ℕ) : ℝ) * (n * K₁) + ((p + 2 * k : ℕ) : ℝ) ^ 2) ≤
      24 / K₀ ^ 2 * ((γ + 2 * k) * K₁ + (γ + 2 * k) ^ 2) * (T * η) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : ((p + 2 * k : ℕ) : ℝ) ≤ (γ + 2 * k) * n := by
    push_cast
    rw [add_mul]
    have : (k : ℝ) * 1 ≤ k * n := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)
    linarith
  have h2 : ((p + 2 * k : ℕ) : ℝ) * (n * K₁) + ((p + 2 * k : ℕ) : ℝ) ^ 2 ≤
      n ^ 2 * ((γ + 2 * k) * K₁ + (γ + 2 * k) ^ 2) := by
    calc _ ≤ (γ + 2 * k) * n * (n * K₁) + ((γ + 2 * k) * n) ^ 2 := by gcongr
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  field_simp

include hr hs hα hβ in
/-- **Null polynomials are almost orthogonal to complete sums of waves (5.5).** -/
theorem exists_null_orth {γ : ℝ} (hγ : 1 ≤ γ) {k : ℕ} {c : ℝ} (hc : 0 < c)
    (hk : ∀ u : ℝ[X], ∫ θ in (0 : ℝ)..Real.pi, trv (reg k u) θ ^ 2 ≤ c * normSq (jacobi α β) u)
    {B θ₀ H : ℝ} (hθ : θ₀ ∈ Set.Ioo 0 Real.pi) (hL : LebPt (dens r γ) B θ₀) (hB : IsCirc (dens r γ) B)
    (hd0 : 0 ≤ dens r γ θ₀) (hH : dens r γ θ₀ < 2 * r (Real.cos θ₀) * H) (J₀ : ℕ) :
    ∃ ρ > 0, 0 ≤ θ₀ - ρ ∧ θ₀ + ρ ≤ Real.pi ∧ ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ (closed : Bool) (x : Fin n → ℝ),
      IsNodes r closed n x → ∀ p : ℕ, n ≤ p → (p : ℝ) ≤ γ * n → ∀ u : ℝ[X], u.degree < p →
      (∀ i, u.eval (x i) = 0) → normSq (jacobi α β) u ≤ 1 → ∀ ξ : ℝ, ξ - 1 ≤ -H → H ≤ ξ + J₀ →
      ∀ a b : ℝ, a ≤ b → θ₀ - ρ ≤ a → b ≤ θ₀ + ρ →
        ‖∫ θ in a..b, (trv (reg k u) θ : ℂ) * wsum ξ J₀ (phs r closed n θ)‖ ≤ ε := by
  have hpi := Real.pi_gt_three
  have hcos : Real.cos θ₀ ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [← image_cos_Ioo]
    exact ⟨θ₀, hθ, rfl⟩
  set r₀ := r (Real.cos θ₀) with hr₀
  have hr0 : 0 < r₀ := hr.pos _ hcos
  have hH0 : 0 < H := by
    by_contra h
    have : 2 * r₀ * H ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h)
    linarith
  set δ := (2 * r₀ * H - dens r γ θ₀) / 8 with hδ
  have hδ0 : 0 < δ := by
    rw [hδ]
    linarith
  set D := dens r γ θ₀ + δ with hD
  have hD0 : 0 ≤ D := by positivity
  obtain ⟨lam, hlam0, K₂, C3, ρ1, hK₂0, hρ1, HN⟩ :=
    exists_normalized hr hα hβ hγ hc hk hL hB (D := D) (by linarith)
  obtain ⟨L, b, ρ2, hL0, hb0, hb1, hρ2, hρ2a, hρ2b, HH⟩ := hs.angle hθ
  obtain ⟨ρ, hρ0, hρa, hρb, hρc, hr1, hr2⟩ := exists_radius (D := D) hb0 hρ1 hρ2 hr0 hδ0 hH0 hr₀.symm
    (by rw [hD, hδ]; ring) HH
  refine ⟨ρ / 2, by positivity, by linarith [hθ.1], by linarith [hθ.2], fun ε hε => ?_⟩
  -- the constants
  set K₀ := r₀ / (4 * Real.pi) with hK₀
  set K₁ := 2 * r₀ / Real.pi with hK₁
  have hK₀0 : 0 < K₀ := by positivity
  have hK₁0 : 0 < K₁ := by positivity
  set Q := γ + 2 * k with hQ
  have hQ0 : 0 < Q := by positivity
  obtain ⟨s1, s2, s3⟩ := scales (L := L) hb0 hb1
  have s4 := tendsto_pow_mul_exp (e := b / 8) (δ := δ) (by positivity) hδ0 C3 K₂
  set t : ℕ → ℝ := fun n => (n : ℝ) ^ (b / 8) with ht
  set W : ℕ → ℝ := fun n => t n * (t n / n) with hW
  set η : ℕ → ℝ := fun n => n * (L * W n ^ b * W n) with hη
  set P : ℕ → ℝ := fun n => K₂ * Real.exp (C3 * Real.log n) * Real.exp (1 - δ * t n) with hP
  change Tendsto t atTop atTop at s1
  change Tendsto W atTop (𝓝 0) at s2
  change Tendsto (fun n => t n * η n) atTop (𝓝 0) at s3
  change Tendsto (fun n => t n * P n) atTop (𝓝 0) at s4
  have hlim : Tendsto (fun n => 2 * J₀ * √(W n) + 12 * (J₀ * (2 * Real.pi * (J₀ + 1))) * (t n * η n) +
      12 * (20 + 6 * J₀) * (t n * P n) + 24 / K₀ ^ 2 * (Q * K₁ + Q ^ 2) * (t n * η n)) atTop (𝓝 0) := by
    have h1 := ((((Real.continuous_sqrt.tendsto 0).comp s2).const_mul (2 * (J₀ : ℝ))).add
      (s3.const_mul (12 * (J₀ * (2 * Real.pi * (J₀ + 1)))))).add (s4.const_mul (12 * (20 + 6 * (J₀ : ℝ))))
    have h2 := h1.add (s3.const_mul (24 / K₀ ^ 2 * (Q * K₁ + Q ^ 2)))
    simpa using h2
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hεl : 0 < ε * lam := by positivity
  filter_upwards [(tendsto_order.1 hlim).2 _ hεl, (tendsto_order.1 s2).2 (ρ / 8) (by positivity),
    (tendsto_order.1 s3).2 (K₀ / (2 * K₁)) (by positivity), s1.eventually_ge_atTop 2,
    s1.eventually_ge_atTop (8 / K₀), s1.eventually_ge_atTop (4 * (D + 2 * Real.pi * K₁ * (J₀ + 1) + δ)),
    hn.eventually_ge_atTop 2, hn.eventually_ge_atTop ((D + 6 * δ) / (5 * δ)),
    hn.eventually_ge_atTop (1 / (K₁ * ρ)), eventually_ge_atTop 2]
    with n e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  intro closed x hx p hnp hpγ u hu hu0 hu1 ξ hξ1 hξ2 a b' hab ha hb
  have hn0 : (0 : ℝ) < n := by linarith
  have ht0 : 0 < t n := by linarith
  have hτ0 : 0 < t n / n := by positivity
  have hW0 : 0 < W n := mul_pos ht0 hτ0
  have hη0 : 0 ≤ η n := by
    have : 0 ≤ W n ^ b := Real.rpow_nonneg hW0.le _
    simp only [hη]
    positivity
  have hηt : η n ≤ t n * η n := le_mul_of_one_le_left hη0 (by linarith)
  obtain ⟨hN1, hN2⟩ := levN_bounds closed n
  have hN0 : 0 ≤ levN closed n := by linarith
  -- the polynomial
  obtain ⟨hgdeg, hg1, hgr⟩ := HN closed n e10 x hx p hnp hpγ u hu hu0 hu1
  set g := Polynomial.C lam * reg k u with hg
  have htrg : ∀ θ, trv g θ = lam * trv (reg k u) θ := fun θ => by simp [hg, trv]
  set A := K₂ * Real.exp (C3 * Real.log n) with hA
  have hw : Win g (phs r closed n) (phsSlope r closed n) θ₀ ρ (n * K₀) (n * K₁) (η n) (t n / n) (W n) A
      (n * D) := by
    refine win_nodes hr e10 hb0 hL0 hρ0 hρb hρc hρ2a hρ2b hr0 hr1 HH (by positivity) (by positivity) e4 e5 e2
      (hηt.trans e3.le) e9 (fun y hy ⟨j, hj⟩ => ?_) ?_
    · rw [htrg, trv_reg, trv, eval_eq_zero_of_phs hr e10 hx hu0 hy hj]
      simp
    · exact fun s y hs' hy => hgr s y (hs'.trans hρa) (hy.trans hρa)
  have hξm : ∀ j : ℕ, j ≤ J₀ → |ξ + j| ≤ J₀ + 1 := fun j hj => by
    have : (j : ℝ) ≤ J₀ := by exact_mod_cast hj
    have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rw [abs_le]
    constructor <;> linarith
  have hA0 : 0 ≤ A := by positivity
  have hmain := hw.interval_le hgdeg hg1 (P := P n) hξ1 hξ2 hξm (fun x hx' =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (exponent_le (closed := closed) hn0 ht0 hD0 hδ0 e6 e8
        (hr2 x hx')).1) hA0)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (exponent_le (closed := closed) hn0 ht0 hD0 hδ0 e6 e8
      (hr2 θ₀ (by rw [sub_self, abs_zero]; exact hρ0.le))).2) hA0) hab (by linarith) (by linarith)
  have hWτ : W n / (t n / n) = t n := by
    simp only [hW]
    field_simp
  rw [hWτ] at hmain
  have hlast := last_term_le (k := k) hK₀0 hK₁0 e7 ht0 hη0 hpγ
  have hEE : ∫ θ in a..b', (trv g θ : ℂ) * wsum ξ J₀ (phs r closed n θ) =
      lam * ∫ θ in a..b', (trv (reg k u) θ : ℂ) * wsum ξ J₀ (phs r closed n θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [htrg]
    push_cast
    ring
  rw [hEE, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0.le] at hmain
  have hJJ : 12 * (J₀ * (2 * Real.pi * (J₀ + 1) * η n)) ≤ 12 * (J₀ * (2 * Real.pi * (J₀ + 1))) * (t n * η n) := by
    have := mul_le_mul_of_nonneg_left hηt (by positivity : 0 ≤ 12 * (J₀ * (2 * Real.pi * (J₀ + 1))))
    linarith
  have hfin : lam * ‖∫ θ in a..b', (trv (reg k u) θ : ℂ) * wsum ξ J₀ (phs r closed n θ)‖ ≤ ε * lam := by
    linarith
  rw [mul_comm] at hfin
  exact le_of_mul_le_mul_right hfin hlam0

end

end ExponentialWindow
