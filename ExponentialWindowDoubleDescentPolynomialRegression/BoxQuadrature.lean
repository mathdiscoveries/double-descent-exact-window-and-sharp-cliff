/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.QuadratureSides

/-!
# A sum of waves against a Gaussian window

Let `T` be entire and at most `A e^{G |y|}` near a real point `x`. The integral of `T(x + t)` times a
Gaussian window times a sum of consecutive waves `e^{2π i (ξ + j) (σ + κ t)}`, `0 ≤ j < J₀`, with
`ξ - 1 ≤ -H` and `H ≤ ξ + J₀`, has at most the absolute value `1/κ` times the sum of `|T|` over the points
where the phase `σ + κ t` is an integer, plus an error that is small if
`τ (2π κ H - G)` is large, where `τ` is the width of the Gaussian, and the interval of integration is long enough. This is the contour argument in
the proof of Lemma 6 of the written proof, with the phase replaced by its linear part.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

theorem norm_cexp_window (τ a b : ℝ) :
    ‖Complex.exp (-(((a : ℂ) + b * Complex.I) ^ 2 / (τ : ℂ) ^ 2))‖ = Real.exp (-((a ^ 2 - b ^ 2) / τ ^ 2)) := by
  rw [Complex.norm_exp]
  congr 1
  rw [← Complex.ofReal_pow, Complex.neg_re, Complex.div_ofReal_re]
  simp [pow_two]

/-- The wave with the frequency `ζ` at the phase `s`. -/
def wave (ζ s : ℝ) : ℂ := Complex.exp ((2 * Real.pi * ζ * s : ℝ) * Complex.I)

theorem norm_wave (ζ s : ℝ) : ‖wave ζ s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem box_integral_le {T : ℂ → ℂ} (hT : Differentiable ℂ T) {x κ σ τ A G ξ H P : ℝ} {k J₀ : ℕ}
    (hκ : 0 < κ) (hτ : 0 < τ) (hk : 1 ≤ k) (h1 : 1 ≤ 2 * τ * κ) (h2 : τ * κ ≤ k) (hA : 0 ≤ A) (hG : 0 ≤ G)
    (hξ1 : ξ - 1 ≤ -H) (hξ2 : H ≤ ξ + J₀) (hξm : ∀ j : ℕ, j ≤ J₀ → |ξ + j| ≤ J₀ + 1)
    (hb : ∀ t y : ℝ, |t| ≤ (k + 2) / κ → |y| ≤ τ →
      ‖T ((x + t : ℝ) + y * Complex.I)‖ ≤ A * Real.exp (G * |y|))
    (hP1 : A * Real.exp (1 + G * τ - 2 * Real.pi * κ * H * τ) ≤ P)
    (hP2 : A * Real.exp (1 + G * τ + 2 * Real.pi * κ * (J₀ + 1) * τ - ((k - 1) / (κ * τ)) ^ 2) ≤ P) :
    ‖∫ t in (-k - Int.fract σ) / κ..(k - Int.fract σ) / κ,
        T ((x + t : ℝ)) * (Real.exp (-(t ^ 2 / τ ^ 2)) : ℝ) *
          ∑ j ∈ Finset.range J₀, wave (ξ + j) (σ + κ * t)‖ ≤
      1 / κ * ∑ i ∈ Finset.range (2 * k + 1), ‖T ((x + (i - k - Int.fract σ) / κ : ℝ))‖ +
        k / κ * (P * (20 + 4 * J₀)) := by
  set d := Int.fract σ with hd
  have hd0 : 0 ≤ d := Int.fract_nonneg σ
  have hd1 : d < 1 := Int.fract_lt_one σ
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hP0 : 0 ≤ P := le_trans (by positivity) hP1
  have hN : ((2 * k + 1 : ℕ) : ℝ) - 1 = 2 * k := by push_cast; ring
  set f : ℂ → ℂ := fun z => T (x + (k * z - d) / κ) *
    Complex.exp (-(((k * z - d) / κ) ^ 2 / (τ : ℂ) ^ 2)) with hf
  have hfd : Differentiable ℂ f := by
    have a1 : Differentiable ℂ fun z : ℂ => (x : ℂ) + (k * z - d) / κ := by fun_prop
    exact (hT.comp a1).mul (by fun_prop)
  have hnf : ∀ X Y : ℝ, ‖f ((X : ℂ) + Y * Complex.I)‖ =
      ‖T ((x + (k * X - d) / κ : ℝ) + ((k * Y / κ : ℝ) : ℂ) * Complex.I)‖ *
        Real.exp (-((((k * X - d) / κ) ^ 2 - (k * Y / κ) ^ 2) / τ ^ 2)) := fun X Y => by
    have a1 : ((k : ℂ) * ((X : ℂ) + Y * Complex.I) - d) / κ =
        (((k * X - d) / κ : ℝ) : ℂ) + ((k * Y / κ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    simp only [hf]
    rw [a1, norm_mul, norm_cexp_window, ← add_assoc, ← Complex.ofReal_add]
  set e := τ * κ / k with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := (div_le_one hk0).2 h2
  have hke : k * e / κ = τ := by
    rw [he]
    field_simp
  have hY : ∀ Y : ℝ, |Y| ≤ e → |k * Y / κ| ≤ τ := fun Y hY => by
    rw [abs_div, abs_mul, abs_of_pos hκ, abs_of_pos hk0, ← hke]
    gcongr
  have hX : ∀ X : ℝ, |X| ≤ 1 + 1 / (2 * k) → |(k * X - d) / κ| ≤ (k + 2) / κ := fun X hX => by
    rw [abs_div, abs_of_pos hκ]
    refine div_le_div_of_nonneg_right ?_ hκ.le
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hk0, abs_of_nonneg hd0]
    have := mul_le_mul_of_nonneg_left hX hk0.le
    have a2 : k * (1 + 1 / (2 * k)) = (k : ℝ) + 1 / 2 := by field_simp
    linarith
  have hwin : ∀ Y : ℝ, |Y| ≤ e → (k * Y / κ) ^ 2 / τ ^ 2 ≤ 1 := fun Y h => by
    rw [div_le_one (by positivity)]
    exact sq_le_sq' (by linarith [(abs_le.1 (hY Y h)).1]) (abs_le.1 (hY Y h)).2
  have hfb : ∀ X Y : ℝ, |X| ≤ 1 + 1 / (2 * k) → |Y| ≤ e → ‖f ((X : ℂ) + Y * Complex.I)‖ ≤
      A * Real.exp (1 + G * τ - ((k * X - d) / κ) ^ 2 / τ ^ 2) := fun X Y h3 h4 => by
    rw [hnf]
    have a1 := hb _ _ (hX X h3) (hY Y h4)
    have a2 : G * |k * Y / κ| ≤ G * τ := mul_le_mul_of_nonneg_left (hY Y h4) hG
    calc _ ≤ A * Real.exp (G * |k * Y / κ|) *
          Real.exp (-((((k * X - d) / κ) ^ 2 - (k * Y / κ) ^ 2) / τ ^ 2)) :=
        mul_le_mul_of_nonneg_right a1 (Real.exp_pos _).le
      _ = A * Real.exp (G * |k * Y / κ| + -((((k * X - d) / κ) ^ 2 - (k * Y / κ) ^ 2) / τ ^ 2)) := by
        rw [mul_assoc, ← Real.exp_add]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA
        rw [sub_div]
        linarith [hwin Y h4]
  have hq := quadrature_of_bounds (n := 2 * k + 1) (by omega) he0 he1 hfd (ξ := ξ) (H := H) (P := P) (C1 := 1)
    J₀ hP0 (by
      rw [hN, he]
      field_simp
      linarith) hξ1 hξ2 hξm (by
      intro X Y h3 h4 t ht0 ht1
      rw [hN] at h3 ht1
      rw [one_mul]
      calc _ ≤ A * Real.exp (1 + G * τ) * Real.exp (-(Real.pi * (2 * k) * H * e)) := by
            refine mul_le_mul ((hfb X Y h3 h4.le).trans ?_) ht1 ht0 (by positivity)
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA
            have : 0 ≤ ((k * X - d) / κ) ^ 2 / τ ^ 2 := by positivity
            linarith
        _ = A * Real.exp (1 + G * τ - 2 * Real.pi * κ * H * τ) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            rw [← hke]
            field_simp
            ring
        _ ≤ P := hP1) (by
      intro X Y h3 h4 h5 ζ hζ
      rw [hN] at h4 ⊢
      have a3 : (k - 1) / (κ * τ) ≤ |(k * X - d) / κ| / τ := by
        rw [abs_div, abs_of_pos hκ, div_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have a4 := abs_sub_abs_le_abs_sub (k * X) d
        rw [abs_mul, abs_of_pos hk0, abs_of_nonneg hd0] at a4
        have := mul_le_mul_of_nonneg_left h3 hk0.le
        linarith
      have a5 : ((k - 1) / (κ * τ)) ^ 2 ≤ ((k * X - d) / κ) ^ 2 / τ ^ 2 := by
        have a6 : 0 ≤ ((k : ℝ) - 1) / (κ * τ) := div_nonneg (by linarith) (by positivity)
        have := pow_le_pow_left₀ a6 a3 2
        rwa [div_pow _ τ, sq_abs] at this
      have a7 : ‖wv (2 * k) ζ ((X : ℂ) + Y * Complex.I)‖ ≤
          Real.exp (2 * Real.pi * κ * (J₀ + 1) * τ) := by
        rw [norm_wv]
        refine Real.exp_le_exp.2 ?_
        have a8 : ((X : ℂ) + Y * Complex.I).im = Y := by simp
        rw [a8]
        have a9 : -(Real.pi * (2 * k) * ζ * Y) ≤ Real.pi * (2 * k) * (|ζ| * |Y|) := by
          rw [← abs_mul]
          have := neg_abs_le (ζ * Y)
          have a10 : 0 ≤ Real.pi * (2 * k) := by positivity
          nlinarith
        refine a9.trans ?_
        have a11 : |ζ| * |Y| ≤ (J₀ + 1) * e := by gcongr
        have := mul_le_mul_of_nonneg_left a11 (by positivity : 0 ≤ Real.pi * (2 * k))
        refine this.trans (le_of_eq ?_)
        rw [← hke]
        field_simp
      calc _ ≤ A * Real.exp (1 + G * τ - ((k * X - d) / κ) ^ 2 / τ ^ 2) *
            Real.exp (2 * Real.pi * κ * (J₀ + 1) * τ) :=
            mul_le_mul (hfb X Y h4 h5) a7 (norm_nonneg _) (by positivity)
        _ = A * Real.exp (1 + G * τ - ((k * X - d) / κ) ^ 2 / τ ^ 2 +
            2 * Real.pi * κ * (J₀ + 1) * τ) := by rw [mul_assoc, ← Real.exp_add]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hA
        _ ≤ P := hP2)
  rw [hN] at hq
  -- the common phase
  set u := wave ξ (⌊σ⌋ - k) with hu
  have hun : ‖u‖ = 1 := norm_wave _ _
  have hph : ∀ z : ℝ, ∑ j ∈ Finset.range J₀, wave (ξ + j) (σ + κ * ((k * z - d) / κ)) =
      u * waveSum (2 * k) ξ J₀ z := fun z => by
    rw [waveSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have b1 : σ + κ * ((k * z - d) / κ) = ⌊σ⌋ + k * z := by
      have : d = σ - ⌊σ⌋ := rfl
      field_simp
      linarith
    rw [b1, hu, wave, wave, wv, ← Complex.exp_add]
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨(⌊σ⌋ - k) * j, ?_⟩
    push_cast
    ring
  have hint : ∫ t in (-k - d) / κ..(k - d) / κ, T ((x + t : ℝ)) * (Real.exp (-(t ^ 2 / τ ^ 2)) : ℝ) *
      ∑ j ∈ Finset.range J₀, wave (ξ + j) (σ + κ * t) =
      (k / κ : ℝ) • (u * ∫ z : ℝ in (-1 : ℝ)..1, f z * waveSum (2 * k) ξ J₀ z) := by
    have c1 := intervalIntegral.smul_integral_comp_mul_sub (a := (-1 : ℝ)) (b := 1)
      (fun t : ℝ => T ((x + t : ℝ)) * (Real.exp (-(t ^ 2 / τ ^ 2)) : ℝ) *
        ∑ j ∈ Finset.range J₀, wave (ξ + j) (σ + κ * t)) (k / κ) (d / κ)
    rw [show (k : ℝ) / κ * -1 - d / κ = (-k - d) / κ by ring,
      show (k : ℝ) / κ * 1 - d / κ = (k - d) / κ by ring] at c1
    rw [← c1, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun z _ => ?_
    rw [show (k : ℝ) / κ * z - d / κ = (k * z - d) / κ by ring, hph z]
    simp only [hf]
    push_cast
    ring
  rw [hint, norm_smul, norm_mul, hun, one_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (k : ℝ) / κ)]
  have hsum : ‖2 / ((2 * k : ℝ) : ℂ) * ∑ i, f (equispaced (2 * k + 1) i : ℝ) *
      wv (2 * k) ξ (equispaced (2 * k + 1) i : ℝ)‖ ≤
      1 / k * ∑ i ∈ Finset.range (2 * k + 1), ‖T ((x + (i - k - d) / κ : ℝ))‖ := by
    rw [norm_mul]
    have c1 : ‖2 / ((2 * k : ℝ) : ℂ)‖ = 1 / k := by
      rw [show (2 : ℂ) / ((2 * k : ℝ) : ℂ) = ((1 / k : ℝ) : ℂ) by push_cast; field_simp,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [c1]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
    rw [← Fin.sum_univ_eq_sum_range (fun i => ‖T ((x + (i - k - d) / κ : ℝ))‖)]
    refine Finset.sum_le_sum fun i _ => ?_
    have c2 := hnf (equispaced (2 * k + 1) i) 0
    have c3 : (k * equispaced (2 * k + 1) i - d) / κ = ((i : ℕ) - k - d) / κ := by
      rw [equispaced, hN]
      field_simp
      ring
    rw [c3] at c2
    simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_zero, zero_div] at c2
    have c4 : ‖wv (2 * k) ξ (equispaced (2 * k + 1) i : ℝ)‖ = 1 := by
      rw [norm_wv]
      simp
    rw [norm_mul, c4, mul_one, c2]
    refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ ((((i : ℕ) : ℝ) - k - d) / κ) ^ 2 / τ ^ 2 := by positivity
    simpa using this
  have hfin := (norm_le_norm_sub_add _ (2 / ((2 * k : ℝ) : ℂ) * ∑ i,
    f (equispaced (2 * k + 1) i : ℝ) * wv (2 * k) ξ (equispaced (2 * k + 1) i : ℝ))).trans (add_le_add hq hsum)
  refine (mul_le_mul_of_nonneg_left hfin (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

end

end ExponentialWindow
