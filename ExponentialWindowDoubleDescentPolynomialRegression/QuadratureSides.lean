/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Quadrature

/-!
# The error of the quadrature identity

The difference between the integral of an entire function against a sum of waves over `[-1, 1]` and the
sum over the lattice points is bounded by values of the function on the sides of a rectangle. Adapted from
the Lean package of our earlier result on equispaced nodes.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

theorem norm_wv_div_le {N ξ : ℝ} {z : ℂ} (h : 1 ≤ N * |z.im|) :
    ‖wv N ξ z / (wv N 1 z - 1)‖ ≤ 2 * ‖wv N ξ z‖ ∧
      ‖wv N ξ z / (wv N 1 z - 1)‖ ≤ 2 * ‖wv N (ξ - 1) z‖ := by
  obtain ⟨h1, h2⟩ := two_le_norm_wv_sub_one h
  have h0 : 0 < ‖wv N 1 z - 1‖ := by linarith
  have hw : 0 < ‖wv N 1 z‖ := by rw [norm_wv]; exact Real.exp_pos _
  rw [norm_div]
  constructor
  · rw [div_le_iff₀ h0]
    nlinarith [norm_nonneg (wv N ξ z)]
  · have h3 : ‖wv N ξ z‖ = ‖wv N (ξ - 1) z‖ * ‖wv N 1 z‖ := by
      rw [← norm_mul, ← wv_add, sub_add_cancel]
    rw [div_le_iff₀ h0, h3]
    nlinarith [norm_nonneg (wv N (ξ - 1) z)]

/-- The estimate from pointwise bounds on the sides of the rectangle. -/
theorem quadrature_of_bounds {n : ℕ} (hn : 2 ≤ n) {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) {f : ℂ → ℂ}
    (hfd : Differentiable ℂ f) {ξ H P C1 : ℝ} (J₀ : ℕ) (hP0 : 0 ≤ P)
    (hNe : 1 ≤ ((n : ℝ) - 1) * e) (hξ1 : ξ - 1 ≤ -H) (hξ2 : H ≤ ξ + J₀)
    (hξm : ∀ j : ℕ, j ≤ J₀ → |ξ + j| ≤ J₀ + 1)
    (hhor : ∀ x y : ℝ, |x| ≤ 1 + 1 / ((n : ℝ) - 1) → |y| = e → ∀ t : ℝ, 0 ≤ t →
      t ≤ Real.exp (-(Real.pi * ((n : ℝ) - 1) * H * e)) →
        ‖f ((x : ℂ) + y * Complex.I)‖ * t ≤ C1 * P)
    (hside : ∀ x y : ℝ, 1 ≤ |x| → |x| ≤ 1 + 1 / ((n : ℝ) - 1) → |y| ≤ e → ∀ ζ : ℝ,
      |ζ| ≤ J₀ + 1 → ‖f ((x : ℂ) + y * Complex.I)‖ *
        ‖wv ((n : ℝ) - 1) ζ ((x : ℂ) + y * Complex.I)‖ ≤ P) :
    ‖(∫ x : ℝ in (-1 : ℝ)..1, f x * waveSum ((n : ℝ) - 1) ξ J₀ x) -
      2 / (((n : ℝ) - 1 : ℝ) : ℂ) * ∑ i, f (equispaced n i : ℝ) * wv ((n : ℝ) - 1) ξ (equispaced n i : ℝ)‖ ≤
        P * (16 * C1 + 4 + 4 * J₀) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hid := quadrature_identity hn he0 hfd ξ J₀
  set N := (n : ℝ) - 1 with hN
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hNinv0 : 0 < 1 / N := by positivity
  have hNinv1 : 1 / N ≤ 1 := by rw [div_le_one hN0]; exact hN1
  set L := -1 - 1 / N with hL
  set R := 1 + 1 / N with hR
  set F : ℂ → ℂ := fun z => f z * waveSum N ξ J₀ z with hF
  have hFc : Continuous F := hfd.continuous.mul (differentiable_waveSum N ξ J₀).continuous
  have him : ∀ x y : ℝ, ((x : ℂ) + y * Complex.I).im = y := fun x y => by simp
  have hC1P : 0 ≤ C1 * P := (by positivity : 0 ≤ ‖f ((0 : ℝ) + e * Complex.I)‖ * 0).trans
    (hhor 0 e (by rw [abs_zero]; positivity) (abs_of_pos he0) 0 le_rfl (Real.exp_pos _).le)
  have hFb : ∀ x y : ℝ, 1 ≤ |x| → |x| ≤ 1 + 1 / N → |y| ≤ e →
      ‖F ((x : ℂ) + y * Complex.I)‖ ≤ J₀ * P := fun x y h1 h2 h3 => by
    simp only [hF]
    rw [norm_mul, waveSum]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ P fun j hj => ?_).trans (le_of_eq (by simp))
    exact hside x y h1 h2 h3 _ (hξm j (Finset.mem_range.1 hj).le)
  have hDside : ∀ x y : ℝ, (∃ k : ℤ, x = -1 + (2 * k + 1) / N) → 1 ≤ |x| → |x| ≤ 1 + 1 / N →
      |y| ≤ e → ‖f ((x : ℂ) + y * Complex.I) * wv N ξ ((x : ℂ) + y * Complex.I) /
        (wv N 1 ((x : ℂ) + y * Complex.I) - 1)‖ ≤ P := fun x y ⟨k, hk⟩ h1 h2 h3 => by
    have h4 := one_le_norm_wv_side hN0 hk y
    rw [norm_div, norm_mul]
    refine (div_le_self (by positivity) h4).trans ?_
    refine hside x y h1 h2 h3 _ ?_
    simpa using hξm 0 (Nat.zero_le _)
  have hLabs : |L| = 1 + 1 / N := by rw [hL, abs_of_neg (by linarith)]; ring
  have hRabs : |R| = 1 + 1 / N := by rw [hR, abs_of_pos (by linarith)]
  have hLk : ∃ k : ℤ, L = -1 + (2 * k + 1) / N := ⟨-1, by rw [hL]; push_cast; ring⟩
  have hRk : ∃ k : ℤ, R = -1 + (2 * k + 1) / N := ⟨(n : ℤ) - 1, by
    rw [hR]; push_cast; rw [← hN]; field_simp; ring⟩
  have hLR : L ≤ R := by rw [hL, hR]; linarith
  have habs : ∀ x ∈ Set.uIoc L R, |x| ≤ 1 + 1 / N := fun x hx => by
    rw [Set.uIoc_of_le hLR] at hx
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  -- the six pieces
  have b1 : ‖∫ x : ℝ in L..R, f (x + (e : ℂ) * Complex.I) *
      wv N (ξ + J₀) (x + (e : ℂ) * Complex.I) / (wv N 1 (x + (e : ℂ) * Complex.I) - 1)‖ ≤
      2 * (C1 * P) * 4 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * (C1 * P))
      fun x hx => ?_).trans ?_
    · have h1 := (norm_wv_div_le (N := N) (ξ := ξ + J₀) (z := (x : ℂ) + (e : ℂ) * Complex.I)
        (by rw [him, abs_of_pos he0]; exact hNe)).1
      have h2 := hhor x e (habs x hx) (abs_of_pos he0) _
        (norm_nonneg (wv N (ξ + J₀) ((x : ℂ) + (e : ℂ) * Complex.I))) (by
          rw [norm_wv, him]
          refine Real.exp_le_exp.2 (neg_le_neg ?_)
          gcongr)
      rw [mul_div_assoc, norm_mul]
      calc _ ≤ ‖f ((x : ℂ) + (e : ℂ) * Complex.I)‖ *
            (2 * ‖wv N (ξ + J₀) ((x : ℂ) + (e : ℂ) * Complex.I)‖) := by gcongr
        _ ≤ _ := by linarith
    · rw [abs_of_nonneg (by linarith)]
      gcongr
      rw [hL, hR]; linarith
  have b2 : ‖∫ x : ℝ in L..R, f (x + ((-e : ℝ) : ℂ) * Complex.I) *
      wv N ξ (x + ((-e : ℝ) : ℂ) * Complex.I) /
        (wv N 1 (x + ((-e : ℝ) : ℂ) * Complex.I) - 1)‖ ≤ 2 * (C1 * P) * 4 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * (C1 * P))
      fun x hx => ?_).trans ?_
    · have h1 := (norm_wv_div_le (N := N) (ξ := ξ) (z := (x : ℂ) + ((-e : ℝ) : ℂ) * Complex.I)
        (by rw [him, abs_neg, abs_of_pos he0]; exact hNe)).2
      have h2 := hhor x (-e) (habs x hx) (by rw [abs_neg, abs_of_pos he0]) _
        (norm_nonneg (wv N (ξ - 1) ((x : ℂ) + ((-e : ℝ) : ℂ) * Complex.I))) (by
          rw [norm_wv, him]
          refine Real.exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_left hξ1 (by positivity : 0 ≤ Real.pi * N * e)
          linarith)
      rw [mul_div_assoc, norm_mul]
      calc _ ≤ ‖f ((x : ℂ) + ((-e : ℝ) : ℂ) * Complex.I)‖ *
            (2 * ‖wv N (ξ - 1) ((x : ℂ) + ((-e : ℝ) : ℂ) * Complex.I)‖) := by gcongr
        _ ≤ _ := by linarith
    · rw [abs_of_nonneg (by linarith)]
      gcongr
      rw [hL, hR]; linarith
  have hyabs : ∀ y ∈ Set.uIoc (-e) e, |y| ≤ e := fun y hy => by
    rw [Set.uIoc_of_le (by linarith)] at hy; exact abs_le.2 ⟨hy.1.le, hy.2⟩
  have hyabs' : ∀ y ∈ Set.uIoc 0 e, |y| ≤ e := fun y hy => by
    rw [Set.uIoc_of_le he0.le] at hy; exact abs_le.2 ⟨by linarith [hy.1], hy.2⟩
  have b3 : ∀ X : ℝ, (∃ k : ℤ, X = -1 + (2 * k + 1) / N) → |X| = 1 + 1 / N →
      ‖Complex.I * ∫ y : ℝ in (-e)..e, f (X + y * Complex.I) * wv N ξ (X + y * Complex.I) /
        (wv N 1 (X + y * Complex.I) - 1)‖ ≤ P * 2 := fun X hX1 hX2 => by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := P) fun y hy =>
      hDside X y hX1 (by linarith) hX2.le (hyabs y hy)).trans ?_
    rw [abs_of_nonneg (by linarith)]
    gcongr; linarith
  have b4 : ∀ X : ℝ, |X| = 1 + 1 / N →
      ‖Complex.I * ∫ y : ℝ in (0 : ℝ)..e, F (X + y * Complex.I)‖ ≤ J₀ * P * 1 := fun X hX2 => by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := J₀ * P) fun y hy =>
      hFb X y (by linarith) hX2.le (hyabs' y hy)).trans ?_
    rw [abs_of_nonneg (by linarith)]
    gcongr; linarith
  -- the two ends of the real segment
  have hreal : ∀ x : ℝ, F (x : ℂ) = F ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := fun x => by simp
  have b5 : ‖∫ x : ℝ in L..(-1 : ℝ), F x‖ ≤ J₀ * P * 1 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := J₀ * P) fun x hx => ?_).trans
      ?_
    · rw [Set.uIoc_of_le (by linarith)] at hx
      rw [hreal]
      have : |x| = -x := abs_of_neg (by linarith [hx.2])
      exact hFb x 0 (by linarith [hx.2]) (by linarith [hx.1]) (by simpa using he0.le)
    · gcongr
      rw [abs_of_nonneg (by linarith)]; linarith
  have b6 : ‖∫ x : ℝ in (1 : ℝ)..R, F x‖ ≤ J₀ * P * 1 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := J₀ * P) fun x hx => ?_).trans
      ?_
    · rw [Set.uIoc_of_le (by linarith)] at hx
      rw [hreal]
      have : |x| = x := abs_of_pos (by linarith [hx.1])
      exact hFb x 0 (by linarith [hx.1]) (by linarith [hx.2]) (by simpa using he0.le)
    · gcongr
      rw [abs_of_nonneg (by linarith)]; linarith
  have hii : ∀ u v : ℝ, IntervalIntegrable (fun x : ℝ => F x) volume u v := fun u v =>
    (hFc.comp Complex.continuous_ofReal).intervalIntegrable _ _
  have hsplit : ∫ x : ℝ in (-1 : ℝ)..1, F x = (∫ x : ℝ in L..R, F x) -
      (∫ x : ℝ in L..(-1 : ℝ), F x) - ∫ x : ℝ in (1 : ℝ)..R, F x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii L (-1)) (hii (-1) R),
      ← intervalIntegral.integral_add_adjacent_intervals (hii (-1) 1) (hii 1 R)]
    ring
  simp only at hid
  change ‖(∫ x : ℝ in (-1 : ℝ)..1, F x) - 2 / (N : ℂ) *
    ∑ i, f (equispaced n i : ℝ) * wv N ξ (equispaced n i : ℝ)‖ ≤ _
  have hfinal : (∫ x : ℝ in (-1 : ℝ)..1, F x) - 2 / (N : ℂ) *
      ∑ i, f (equispaced n i : ℝ) * wv N ξ (equispaced n i : ℝ) =
      ((∫ x : ℝ in L..R, F x) - 2 / (N : ℂ) * ∑ i, f (equispaced n i : ℝ) * wv N ξ (equispaced n i : ℝ)) -
        (∫ x : ℝ in L..(-1 : ℝ), F x) - ∫ x : ℝ in (1 : ℝ)..R, F x := by
    rw [hsplit]; ring
  rw [hfinal, hid]
  have b3R := b3 R hRk hRabs
  have b3L := b3 L hLk hLabs
  have b4R := b4 R hRabs
  have b4L := b4 L hLabs
  refine (norm_sub_le_of_le (norm_sub_le_of_le (norm_add_le_of_le (norm_sub_le_of_le
    (norm_add_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le b1 b2) b3R) b3L) b4R) b4L) b5)
      b6).trans (le_of_eq ?_)
  ring

end ExponentialWindow
