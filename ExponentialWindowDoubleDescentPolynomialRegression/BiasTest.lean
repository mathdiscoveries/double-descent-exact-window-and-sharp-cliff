/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.BiasTools
public import ExponentialWindowDoubleDescentPolynomialRegression.GoodFreq
public import ExponentialWindowDoubleDescentPolynomialRegression.Jackson

/-!
# The test polynomial for the lower bound of the bias

The bias is the squared norm of the projection of `f` to the null polynomials, hence at least
`2⟨f, y⟩ - ‖y‖²` for every null polynomial `y`. The test polynomial is `y = q (a E₁ + b E₂)`, where `a, b`
are the null polynomials of Lemma 7 at a frequency `ξ` near `0`, and `E₁, E₂` are polynomials close to
the cosine and the sine of `2π ξ t`, which exist with a small degree by Jackson's theorem.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

variable {r : ℝ → ℝ} {α β : ℝ}

theorem re_wave_neg_mul (ξ s : ℝ) (v : ℂ) :
    (wave (-ξ) s * v).re = Real.cos (2 * Real.pi * ξ * s) * v.re + Real.sin (2 * Real.pi * ξ * s) * v.im := by
  have h : wave (-ξ) s = ((Real.cos (2 * Real.pi * ξ * s) : ℝ) : ℂ) - ((Real.sin (2 * Real.pi * ξ * s) : ℝ) : ℂ) * Complex.I := by
    rw [wave, show 2 * Real.pi * -ξ * s = -(2 * Real.pi * ξ * s) by ring, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [h, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im]
  ring

theorem test_pointwise {c s re im A B E1 E2 e ψ q Q : ℝ} (hc : |c| ≤ 1) (hs : |s| ≤ 1) (hre : |re| ≤ 2) (him : |im| ≤ 2)
    (h1 : |E1 - c| ≤ e) (h2 : |E2 - s| ≤ e) (he : e ≤ 1) (hq : |q| ≤ Q) :
    (q * (A * E1 + B * E2) - q * ψ * (c * re + s * im)) ^ 2 ≤
      16 * Q ^ 2 * (((ψ * re - A) ^ 2 + (ψ * im - B) ^ 2) + 8 * e ^ 2 * ψ ^ 2) := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans h1
  have hE : ∀ {E c : ℝ}, |c| ≤ 1 → |E - c| ≤ e → E ^ 2 ≤ 4 := fun {E c} hc h => by
    have h3 : |E| ≤ 2 := by
      have := abs_add_le (E - c) c
      rw [sub_add_cancel] at this
      linarith
    nlinarith [sq_abs E, abs_nonneg E]
  have hE1 := hE hc h1
  have hE2 := hE hs h2
  have hsq : ∀ {a b : ℝ}, |a| ≤ b → a ^ 2 ≤ b ^ 2 := fun {a b} h => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hq2 := hsq hq
  have e1 := hsq h1
  have e2 := hsq h2
  have r1 := hsq hre
  have r2 := hsq him
  set D1 := ψ * re - A with hD1
  set D2 := ψ * im - B with hD2
  have h3 : q * (A * E1 + B * E2) - q * ψ * (c * re + s * im) =
      q * (-(D1 * E1) + -(D2 * E2) + ψ * re * (E1 - c) + ψ * im * (E2 - s)) := by
    rw [hD1, hD2]; ring
  have h4 : (-(D1 * E1) + -(D2 * E2) + ψ * re * (E1 - c) + ψ * im * (E2 - s)) ^ 2 ≤
      4 * ((D1 * E1) ^ 2 + (D2 * E2) ^ 2 + (ψ * re * (E1 - c)) ^ 2 + (ψ * im * (E2 - s)) ^ 2) := by
    nlinarith [sq_nonneg (-(D1 * E1) - -(D2 * E2)), sq_nonneg (-(D1 * E1) - ψ * re * (E1 - c)),
      sq_nonneg (-(D1 * E1) - ψ * im * (E2 - s)), sq_nonneg (-(D2 * E2) - ψ * re * (E1 - c)),
      sq_nonneg (-(D2 * E2) - ψ * im * (E2 - s)), sq_nonneg (ψ * re * (E1 - c) - ψ * im * (E2 - s))]
  have h5 : (D1 * E1) ^ 2 ≤ D1 ^ 2 * 4 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hE1 (sq_nonneg _)
  have h6 : (D2 * E2) ^ 2 ≤ D2 ^ 2 * 4 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hE2 (sq_nonneg _)
  have h7 : ∀ {t d : ℝ}, t ^ 2 ≤ 2 ^ 2 → d ^ 2 ≤ e ^ 2 → (ψ * t * d) ^ 2 ≤ ψ ^ 2 * 2 ^ 2 * e ^ 2 := fun {t d} a b => by
    rw [mul_pow, mul_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left a (sq_nonneg _)) b (sq_nonneg _) (by positivity)
  have h8 := h7 r1 e1
  have h9 := h7 r2 e2
  rw [h3, mul_pow]
  calc q ^ 2 * (-(D1 * E1) + -(D2 * E2) + ψ * re * (E1 - c) + ψ * im * (E2 - s)) ^ 2
      ≤ Q ^ 2 * (16 * ((D1 ^ 2 + D2 ^ 2) + 8 * e ^ 2 * ψ ^ 2)) :=
        mul_le_mul hq2 (h4.trans (by nlinarith [mul_nonneg (sq_nonneg ψ) (sq_nonneg e)])) (sq_nonneg _) (sq_nonneg _)
    _ = _ := by ring

theorem le_two_mul_sub {X : Type*} [MeasurableSpace X] {ν : Measure X} {f y Y : X → ℝ} (hf : MemLp f 2 ν)
    (hy : MemLp y 2 ν) (hY : MemLp Y 2 ν) {δ : ℝ} (hδ : 0 < δ) :
    ∫ θ, f θ ^ 2 ∂ν - (1 + δ) * ∫ θ, (f θ - Y θ) ^ 2 ∂ν - (1 + 1 / δ) * ∫ θ, (y θ - Y θ) ^ 2 ∂ν ≤
      ∫ θ, (2 * (y θ * f θ) - y θ ^ 2) ∂ν := by
  have i1 := hf.integrable_sq
  have i2 : Integrable (fun θ => (f θ - Y θ) ^ 2) ν := (hf.sub hY).integrable_sq
  have i3 : Integrable (fun θ => (y θ - Y θ) ^ 2) ν := (hy.sub hY).integrable_sq
  have i4 : Integrable (fun θ => 2 * (y θ * f θ) - y θ ^ 2) ν :=
    ((memLp_mul_integrable hy hf).const_mul 2).sub hy.integrable_sq
  have i5 : Integrable (fun θ => f θ ^ 2 - (1 + δ) * (f θ - Y θ) ^ 2) ν := i1.sub (i2.const_mul _)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub i1 (i2.const_mul _),
    ← integral_sub i5 (i3.const_mul _)]
  refine integral_mono (i5.sub (i3.const_mul _)) i4 fun θ => ?_
  change f θ ^ 2 - (1 + δ) * (f θ - Y θ) ^ 2 - (1 + 1 / δ) * (y θ - Y θ) ^ 2 ≤ 2 * (y θ * f θ) - y θ ^ 2
  have h1 : 0 ≤ (δ * (f θ - Y θ) + (y θ - Y θ)) ^ 2 / δ := by positivity
  have h2 : (δ * (f θ - Y θ) + (y θ - Y θ)) ^ 2 / δ =
      δ * (f θ - Y θ) ^ 2 + 2 * (f θ - Y θ) * (y θ - Y θ) + 1 / δ * (y θ - Y θ) ^ 2 := by
    field_simp
    ring
  nlinarith

variable (hr : IsDesign r) (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β)
include hr

theorem tph_lipschitz {G : ℝ} (hG : ∀ θ, adens r θ ≤ G) {s t : ℝ} (hs : s ∈ Set.Icc 0 Real.pi)
    (ht : t ∈ Set.Icc 0 Real.pi) : |tph r s - tph r t| ≤ G * |s - t| := by
  wlog hst : s < t generalizing s t
  · rcases eq_or_lt_of_le (not_lt.1 hst) with h | h
    · rw [h]; simp
    · rw [abs_sub_comm, abs_sub_comm s]; exact this ht hs h
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope (tph r) (adens r) hst (continuous_tph hr).continuousOn
    fun u hu => hasDerivAt_tph hr ⟨hs.1.trans_lt hu.1, hu.2.trans_le ht.2⟩
  have hc' : c ∈ Set.Ioo 0 Real.pi := ⟨hs.1.trans_lt hc.1, hc.2.trans_le ht.2⟩
  have h1 : tph r t - tph r s = adens r c * (t - s) := by
    rw [h, div_mul_cancel₀ _ (by linarith)]
  rw [abs_sub_comm, h1, abs_sub_comm s, abs_mul, abs_of_pos (adens_pos hr hc')]
  exact mul_le_mul_of_nonneg_right (hG c) (abs_nonneg _)

/-- Polynomials of a small degree close to the cosine and the sine of `2π ξ t`. -/
theorem exists_trig_approx {G : ℝ} (hG0 : 0 < G) (hG : ∀ θ, adens r θ ≤ G) (closed : Bool) {n : ℕ} (hn : 2 ≤ n)
    (ξ : ℝ) {m : ℕ} (hm : 1 ≤ m) : ∃ E1 E2 : ℝ[X], E1.degree < ((2 * m : ℕ) : WithBot ℕ) ∧
      E2.degree < ((2 * m : ℕ) : WithBot ℕ) ∧ ∀ θ ∈ Set.Icc 0 Real.pi,
        |trv E1 θ - Real.cos (2 * Real.pi * ξ * phs r closed n θ)| ≤ 4 * Real.pi ^ 5 * (2 * Real.pi * |ξ| * n * G) / m ∧
        |trv E2 θ - Real.sin (2 * Real.pi * ξ * phs r closed n θ)| ≤ 4 * Real.pi ^ 5 * (2 * Real.pi * |ξ| * n * G) / m := by
  have hpi := Real.pi_pos
  have hN := levN_bounds closed n
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hph : Continuous fun θ => 2 * Real.pi * ξ * phs r closed n θ := by
    simp only [phs_eq]
    exact ((((continuous_tph hr).const_mul _).sub continuous_const)).const_mul _
  have hL : ∀ s ∈ Set.Icc 0 Real.pi, ∀ t ∈ Set.Icc 0 Real.pi,
      |2 * Real.pi * ξ * phs r closed n s - 2 * Real.pi * ξ * phs r closed n t| ≤ 2 * Real.pi * |ξ| * n * G * |s - t| := by
    intro s hs t ht
    have h1 := tph_lipschitz hr hG hs ht
    rw [phs_eq, phs_eq, show 2 * Real.pi * ξ * (levN closed n * tph r s - shf closed) -
      2 * Real.pi * ξ * (levN closed n * tph r t - shf closed) = 2 * Real.pi * ξ * (levN closed n * (tph r s - tph r t)) by ring,
      abs_mul, abs_mul, abs_mul (levN closed n), abs_of_pos (by positivity : 0 < 2 * Real.pi),
      abs_of_nonneg (by linarith : 0 ≤ levN closed n)]
    calc 2 * Real.pi * |ξ| * (levN closed n * |tph r s - tph r t|)
        ≤ 2 * Real.pi * |ξ| * (n * (G * |s - t|)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul hN.2 h1 (abs_nonneg _) (by linarith)
      _ = _ := by ring
  obtain ⟨E1, a1, a2⟩ := jackson (Real.continuous_cos.comp hph) (K := 2 * Real.pi * |ξ| * n * G) (by positivity)
    (fun s hs t ht => (Real.abs_cos_sub_cos_le _ _).trans (hL s hs t ht)) hm
  obtain ⟨E2, b1, b2⟩ := jackson (Real.continuous_sin.comp hph) (K := 2 * Real.pi * |ξ| * n * G) (by positivity)
    (fun s hs t ht => (Real.abs_sin_sub_sin_le _ _).trans (hL s hs t ht)) hm
  exact ⟨E1, E2, a1, b1, fun θ hθ => ⟨a2 θ hθ, b2 θ hθ⟩⟩

include hα hβ

/-- The lower bound of the bias by one test polynomial. -/
theorem bias_ge_test {φ : ℕ → ℝ[X]} (hφ : IsOrthonormal (jacobi α β) φ) {closed : Bool} {n p p' m : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : IsNodes r closed n x) (hnp : n ≤ p) {f : ℝ[X]} (hf : f.degree < p) {q E1 E2 a b : ℝ[X]}
    (hdeg : q.natDegree + p' + 2 * m ≤ p) (hE1 : E1.degree < ((2 * m : ℕ) : WithBot ℕ))
    (hE2 : E2.degree < ((2 * m : ℕ) : WithBot ℕ)) (ha : IsNull x p' a) (hb : IsNull x p' b) {ξ e Q ε : ℝ} (he : e ≤ 1)
    (hE : ∀ θ ∈ Set.Icc 0 Real.pi, |trv E1 θ - Real.cos (2 * Real.pi * ξ * phs r closed n θ)| ≤ e ∧
      |trv E2 θ - Real.sin (2 * Real.pi * ξ * phs r closed n θ)| ≤ e)
    (hQ : ∀ θ, |trv q θ| ≤ Q) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 angM) (hψ1 : ∫ θ, ψ θ ^ 2 ∂angM ≤ 1) {v : ℝ → ℂ}
    (hv : AEStronglyMeasurable v angM) (hv2 : ∀ θ, ‖v θ‖ ≤ 2)
    (hab : ∫ θ, ((ψ θ * (v θ).re - hatf α β a θ) ^ 2 + (ψ θ * (v θ).im - hatf α β b θ) ^ 2) ∂angM ≤ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    ∫ θ, hatf α β f θ ^ 2 ∂angM - (1 + δ) * ∫ θ, (hatf α β f θ - trv q θ * ψ θ * (wave (-ξ) (phs r closed n θ) * v θ).re) ^ 2 ∂angM -
      (1 + 1 / δ) * (16 * Q ^ 2 * (ε + 8 * e ^ 2)) ≤ bias (jacobi α β) φ x p f := by
  obtain ⟨w, hw, h2, h3⟩ := residual_props hr hα hβ hφ hn hx hnp hf
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans (hQ 0)
  have hdeg' : ∀ {c E : ℝ[X]}, IsNull x p' c → E.degree < ((2 * m : ℕ) : WithBot ℕ) → (q * (c * E)).degree < p :=
    fun {c E} hc hE => by
      by_cases h0 : q * (c * E) = 0
      · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
      have hq0 : q ≠ 0 := left_ne_zero_of_mul h0
      have hcE := right_ne_zero_of_mul h0
      have hc0 : c ≠ 0 := left_ne_zero_of_mul hcE
      have hE0 : E ≠ 0 := right_ne_zero_of_mul hcE
      rw [← natDegree_lt_iff_degree_lt h0, natDegree_mul hq0 hcE, natDegree_mul hc0 hE0]
      have h4 := (natDegree_lt_iff_degree_lt hc0).2 hc.1
      have h5 := (natDegree_lt_iff_degree_lt hE0).2 hE
      omega
  set y : ℝ[X] := q * (a * E1) + q * (b * E2) with hy
  have hyn : IsNull x p y := by
    refine ⟨(degree_add_le _ _).trans_lt (max_lt (hdeg' ha hE1) (hdeg' hb hE2)), fun i => ?_⟩
    rw [hy, eval_add, eval_mul, eval_mul, eval_mul, eval_mul, ha.2 i, hb.2 i]
    ring
  have hyh : ∀ θ, hatf α β y θ = trv q θ * (hatf α β a θ * trv E1 θ + hatf α β b θ * trv E2 θ) := fun θ => by
    simp only [hatf, trv, hy, eval_add, eval_mul]
    ring
  have hzb : ∀ θ, |(wave (-ξ) (phs r closed n θ) * v θ).re| ≤ 2 := fun θ =>
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_wave, one_mul]; exact hv2 θ)
  have hcph : Continuous fun θ => phs r closed n θ := by
    simp only [phs_eq]
    exact ((continuous_tph hr).const_mul _).sub continuous_const
  have hcw : Continuous fun θ => wave (-ξ) (phs r closed n θ) := by
    unfold wave
    fun_prop
  have hcq : Continuous (trv q) := q.continuous.comp Real.continuous_cos
  set Y : ℝ → ℝ := fun θ => trv q θ * ψ θ * (wave (-ξ) (phs r closed n θ) * v θ).re with hYd
  have hY : MemLp Y 2 angM := by
    refine hψ.of_le_mul (c := Q * 2) ((hcq.aestronglyMeasurable.mul hψ.aestronglyMeasurable).mul
      (Complex.continuous_re.comp_aestronglyMeasurable (hcw.aestronglyMeasurable.mul hv))) (Eventually.of_forall fun θ => ?_)
    rw [hYd]
    simp only [norm_mul, Real.norm_eq_abs]
    calc |trv q θ| * |ψ θ| * |(wave (-ξ) (phs r closed n θ) * v θ).re| ≤ Q * |ψ θ| * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hQ θ) (abs_nonneg _)) (hzb θ) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hfh := memLp_hatf hα hβ f
  have hyL := memLp_hatf hα hβ y
  have key := le_two_mul_sub hfh hyL hY hδ
  have hwL := memLp_hatf hα hβ w
  have h4 : ∫ θ, (2 * (hatf α β y θ * hatf α β f θ) - hatf α β y θ ^ 2) ∂angM ≤ bias (jacobi α β) φ x p f := by
    rw [integral_sub ((memLp_mul_integrable hyL hfh).const_mul 2) hyL.integrable_sq, integral_const_mul, h3 y hyn,
      ← integral_const_mul, ← integral_sub ((memLp_mul_integrable hyL hwL).const_mul 2) hyL.integrable_sq, h2,
      normSq_eq_integral hα hβ]
    refine integral_mono (((memLp_mul_integrable hyL hwL).const_mul 2).sub hyL.integrable_sq) hwL.integrable_sq fun θ => ?_
    change 2 * (hatf α β y θ * hatf α β w θ) - hatf α β y θ ^ 2 ≤ hatf α β w θ ^ 2
    nlinarith [sq_nonneg (hatf α β y θ - hatf α β w θ)]
  have hre : AEStronglyMeasurable (fun θ => (v θ).re) angM := Complex.continuous_re.comp_aestronglyMeasurable hv
  have him : AEStronglyMeasurable (fun θ => (v θ).im) angM := Complex.continuous_im.comp_aestronglyMeasurable hv
  have hψv : ∀ {g : ℝ → ℝ}, AEStronglyMeasurable g angM → (∀ θ, |g θ| ≤ 2) → MemLp (fun θ => ψ θ * g θ) 2 angM := fun hg hg2 =>
    hψ.of_le_mul (c := 2) (hψ.aestronglyMeasurable.mul hg) (Eventually.of_forall fun θ => by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hg2 θ) (norm_nonneg _))
  have hreb : ∀ θ, |(v θ).re| ≤ 2 := fun θ => (Complex.abs_re_le_norm _).trans (hv2 θ)
  have himb : ∀ θ, |(v θ).im| ≤ 2 := fun θ => (Complex.abs_im_le_norm _).trans (hv2 θ)
  have hI1 : Integrable (fun θ => (ψ θ * (v θ).re - hatf α β a θ) ^ 2 + (ψ θ * (v θ).im - hatf α β b θ) ^ 2) angM :=
    ((hψv hre hreb).sub (memLp_hatf hα hβ a)).integrable_sq.add ((hψv him himb).sub (memLp_hatf hα hβ b)).integrable_sq
  have hI2 : Integrable (fun θ => 8 * e ^ 2 * ψ θ ^ 2) angM := hψ.integrable_sq.const_mul _
  have h5 : ∫ θ, (hatf α β y θ - Y θ) ^ 2 ∂angM ≤ 16 * Q ^ 2 * (ε + 8 * e ^ 2) := by
    calc ∫ θ, (hatf α β y θ - Y θ) ^ 2 ∂angM ≤ ∫ θ, 16 * Q ^ 2 * (((ψ θ * (v θ).re - hatf α β a θ) ^ 2 +
          (ψ θ * (v θ).im - hatf α β b θ) ^ 2) + 8 * e ^ 2 * ψ θ ^ 2) ∂angM := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun θ => sq_nonneg _) ((hI1.add hI2).const_mul _)
            (ae_angM.2 (Eventually.of_forall fun θ hθ => ?_))
          obtain ⟨c1, c2⟩ := hE θ (Set.Ioo_subset_Icc_self hθ)
          change (hatf α β y θ - trv q θ * ψ θ * (wave (-ξ) (phs r closed n θ) * v θ).re) ^ 2 ≤ _
          rw [hyh, re_wave_neg_mul]
          exact test_pointwise (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) (hreb θ) (himb θ) c1 c2 he (hQ θ)
      _ = 16 * Q ^ 2 * (∫ θ, ((ψ θ * (v θ).re - hatf α β a θ) ^ 2 + (ψ θ * (v θ).im - hatf α β b θ) ^ 2) ∂angM +
          8 * e ^ 2 * ∫ θ, ψ θ ^ 2 ∂angM) := by
          rw [integral_const_mul, integral_add hI1 hI2, integral_const_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (add_le_add hab ?_) (by positivity)
          exact mul_le_of_le_one_right (by positivity) hψ1
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 1 + 1 / δ by positivity)
  linarith

/-- The limit of the squared distance of `f` to the leading part of the test polynomials. -/
theorem dist_test_eventually {γ : ℝ} (hγ : 1 ≤ γ) {ξ : ℝ} (hξ : ∀ᵐ θ ∂angM, AdmF ξ (mrat r γ θ)) (f q : ℝ[X]) {Q : ℝ}
    (hQ : ∀ θ, |trv q θ| ≤ Q) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 angM) (closed : Bool) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      ∫ θ, (hatf α β f θ - trv q θ * ψ θ *
        (wave (-ξ) (phs r closed n θ) * vmul ξ (mrat r γ θ) (phs r closed n θ)).re) ^ 2 ∂angM ≤
      ∫ θ, hatf α β f θ ^ 2 ∂angM - ∫ θ, hatf α β f θ ^ 2 * dfac ξ (mrat r γ θ) ∂angM +
        ∫ θ, (hatf α β f θ - trv q θ * ψ θ) ^ 2 ∂angM + ε := by
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans (hQ 0)
  obtain ⟨hm, -⟩ := mrat_facts hr hγ
  have hfh := memLp_hatf hα hβ f
  have hcq : Continuous (trv q) := q.continuous.comp Real.continuous_cos
  have hqψ : MemLp (fun θ => trv q θ * ψ θ) 2 angM :=
    hψ.of_le_mul (c := Q) (hcq.aestronglyMeasurable.mul hψ.aestronglyMeasurable) (Eventually.of_forall fun θ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hQ θ) (norm_nonneg _))
  have hG1 := memLp_mul_integrable hfh hqψ
  have hG2 := hqψ.integrable_sq
  have l1 := (Complex.continuous_re.tendsto _).comp (tendsto_vmul hr hγ hξ hG1 closed)
  have l2 := tendsto_vmul_sq hr hγ hξ hG2 closed
  have hd := aesm_dfac ξ hm
  have hdm : ∀ θ, dfac ξ (mrat r γ θ) ∈ Set.Icc (0 : ℝ) 1 := fun θ => dfac_mem _ _
  have hdb : ∀ θ, ‖dfac ξ (mrat r γ θ)‖ ≤ 1 := fun θ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hdm θ).1]; exact (hdm θ).2
  have hdi : ∀ {G : ℝ → ℝ}, Integrable G angM → Integrable (fun θ => G θ * dfac ξ (mrat r γ θ)) angM := fun hG =>
    hG.mul_bdd (c := 1) hd (Eventually.of_forall hdb)
  have l3 := (l1.const_mul 2).sub l2
  have hre0 : (∫ θ, ((hatf α β f θ * (trv q θ * ψ θ) : ℝ) : ℂ) * (dfac ξ (mrat r γ θ) : ℂ) ∂angM).re =
      ∫ θ, hatf α β f θ * (trv q θ * ψ θ) * dfac ξ (mrat r γ θ) ∂angM := by
    simp only [← Complex.ofReal_mul]
    rw [integral_complex_ofReal, Complex.ofReal_re]
  rw [hre0] at l3
  filter_upwards [l3.eventually (lt_mem_nhds (sub_lt_self _ hε))] with n hn
  set z : ℝ → ℂ := fun θ => wave (-ξ) (phs r closed n θ) * vmul ξ (mrat r γ θ) (phs r closed n θ) with hz
  have hcph : Continuous fun θ => phs r closed n θ := by
    simp only [phs_eq]
    exact ((continuous_tph hr).const_mul _).sub continuous_const
  have hcw : Continuous fun θ => wave (-ξ) (phs r closed n θ) := by
    unfold wave
    fun_prop
  have hzm : AEStronglyMeasurable z angM := hcw.aestronglyMeasurable.mul (aesm_vmul ξ hm hcph)
  have hzn : ∀ θ, ‖z θ‖ = ‖vmul ξ (mrat r γ θ) (phs r closed n θ)‖ := fun θ => by
    rw [hz]
    change ‖_ * _‖ = _
    rw [norm_mul, norm_wave, one_mul]
  have hz2 : ∀ θ, ‖z θ‖ ≤ 2 := fun θ => by rw [hzn]; exact norm_vmul_le _ _ _
  have hzi : Integrable (fun θ => ((hatf α β f θ * (trv q θ * ψ θ) : ℝ) : ℂ) * z θ) angM :=
    integrable_mul_bdd hfh hqψ hzm (Eventually.of_forall hz2)
  have e1 : (∫ θ, ((hatf α β f θ * (trv q θ * ψ θ) : ℝ) : ℂ) * z θ ∂angM).re =
      ∫ θ, hatf α β f θ * (trv q θ * ψ θ) * (z θ).re ∂angM := by
    have h := integral_re hzi
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at h
    exact h.symm
  have hi1 : Integrable (fun θ => hatf α β f θ * (trv q θ * ψ θ) * (z θ).re) angM :=
    hG1.mul_bdd (c := 2) (Complex.continuous_re.comp_aestronglyMeasurable hzm) (Eventually.of_forall fun θ =>
      (Complex.abs_re_le_norm _).trans (hz2 θ))
  have hi2 : Integrable (fun θ => (trv q θ * ψ θ) ^ 2 * ‖z θ‖ ^ 2) angM :=
    hG2.mul_bdd (c := 4) (hzm.norm.pow 2) (Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [hz2 θ, norm_nonneg (z θ)])
  have hif := hfh.integrable_sq
  have hidd : Integrable (fun θ => (hatf α β f θ - trv q θ * ψ θ) ^ 2) angM := (hfh.sub hqψ).integrable_sq
  have hn' : 2 * ∫ θ, hatf α β f θ * (trv q θ * ψ θ) * dfac ξ (mrat r γ θ) ∂angM -
      ∫ θ, (trv q θ * ψ θ) ^ 2 * dfac ξ (mrat r γ θ) ∂angM - ε <
      2 * ∫ θ, hatf α β f θ * (trv q θ * ψ θ) * (z θ).re ∂angM - ∫ θ, (trv q θ * ψ θ) ^ 2 * ‖z θ‖ ^ 2 ∂angM := by
    rw [← e1]
    simp only [hzn]
    exact hn
  have s1 : ∫ θ, (hatf α β f θ - trv q θ * ψ θ * (z θ).re) ^ 2 ∂angM ≤ ∫ θ, hatf α β f θ ^ 2 ∂angM -
      (2 * ∫ θ, hatf α β f θ * (trv q θ * ψ θ) * (z θ).re ∂angM - ∫ θ, (trv q θ * ψ θ) ^ 2 * ‖z θ‖ ^ 2 ∂angM) := by
    have hi3 : Integrable (fun θ => 2 * (hatf α β f θ * (trv q θ * ψ θ) * (z θ).re) - (trv q θ * ψ θ) ^ 2 * ‖z θ‖ ^ 2) angM :=
      (hi1.const_mul 2).sub hi2
    rw [← integral_const_mul, ← integral_sub (hi1.const_mul 2) hi2, ← integral_sub hif hi3]
    refine integral_mono_of_nonneg (Eventually.of_forall fun θ => sq_nonneg _) (hif.sub hi3) (Eventually.of_forall fun θ => ?_)
    change (hatf α β f θ - trv q θ * ψ θ * (z θ).re) ^ 2 ≤ hatf α β f θ ^ 2 -
      (2 * (hatf α β f θ * (trv q θ * ψ θ) * (z θ).re) - (trv q θ * ψ θ) ^ 2 * ‖z θ‖ ^ 2)
    have h1 : (z θ).re ^ 2 ≤ ‖z θ‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (trv q θ * ψ θ))
    linarith
  have s2 : ∫ θ, hatf α β f θ ^ 2 * dfac ξ (mrat r γ θ) ∂angM -
      ∫ θ, (hatf α β f θ - trv q θ * ψ θ) ^ 2 ∂angM ≤
      2 * ∫ θ, hatf α β f θ * (trv q θ * ψ θ) * dfac ξ (mrat r γ θ) ∂angM -
      ∫ θ, (trv q θ * ψ θ) ^ 2 * dfac ξ (mrat r γ θ) ∂angM := by
    rw [← integral_const_mul, ← integral_sub (hdi hif) hidd, ← integral_sub ((hdi hG1).const_mul 2) (hdi hG2)]
    refine integral_mono ((hdi hif).sub hidd) (((hdi hG1).const_mul 2).sub (hdi hG2)) fun θ => ?_
    change hatf α β f θ ^ 2 * dfac ξ (mrat r γ θ) - (hatf α β f θ - trv q θ * ψ θ) ^ 2 ≤
      2 * (hatf α β f θ * (trv q θ * ψ θ) * dfac ξ (mrat r γ θ)) - (trv q θ * ψ θ) ^ 2 * dfac ξ (mrat r γ θ)
    have h1 := mul_le_mul_of_nonneg_left (hdm θ).2 (sq_nonneg (hatf α β f θ - trv q θ * ψ θ))
    nlinarith
  change ∫ θ, (hatf α β f θ - trv q θ * ψ θ * (z θ).re) ^ 2 ∂angM ≤ _
  linarith

end

end ExponentialWindow
