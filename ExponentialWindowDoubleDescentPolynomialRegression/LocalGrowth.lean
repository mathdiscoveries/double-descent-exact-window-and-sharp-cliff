/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.PeakGrowth
public import ExponentialWindowDoubleDescentPolynomialRegression.Lebesgue
public import ExponentialWindowDoubleDescentPolynomialRegression.MaxPrinciple
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.ReImTopology

/-!
# Growth of null polynomials off the real axis

Let `u` be a polynomial of degree at most `p`, `n ≤ p ≤ γ n`, that vanishes at the nodes. Near a Lebesgue point of
the extremal density `h_γ`, taken as a function of the angle, `|u(cos(t + i s))|` is at most the maximum of
`|u|` on `[-1, 1]` times `e^{n H |s|}` and a power of `n`, for every `H` above the value of the density
there. This is the growth estimate (5.7) of the written proof, on a square of fixed size. The proof
compares `u` with an exponential of a quadratic polynomial on a rectangle by the maximum principle.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

/-- A maximum principle for a rectangle that rests on the real axis: an entire function that is at most `A` at the
bottom and at most `A e^{h s + e}` on the whole rectangle is at most `A e^{(h + 8 e/τ) s}` on the
middle line. -/
theorem rect_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f) {A h e τ t₀ : ℝ} (hA : 0 ≤ A) (he : 0 ≤ e)
    (hτ : 0 < τ) (h0 : ∀ t : ℝ, |t - t₀| ≤ τ / 2 → ‖f t‖ ≤ A)
    (h1 : ∀ t s : ℝ, |t - t₀| ≤ τ / 2 → 0 ≤ s → s ≤ τ →
      ‖f (t + s * Complex.I)‖ ≤ A * Real.exp (h * s + e)) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ τ) :
    ‖f (t₀ + s * Complex.I)‖ ≤ A * Real.exp ((h + 8 * e / τ) * s) := by
  set K := 4 * e / τ ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set g : ℂ → ℂ := fun z => f z * Complex.exp (h * Complex.I * z -
    K * ((z - t₀) ^ 2 - 2 * τ * Complex.I * (z - t₀))) with hg
  have hgd : Differentiable ℂ g := by
    intro z
    simp only [hg]
    exact (hf z).mul (by fun_prop)
  have hn : ∀ t s : ℝ, ‖g (t + s * Complex.I)‖ = ‖f (t + s * Complex.I)‖ *
      Real.exp (-(h * s) - K * ((t - t₀) ^ 2 - s ^ 2 + 2 * τ * s)) := fun t s => by
    simp only [hg, norm_mul, Complex.norm_exp]
    congr 2
    simp [pow_two]
  set U := Set.Ioo (t₀ - τ / 2) (t₀ + τ / 2) ×ℂ Set.Ioo 0 τ with hU
  have hUb : Bornology.IsBounded U := (Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)
  have hab : t₀ - τ / 2 < t₀ + τ / 2 := by linarith
  have hbd : ∀ z ∈ frontier U, ‖g z‖ ≤ A := by
    intro z hz
    obtain ⟨t, s, rfl⟩ : ∃ t s : ℝ, z = t + s * Complex.I := ⟨z.re, z.im, (Complex.re_add_im z).symm⟩
    rw [hU, Complex.frontier_reProdIm, closure_Ioo hab.ne, closure_Ioo hτ.ne, frontier_Ioo hab,
      frontier_Ioo hτ] at hz
    have key : |t - t₀| ≤ τ / 2 ∧ 0 ≤ s ∧ s ≤ τ ∧ (s = 0 ∨ e ≤ K * ((t - t₀) ^ 2 - s ^ 2 + 2 * τ * s)) := by
      have hq : e = K * (τ ^ 2 / 4) := by
        rw [hK]
        field_simp
      rcases hz with hz | hz
      · have a1 := hz.1
        have a2 := hz.2
        simp at a1 a2
        have a3 : |t - t₀| ≤ τ / 2 := abs_le.2 ⟨by linarith, by linarith⟩
        rcases a2 with a2 | a2
        · exact ⟨a3, a2.ge, by linarith, Or.inl a2⟩
        · refine ⟨a3, by linarith, a2.le, Or.inr ?_⟩
          rw [a2]
          nth_rewrite 1 [hq]
          exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (t - t₀)]) hK0
      · have a1 := hz.1
        have a2 := hz.2
        simp at a1 a2
        have a4 : (t - t₀) ^ 2 = τ ^ 2 / 4 := by
          rcases a1 with a1 | a1 <;> rw [a1] <;> ring
        have a3 : |t - t₀| ≤ τ / 2 := by
          rcases a1 with a1 | a1
          · rw [a1, abs_le]
            constructor <;> linarith
          · rw [a1, abs_le]
            constructor <;> linarith
        refine ⟨a3, a2.1, a2.2, Or.inr ?_⟩
        nth_rewrite 1 [hq]
        exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg a2.1 (sub_nonneg.2 a2.2)]) hK0
    obtain ⟨k1, k2, k3, k4⟩ := key
    rw [hn]
    rcases k4 with k4 | k4
    · subst k4
      have a5 := h0 t k1
      have a6 : Real.exp (-(h * 0) - K * ((t - t₀) ^ 2 - 0 ^ 2 + 2 * τ * 0)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [mul_nonneg hK0 (sq_nonneg (t - t₀))]
      calc _ ≤ A * 1 := mul_le_mul (by simpa using a5) a6 (Real.exp_pos _).le hA
        _ = A := mul_one A
    · calc _ ≤ A * Real.exp (h * s + e) *
            Real.exp (-(h * s) - K * ((t - t₀) ^ 2 - s ^ 2 + 2 * τ * s)) :=
          mul_le_mul_of_nonneg_right (h1 t s k1 k2 k3) (Real.exp_pos _).le
        _ = A * Real.exp (e - K * ((t - t₀) ^ 2 - s ^ 2 + 2 * τ * s)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
        _ ≤ A * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by linarith)) hA
        _ = A := mul_one A
  have hz : (t₀ : ℂ) + s * Complex.I ∈ closure U := by
    rw [hU, Complex.closure_reProdIm, closure_Ioo hab.ne, closure_Ioo hτ.ne]
    refine ⟨?_, ?_⟩
    · simp
      linarith
    · simp
      exact ⟨hs, hs1⟩
  have h3 := Complex.norm_le_of_forall_mem_frontier_norm_le hUb hgd.diffContOnCl hbd hz
  rw [hn] at h3
  have h4 : ‖f (t₀ + s * Complex.I)‖ ≤
      A * Real.exp (-(-(h * s) - K * ((t₀ - t₀) ^ 2 - s ^ 2 + 2 * τ * s))) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact h3
  refine h4.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA)
  have h5 : K * (2 * τ) = 8 * e / τ := by
    rw [hK]
    field_simp
    ring
  have h6 : K * (2 * τ * s) = 8 * e / τ * s := by rw [← h5]; ring
  nlinarith [mul_nonneg hK0 (sq_nonneg s)]

variable {r : ℝ → ℝ} (hr : IsDesign r)

include hr in
/-- The potential of `h_γ` minus its maximum does not decrease in `γ ≥ 1`. -/
theorem cpot_sub_pmax_mono {γ γ' : ℝ} (h1 : 1 ≤ γ) (h : γ ≤ γ') (φ : ℝ) :
    cpot 0 (dens r γ) φ - pmax (dens r γ) ≤ cpot 0 (dens r γ') φ - pmax (dens r γ') := by
  rcases h.eq_or_lt with h | h
  · rw [h]
  have h0 : 0 < γ := by linarith
  have h0' : 0 < γ' := by linarith
  have := Upper.cpot_sub_le (isCirc_dens hr h0) (isCirc_dens hr h0') (dens_upper hr h1)
    (dens_upper hr (h1.trans h.le)) (by rw [cavg_dens hr h0, cavg_dens hr h0']; exact h) φ
  linarith

theorem cval_eq (Q : ℝ[X]) (t s : ℝ) :
    cval Q t s = (Q.map (algebraMap ℝ ℂ)).eval (Complex.cos (t + s * Complex.I)) := rfl

theorem cval_neg (Q : ℝ[X]) (t s : ℝ) : cval Q t (-s) = (starRingEnd ℂ) (cval Q t s) := by
  rw [cval_eq, cval_eq, eval_map, eval_map, ← Complex.conj_ofReal t]
  rw [show (starRingEnd ℂ) (t : ℂ) + ((-s : ℝ) : ℂ) * Complex.I =
    (starRingEnd ℂ) ((t : ℂ) + s * Complex.I) by simp]
  rw [Complex.cos_conj, eval₂_eq_sum_range, eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

include hr in
/-- **Growth off the real axis.** The bound of Lemma 3 at the height `s`. -/
theorem exists_growth_height {γ : ℝ} (hγ : 1 ≤ γ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (closed : Bool) (n : ℕ), 2 ≤ n →
    ∀ x : Fin n → ℝ, IsNodes r closed n x → ∀ p : ℕ, n ≤ p → (p : ℝ) ≤ γ * n →
    ∀ u : ℝ[X], u.natDegree ≤ p → (∀ i, u.eval (x i) = 0) → ∀ M : ℝ, 0 ≤ M →
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, |u.eval y| ≤ M) → ∀ t s : ℝ, 0 ≤ s →
      ‖cval u t s‖ ≤ M * Real.exp (C * Real.log n) *
        Real.exp (2 * n * (cpot s (dens r γ) t - pmax (dens r γ))) := by
  obtain ⟨C, hC, H⟩ := exists_growth hr γ
  refine ⟨C, hC, ?_⟩
  intro closed n hn x hx p hnp hpγ u hu hu0 M hM0 hM t s hs
  have hγ0 : 0 < γ := by linarith
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : 1 ≤ (p : ℝ) / n := (one_le_div hn0).2 (by exact_mod_cast hnp)
  have h2 : (p : ℝ) / n ≤ γ := (div_le_iff₀ hn0).2 hpγ
  have hc := (isCirc_dens hr hγ0).const_mul (2 * n)
  have hav : cavg (fun t => 2 * n * dens r γ t) = 2 * n * γ := by
    rw [cavg_const_mul, cavg_dens hr hγ0]
  have h3 : ∀ φ, ‖(lift p u).eval (dpt 0 φ)‖ ≤
      M * Real.exp (C * Real.log n) * Real.exp (-(2 * n * pmax (dens r γ))) *
        Real.exp (cpot 0 (fun t => 2 * n * dens r γ t) φ) := fun φ => by
    rw [norm_eval_lift hu, cval_zero, Complex.norm_real, Real.norm_eq_abs, mul_zero, neg_zero,
      Real.exp_zero, one_mul]
    refine (H closed n hn x hx p hnp hpγ u hu hu0 M hM φ).trans ?_
    rw [cpot_const_mul, mul_assoc M, mul_assoc M, ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM0
    have := mul_le_mul_of_nonneg_left (cpot_sub_pmax_mono hr h1 h2 φ) (by positivity : (0:ℝ) ≤ 2 * n)
    linarith
  have h4 := norm_eval_dpt_le hc (lift p u) (by positivity) h3 hs t
  rw [norm_eval_lift hu, hav, cpot_const_mul] at h4
  have h5 : ‖cval u t s‖ = Real.exp (p * s) * (Real.exp (-(p * s)) * ‖cval u t s‖) := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [h5]
  refine (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, mul_assoc (M * _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_right hpγ hs
  linarith

include hr in
/-- **Growth near a point (5.7).** Near a Lebesgue point `θ₀` of the extremal density, as a function of the
angle, a null polynomial grows at most like `e^{n H |s|}` in the vertical direction, up to a power of `n`,
if `H` is above the value of the density at `θ₀`. The size of the neighbourhood does not depend on `n`. -/
theorem exists_local_growth {γ : ℝ} (hγ : 1 ≤ γ) {B θ₀ H : ℝ} (hθ : LebPt (dens r γ) B θ₀)
    (hB : IsCirc (dens r γ) B) (hH : dens r γ θ₀ < H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ρ > 0, ∀ (closed : Bool) (n : ℕ), 2 ≤ n →
    ∀ x : Fin n → ℝ, IsNodes r closed n x → ∀ p : ℕ, n ≤ p → (p : ℝ) ≤ γ * n →
    ∀ u : ℝ[X], u.natDegree ≤ p → (∀ i, u.eval (x i) = 0) → ∀ M : ℝ, 0 ≤ M →
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, |u.eval y| ≤ M) → ∀ t s : ℝ, |t - θ₀| ≤ ρ → |s| ≤ ρ →
      ‖cval u t s‖ ≤ M * Real.exp (C * Real.log n) * Real.exp (n * H * |s|) := by
  obtain ⟨C, hC, HG⟩ := exists_growth_height hr hγ
  set ε := (H - dens r γ θ₀) / 16 with hε
  have hε0 : 0 < ε := by
    rw [hε]
    linarith
  obtain ⟨τ, hτ, HV⟩ := vertical_growth hB hθ hε0
  refine ⟨C, hC, τ / 2, by positivity, ?_⟩
  intro closed n hn x hx p hnp hpγ u hu hu0 M hM0 hM
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set A := M * Real.exp (C * Real.log n) with hA
  have hA0 : 0 ≤ A := by positivity
  have hup : ∀ t s : ℝ, |t - θ₀| ≤ τ / 2 → 0 ≤ s → s ≤ τ →
      ‖cval u t s‖ ≤ A * Real.exp (n * H * s) := by
    intro t₀ s ht₀ hs hs1
    have h1 : ∀ t s : ℝ, |t - t₀| ≤ τ / 2 → 0 ≤ s → s ≤ τ →
        ‖cval u t s‖ ≤ A * Real.exp (n * dens r γ θ₀ * s + 2 * n * ε * τ) := by
      intro t s ht hs hs1
      refine (HG closed n hn x hx p hnp hpγ u hu hu0 M hM0 hM t s hs).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA0
      have h2 : |t - θ₀| ≤ τ := by
        have := abs_sub_le t t₀ θ₀
        linarith
      have h3 := (abs_le.1 (HV τ hτ le_rfl (t - θ₀) s h2 hs hs1)).2
      rw [show θ₀ + (t - θ₀) = t by ring] at h3
      have h4 := cpot_le_pmax hB t
      have h5 : cpot s (dens r γ) t - pmax (dens r γ) ≤ s / 2 * dens r γ θ₀ + ε * τ := by linarith
      have := mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℝ) ≤ 2 * n)
      linarith
    have h0 : ∀ t : ℝ, |t - t₀| ≤ τ / 2 → ‖cval u t 0‖ ≤ A := by
      intro t _
      rw [cval_zero, Complex.norm_real, Real.norm_eq_abs]
      refine (hM _ ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩).trans ?_
      refine le_mul_of_one_le_right hM0 (Real.one_le_exp ?_)
      exact mul_nonneg hC (Real.log_nonneg (by linarith))
    have hd : Differentiable ℂ fun z => (u.map (algebraMap ℝ ℂ)).eval (Complex.cos z) :=
      (u.map (algebraMap ℝ ℂ)).differentiable.comp Complex.differentiable_cos
    have h6 := rect_growth hd (A := A) (h := n * dens r γ θ₀) (e := 2 * n * ε * τ) (τ := τ) (t₀ := t₀) hA0
      (by positivity) hτ (fun t ht => by simpa [cval_eq] using h0 t ht) (fun t s a b c => h1 t s a b c) hs hs1
    rw [cval_eq]
    refine h6.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (le_of_eq ?_)) hA0)
    have h7 : H = dens r γ θ₀ + 16 * ε := by
      rw [hε]
      ring
    rw [h7]
    field_simp
    ring
  intro t s ht hs
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h] at hs ⊢
    exact hup t s ht h (by linarith)
  · rw [abs_of_nonpos h] at hs ⊢
    have h8 := hup t (-s) ht (by linarith) (by linarith)
    rwa [cval_neg, Complex.norm_conj] at h8

end

end ExponentialWindow
