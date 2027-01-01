/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.UpperFrame
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The lower bound on a window of nearly equispaced nodes

This is Lemma 12 of the written proof for the windows of the inner shells: if the angles `θ_i` of the
nodes in a window lie in `[π/4, 3π/4]` and are close to a lattice with the spacing `h`, `2 p` is at least the period `2π/h`, and
the window has at most a small fixed part of the `2π/h` lattice points of a period, then the quadratic
form of the nodes in the window, in the Chebyshev basis, is bounded below. The outer nodes are in `OuterMass.lean`. The proof compares
`∑ u_i e^{i k θ_i}` with the sum for the lattice in the mean square over `k`; the written proof compares matrices and uses the
norm of Hilbert's matrix.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

variable {ι : Type*} [DecidableEq ι]

theorem sum_expSq_eq_dirK (S : Finset ι) (u θ : ι → ℝ) (p : ℕ) :
    ∑ k ∈ Finset.range p, (if k = 0 then 1 else 2) * expSq S u θ k = ∑ i ∈ S, ∑ j ∈ S, u i * u j * dirK p (θ i - θ j) := by
  simp only [expSq_eq, dirK, ingK, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
    rw [mul_zero, Real.cos_zero]; ring

theorem sum_abs_sq_le (S : Finset ι) (u : ι → ℝ) : (∑ i ∈ S, |u i|) ^ 2 ≤ S.card * ∑ i ∈ S, u i ^ 2 := by
  refine sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_)
  simp only [sq_abs]

theorem double_sum_ge (S : Finset ι) (u : ι → ℝ) (F : ι → ι → ℝ) {d B : ℝ} (hB : 0 ≤ B) (hd : ∀ i ∈ S, d ≤ F i i)
    (ho : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → |F i j| ≤ B) :
    (d - B * S.card) * ∑ i ∈ S, u i ^ 2 ≤ ∑ i ∈ S, ∑ j ∈ S, u i * u j * F i j := by
  have h1 : ∀ i ∈ S, ∀ j ∈ S, (if i = j then d * u i ^ 2 else 0) - B * (|u i| * |u j|) ≤ u i * u j * F i j := by
    intro i hi j hj
    split_ifs with h
    · subst h
      have := mul_le_mul_of_nonneg_right (hd i hi) (sq_nonneg (u i))
      have h2 : 0 ≤ B * (|u i| * |u i|) := by positivity
      nlinarith
    · have h2 : |u i * u j * F i j| ≤ |u i| * |u j| * B := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (ho i hi j hj h) (by positivity)
      linarith [neg_abs_le (u i * u j * F i j)]
  have h2 : ∑ i ∈ S, ∑ j ∈ S, ((if i = j then d * u i ^ 2 else 0) - B * (|u i| * |u j|)) =
      d * ∑ i ∈ S, u i ^ 2 - B * (∑ i ∈ S, |u i|) ^ 2 := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have e1 : ∑ i ∈ S, ∑ j ∈ S, (if i = j then d * u i ^ 2 else 0) = d * ∑ i ∈ S, u i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [Finset.sum_ite_eq, ite_eq_left hi]
    rw [e1, sq, Finset.sum_mul]
  have h3 := mul_le_mul_of_nonneg_left (sum_abs_sq_le S u) hB
  calc _ ≤ d * ∑ i ∈ S, u i ^ 2 - B * (∑ i ∈ S, |u i|) ^ 2 := by linarith
    _ ≤ _ := by rw [← h2]; exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => h1 i hi j hj

/-- The lower bound for an exact lattice over a full period. -/
theorem lattice_lower (S : Finset ι) (u : ι → ℝ) (lab : ι → ℤ) (hlab : Set.InjOn lab S) {ϑ₀ h : ℝ} (hh : 0 < h)
    (hJ : ∀ i ∈ S, ∀ j ∈ S, h * |((lab i : ℤ) : ℝ) - lab j| ≤ Real.pi) {p : ℕ} (hp : 1 ≤ p)
    (hper : |(2 * p - 1) * h - 2 * Real.pi| ≤ h) :
    ((2 * p - 1 : ℝ) - 2 * S.card) * ∑ i ∈ S, u i ^ 2 ≤
      ∑ k ∈ Finset.range p, (if k = 0 then 1 else 2) * expSq S u (fun i => ϑ₀ + h * lab i) k := by
  have hpi := Real.pi_pos
  rw [sum_expSq_eq_dirK]
  refine double_sum_ge S u _ (by norm_num) (fun i _ => ?_) fun i hi j hj hij => ?_
  · rw [sub_self, dirK_zero hp]
  · set d : ℤ := lab i - lab j with hd
    have hd0 : d ≠ 0 := sub_ne_zero.2 fun h => hij (hlab hi hj h)
    have hd1 : 0 < |(d : ℝ)| := abs_pos.2 (by exact_mod_cast hd0)
    have e1 : ϑ₀ + h * lab i - (ϑ₀ + h * lab j) = h * d := by rw [hd]; push_cast; ring
    have hJ' : h * |(d : ℝ)| ≤ Real.pi := by have := hJ i hi j hj; rw [hd]; push_cast; exact this
    rw [e1]
    have h1 : h * |(d : ℝ)| / Real.pi ≤ |Real.sin (h * d / 2)| := by
      have h2 := Real.mul_le_sin (x := h * |(d : ℝ)| / 2) (by positivity) (by linarith)
      have h3 : |Real.sin (h * d / 2)| = |Real.sin (h * |(d : ℝ)| / 2)| := by
        rcases abs_cases (d : ℝ) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
        rw [mul_neg, neg_div, Real.sin_neg, abs_neg]
      rw [h3]
      refine le_trans (le_of_eq ?_) (h2.trans (le_abs_self _))
      field_simp
    have h0 : 0 < h * |(d : ℝ)| / Real.pi := by positivity
    have hs : Real.sin (h * d / 2) ≠ 0 := abs_pos.1 (h0.trans_le h1)
    have h4 := dirK_mul_sin hp hs
    have h5 : |Real.sin ((p - 1 / 2) * (h * d))| ≤ h * |(d : ℝ)| / 2 := by
      have e2 : (p - 1 / 2 : ℝ) * (h * d) = ((2 * p - 1) * h - 2 * Real.pi) * d / 2 + d * Real.pi := by ring
      rw [e2, Real.sin_add_int_mul_pi, abs_mul]
      have h6 : |((-1 : ℝ) ^ d)| = 1 := by rw [abs_zpow, abs_neg, abs_one, _root_.one_zpow]
      rw [h6, one_mul]
      refine Real.abs_sin_le_abs.trans ?_
      rw [abs_div, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      gcongr
    have h7 : |dirK p (h * d)| * |Real.sin (h * d / 2)| ≤ h * |(d : ℝ)| / 2 := by rw [← abs_mul, h4]; exact h5
    have h8 : |dirK p (h * d)| * (h * |(d : ℝ)| / Real.pi) ≤ h * |(d : ℝ)| / 2 :=
      (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans h7
    have h9 : h * |(d : ℝ)| / 2 ≤ 2 * (h * |(d : ℝ)| / Real.pi) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by norm_num) hpi]
      nlinarith [Real.pi_le_four, mul_pos hh hd1]
    exact le_of_mul_le_mul_right (h8.trans h9) h0

/-- `∑ v_i e^{i k θ_i}` for complex `v`. -/
def expSum (S : Finset ι) (v : ι → ℂ) (θ : ι → ℝ) (k : ℝ) : ℂ := ∑ i ∈ S, v i * Complex.exp ((k * θ i : ℝ) * Complex.I)

omit [DecidableEq ι] in
theorem norm_expSum_ofReal (S : Finset ι) (u θ : ι → ℝ) (k : ℝ) : ‖expSum S (fun i => (u i : ℂ)) θ k‖ ^ 2 = expSq S u θ k := by
  have h : expSum S (fun i => (u i : ℂ)) θ k =
      ((∑ i ∈ S, u i * Real.cos (k * θ i) : ℝ) : ℂ) + ((∑ i ∈ S, u i * Real.sin (k * θ i) : ℝ) : ℂ) * Complex.I := by
    rw [expSum]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.exp_mul_I]
    ring
  rw [h, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, expSq]

omit [DecidableEq ι] in
theorem norm_expSum_le (S : Finset ι) (v : ι → ℂ) (θ : ι → ℝ) (k : ℝ) :
    ‖expSum S v θ k‖ ^ 2 ≤ 2 * (expSq S (fun i => (v i).re) θ k + expSq S (fun i => (v i).im) θ k) := by
  have h : expSum S v θ k = expSum S (fun i => ((v i).re : ℂ)) θ k + Complex.I * expSum S (fun i => ((v i).im : ℂ)) θ k := by
    rw [expSum, expSum, expSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← Complex.re_add_im (v i)]
    ring
  rw [h, ← norm_expSum_ofReal, ← norm_expSum_ofReal]
  set A := expSum S (fun i => ((v i).re : ℂ)) θ k
  set B := expSum S (fun i => ((v i).im : ℂ)) θ k
  have h1 : ‖A + Complex.I * B‖ ≤ ‖A‖ + ‖B‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖A‖ - ‖B‖)]

/-- Two systems of points at a distance at most `ε`: the difference of the exponential sums in the mean square. -/
theorem sum_diff_le (S : Finset ι) (u θ ϑ : ι → ℝ) {ε U : ℝ} (hε : ∀ i ∈ S, |ϑ i - θ i| ≤ ε) (p : ℕ)
    (hU : ∀ v : ι → ℝ, ∑ k ∈ Finset.range p, (if k = 0 then 1 else 2) * expSq S v θ k ≤ U * ∑ i ∈ S, v i ^ 2) (hU0 : 0 ≤ U) :
    ∑ k ∈ Finset.range p, (if k = 0 then 1 else 2) *
      ‖expSum S (fun i => (u i : ℂ)) ϑ k - expSum S (fun i => (u i : ℂ)) θ k‖ ^ 2 ≤ 2 * p ^ 2 * U * ε ^ 2 * ∑ i ∈ S, u i ^ 2 := by
  set z : ι → ℂ := fun i => Complex.exp ((ϑ i - θ i : ℝ) * Complex.I) with hz
  set v : ℕ → ι → ℂ := fun s i => u i * ((z i - 1) * z i ^ s) with hv
  have hw : ∀ k : ℕ, (0 : ℝ) ≤ if k = 0 then 1 else 2 := fun k => by split_ifs <;> norm_num
  have h1 : ∀ k : ℕ, expSum S (fun i => (u i : ℂ)) ϑ k - expSum S (fun i => (u i : ℂ)) θ k =
      ∑ s ∈ Finset.range k, expSum S (v s) θ k := fun k => by
    simp only [expSum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : Complex.exp (((k : ℝ) * ϑ i : ℝ) * Complex.I) = Complex.exp (((k : ℝ) * θ i : ℝ) * Complex.I) * z i ^ k := by
      rw [hz]
      simp only
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h3 := mul_geom_sum (z i) k
    rw [h2, ← Finset.sum_mul]
    simp only [hv, ← Finset.mul_sum]
    rw [h3]
    ring
  have h4 : ∀ k ∈ Finset.range p, ‖expSum S (fun i => (u i : ℂ)) ϑ k - expSum S (fun i => (u i : ℂ)) θ k‖ ^ 2 ≤
      p * ∑ s ∈ Finset.range p, ‖expSum S (v s) θ k‖ ^ 2 := fun k hk => by
    have hkp := (Finset.mem_range.1 hk).le
    rw [h1]
    calc ‖∑ s ∈ Finset.range k, expSum S (v s) θ k‖ ^ 2 ≤ (∑ s ∈ Finset.range k, ‖expSum S (v s) θ k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (Finset.range k).card * ∑ s ∈ Finset.range k, ‖expSum S (v s) θ k‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ p * ∑ s ∈ Finset.range p, ‖expSum S (v s) θ k‖ ^ 2 := by
          rw [Finset.card_range]
          exact mul_le_mul (by exact_mod_cast hkp) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkp)
            fun _ _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have h5 : ∀ s, ∑ i ∈ S, ((v s i).re ^ 2 + (v s i).im ^ 2) ≤ ε ^ 2 * ∑ i ∈ S, u i ^ 2 := fun s => by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have h6 : (v s i).re ^ 2 + (v s i).im ^ 2 = ‖v s i‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h7 : ‖z i‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have h8 : ‖z i - 1‖ ≤ ε := by
      have h9 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := ϑ i - θ i)
      rw [mul_comm, Real.norm_eq_abs] at h9
      exact h9.trans (hε i hi)
    rw [h6, hv]
    simp only [norm_mul, norm_pow, h7, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [mul_pow, sq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h8 2) (sq_nonneg _)
  have h10 : ∀ s, ∑ k ∈ Finset.range p, (if k = 0 then 1 else 2) * ‖expSum S (v s) θ k‖ ^ 2 ≤
      2 * U * (ε ^ 2 * ∑ i ∈ S, u i ^ 2) := fun s => by
    calc _ ≤ ∑ k ∈ Finset.range p, (if k = 0 then 1 else 2) *
          (2 * (expSq S (fun i => (v s i).re) θ k + expSq S (fun i => (v s i).im) θ k)) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (norm_expSum_le _ _ _ _) (hw k)
      _ = 2 * (∑ k ∈ Finset.range p, (if k = 0 then 1 else 2) * expSq S (fun i => (v s i).re) θ k +
          ∑ k ∈ Finset.range p, (if k = 0 then 1 else 2) * expSq S (fun i => (v s i).im) θ k) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ 2 * (U * ∑ i ∈ S, (v s i).re ^ 2 + U * ∑ i ∈ S, (v s i).im ^ 2) := by
          have := hU fun i => (v s i).re
          have := hU fun i => (v s i).im
          linarith
      _ = 2 * U * ∑ i ∈ S, ((v s i).re ^ 2 + (v s i).im ^ 2) := by rw [Finset.sum_add_distrib]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h5 s) (by positivity)
  calc _ ≤ ∑ k ∈ Finset.range p, (if k = 0 then 1 else 2) * (p * ∑ s ∈ Finset.range p, ‖expSum S (v s) θ k‖ ^ 2) :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (h4 k hk) (hw k)
    _ = p * ∑ s ∈ Finset.range p, ∑ k ∈ Finset.range p, (if k = 0 then 1 else 2) * ‖expSum S (v s) θ k‖ ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum]
        ring
    _ ≤ p * ∑ s ∈ Finset.range p, 2 * U * (ε ^ 2 * ∑ i ∈ S, u i ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => h10 s) (Nat.cast_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- The lower bound for a window of nodes whose angles lie in `[π/4, 3π/4]` and are near a lattice. -/
theorem window_lower (S : Finset ι) (u θ : ι → ℝ) (lab : ι → ℤ) (hlab : Set.InjOn lab S) {ϑ₀ h ε U : ℝ} (hh : 0 < h)
    (hJ : ∀ i ∈ S, ∀ j ∈ S, h * |((lab i : ℤ) : ℝ) - lab j| ≤ Real.pi) {p₀ p : ℕ} (hp₀ : 1 ≤ p₀) (hpp : p₀ ≤ p)
    (hper : |(2 * p₀ - 1) * h - 2 * Real.pi| ≤ h) (hε : ∀ i ∈ S, |ϑ₀ + h * lab i - θ i| ≤ ε)
    (hU : ∀ v : ι → ℝ, ∑ k ∈ Finset.range p₀, (if k = 0 then 1 else 2) * expSq S v θ k ≤ U * ∑ i ∈ S, v i ^ 2) (hU0 : 0 ≤ U)
    (hθ : ∀ i ∈ S, θ i ∈ Set.Icc (Real.pi / 4) (3 * Real.pi / 4)) :
    ((2 * p₀ - 1 : ℝ) / 4 - 2 * S.card - p₀ ^ 2 * U * ε ^ 2) * ∑ i ∈ S, u i ^ 2 ≤
      ∑ k ∈ Finset.range p, (if k = 0 then 1 else 2) * (∑ i ∈ S, u i * Real.cos (k * θ i)) ^ 2 := by
  have hpi := Real.pi_pos
  have hw : ∀ k : ℕ, (0 : ℝ) ≤ if k = 0 then 1 else 2 := fun k => by split_ifs <;> norm_num
  have h1 := lattice_lower S u lab hlab (ϑ₀ := ϑ₀) hh hJ hp₀ hper
  have h2 := sum_diff_le S u θ (fun i => ϑ₀ + h * lab i) hε p₀ hU hU0
  have h3 : ∀ k : ℕ, expSq S u (fun i => ϑ₀ + h * lab i) k ≤ 2 * expSq S u θ k +
      2 * ‖expSum S (fun i => (u i : ℂ)) (fun i => ϑ₀ + h * lab i) k - expSum S (fun i => (u i : ℂ)) θ k‖ ^ 2 := fun k => by
    rw [← norm_expSum_ofReal, ← norm_expSum_ofReal]
    set A := expSum S (fun i => (u i : ℂ)) (fun i => ϑ₀ + h * lab i) k
    set B := expSum S (fun i => (u i : ℂ)) θ k
    have h4 : ‖A‖ ≤ ‖B‖ + ‖A - B‖ := by
      have := norm_add_le B (A - B)
      rwa [add_sub_cancel] at this
    nlinarith [sq_nonneg (‖B‖ - ‖A - B‖), pow_le_pow_left₀ (norm_nonneg _) h4 2]
  have h5 : ∑ k ∈ Finset.range p₀, (if k = 0 then 1 else 2) * expSq S u (fun i => ϑ₀ + h * lab i) k ≤
      2 * ∑ k ∈ Finset.range p₀, (if k = 0 then 1 else 2) * expSq S u θ k + 2 * (2 * p₀ ^ 2 * U * ε ^ 2 * ∑ i ∈ S, u i ^ 2) := by
    refine le_trans (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h3 k) (hw k)) ?_
    have : ∀ k : ℕ, (if k = 0 then (1 : ℝ) else 2) * (2 * expSq S u θ k +
      2 * ‖expSum S (fun i => (u i : ℂ)) (fun i => ϑ₀ + h * lab i) k - expSum S (fun i => (u i : ℂ)) θ k‖ ^ 2) =
      2 * ((if k = 0 then 1 else 2) * expSq S u θ k) + 2 * ((if k = 0 then 1 else 2) *
      ‖expSum S (fun i => (u i : ℂ)) (fun i => ϑ₀ + h * lab i) k - expSum S (fun i => (u i : ℂ)) θ k‖ ^ 2) := fun k => by ring
    simp only [this]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  have h6 : ∑ k ∈ Finset.range p₀, (if k = 0 then 1 else 2) * expSq S u θ k ≤
      ∑ k ∈ Finset.range p, (if k = 0 then 1 else 2) * expSq S u θ k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hpp) fun k _ _ => mul_nonneg (hw k) (expSq_nonneg _ _ _ _)
  -- the sum with the cosines alone
  have h7 : ∑ k ∈ Finset.range p, (if k = 0 then 1 else 2) * (∑ i ∈ S, u i * Real.cos (k * θ i)) ^ 2 =
      (∑ k ∈ Finset.range p, (if k = 0 then 1 else 2) * expSq S u θ k) / 2 +
        (∑ i ∈ S, ∑ j ∈ S, u i * u j * dirK p (θ i + θ j)) / 2 := by
    have h8 : ∑ i ∈ S, ∑ j ∈ S, u i * u j * dirK p (θ i + θ j) =
        ∑ k ∈ Finset.range p, (if k = 0 then 1 else 2) * ∑ i ∈ S, ∑ j ∈ S, u i * u j * Real.cos (k * (θ i + θ j)) := by
      simp only [dirK, ingK, Finset.mul_sum]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        rw [mul_zero, Real.cos_zero]; ring
    rw [h8, ← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [expSq_eq, ← mul_add, ← Finset.sum_add_distrib, sq, Finset.sum_mul_sum, mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_sub, mul_add, Real.cos_sub, Real.cos_add]
    ring
  have hs2 : ∀ i ∈ S, ∀ j ∈ S, |dirK p (θ i + θ j)| ≤ 2 := fun i hi j hj => by
    have a1 := hθ i hi
    have a2 := hθ j hj
    have a3 : 1 / 2 ≤ Real.sin ((θ i + θ j) / 2) := by
      have a4 := Real.one_sub_sq_div_two_le_cos (x := (θ i + θ j) / 2 - Real.pi / 2)
      rw [Real.cos_sub_pi_div_two] at a4
      have a5 : ((θ i + θ j) / 2 - Real.pi / 2) ^ 2 ≤ 1 := by
        have a6 : |(θ i + θ j) / 2 - Real.pi / 2| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, Real.pi_le_four]
        nlinarith [sq_abs ((θ i + θ j) / 2 - Real.pi / 2), abs_nonneg ((θ i + θ j) / 2 - Real.pi / 2)]
      linarith
    refine (abs_dirK_le (hp₀.trans hpp) (by linarith)).trans ?_
    rw [abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
    linarith
  have h9 : -(2 * S.card) * ∑ i ∈ S, u i ^ 2 ≤ ∑ i ∈ S, ∑ j ∈ S, u i * u j * dirK p (θ i + θ j) := by
    have a1 := sum_abs_sq_le S u
    have a2 : ∀ i ∈ S, ∀ j ∈ S, -(2 * (|u i| * |u j|)) ≤ u i * u j * dirK p (θ i + θ j) := fun i hi j hj => by
      have a3 : |u i * u j * dirK p (θ i + θ j)| ≤ |u i| * |u j| * 2 := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hs2 i hi j hj) (by positivity)
      linarith [neg_abs_le (u i * u j * dirK p (θ i + θ j))]
    refine le_trans ?_ (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => a2 i hi j hj)
    have a4 : ∑ i ∈ S, ∑ j ∈ S, -(2 * (|u i| * |u j|)) = -(2 * (∑ i ∈ S, |u i|) ^ 2) := by
      rw [sq, Finset.sum_mul_sum]
      simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [a4]
    linarith
  rw [h7]
  nlinarith [Finset.sum_nonneg fun (i : ι) (_ : i ∈ S) => sq_nonneg (u i)]

end

end ExponentialWindow
