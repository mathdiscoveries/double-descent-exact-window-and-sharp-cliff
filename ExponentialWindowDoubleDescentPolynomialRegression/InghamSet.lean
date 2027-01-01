/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Orthonormal
public import ExponentialWindowDoubleDescentPolynomialRegression.Chebyshev
public import ExponentialWindowDoubleDescentPolynomialRegression.Fit
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Algebra.Ring.Periodic

/-!
# A finite inequality of Ingham's type

For points on the circle with distances at least `δ`, the trigonometric sums of degree less than `p`
control the coefficients, if `p δ` exceeds `π` by a fixed factor and `δ` is small. The inequality holds
for `p > π / δ` and `δ ≤ π`, with a constant that need not be positive close to this bound. The method is
Ingham's (1936), in the discrete form of Negreanu and Zuazua (2004, Theorem 2.1): the sums are weighted with half a period of the cosine. The sum
with the weights `cos(π k / (2 p))` has a closed form, so Selberg's function and the Poisson summation in
Lemma 4 of the written proof are not needed. The kernel and the sum over the distances are adapted from
the Lean package of our earlier result on equispaced nodes.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-! ## The kernel -/

/-- The kernel `1 + 2 ∑_{0<k<p} cos(k α) cos(k u)`. -/
def ingK (α : ℝ) (p : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range p, (if k = 0 then 1 else 2) * Real.cos (k * α) * Real.cos (k * u)

theorem ingK_closed (α : ℝ) (m : ℕ) (u : ℝ) : ingK α (m + 1) u * (Real.cos u - Real.cos α) =
    Real.cos (m * α) * Real.cos ((m + 1) * u) - Real.cos ((m + 1) * α) * Real.cos (m * u) := by
  induction m with
  | zero => simp [ingK]
  | succ m ih =>
    rw [ingK, Finset.sum_range_succ, ← ingK, add_mul, ih, ite_eq_right (Nat.succ_ne_zero m)]
    push_cast
    have e1 : ∀ x : ℝ, Real.cos ((m + 1 + 1) * x) =
        2 * Real.cos x * Real.cos ((m + 1) * x) - Real.cos (m * x) := fun x => by
      have h1 : ((m : ℝ) + 1 + 1) * x = (m + 1) * x + x := by ring
      have h2 : (m : ℝ) * x = (m + 1) * x - x := by ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
    rw [e1 α, e1 u]
    ring

theorem ingK_eq {p : ℕ} (hp : 1 ≤ p) (u : ℝ) :
    ingK (Real.pi / (2 * p)) p u * (Real.cos u - Real.cos (Real.pi / (2 * p))) =
      Real.sin (Real.pi / (2 * p)) * Real.cos (p * u) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  rw [ingK_closed]
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  have h1 : ((m : ℝ) + 1) * (Real.pi / (2 * (m + 1))) = Real.pi / 2 := by field_simp
  have h2 : (m : ℝ) * (Real.pi / (2 * (m + 1))) =
      Real.pi / 2 - Real.pi / (2 * (m + 1)) := by rw [← h1]; ring
  rw [h1, h2, Real.cos_pi_div_two, Real.cos_pi_div_two_sub]
  ring

/-- The bound for the kernel away from its peak. -/
theorem abs_ingK_le {p : ℕ} (hp : 1 ≤ p) {u v : ℝ}
    (hv : Real.cos v < Real.cos (Real.pi / (2 * p))) (huv : Real.cos u ≤ Real.cos v) :
    |ingK (Real.pi / (2 * p)) p u| ≤
      Real.sin (Real.pi / (2 * p)) / (Real.cos (Real.pi / (2 * p)) - Real.cos v) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hs : 0 ≤ Real.sin (Real.pi / (2 * p)) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
  have h := congrArg abs (ingK_eq hp u)
  rw [abs_mul, abs_mul, abs_of_nonneg hs] at h
  rw [le_div_iff₀ (sub_pos.2 hv)]
  have h1 : Real.cos (Real.pi / (2 * p)) - Real.cos v ≤
      |Real.cos u - Real.cos (Real.pi / (2 * p))| := by
    rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  calc _ ≤ |ingK (Real.pi / (2 * p)) p u| * |Real.cos u - Real.cos (Real.pi / (2 * p))| :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = _ := h
    _ ≤ _ := mul_le_of_le_one_right hs (Real.abs_cos_le_one _)

/-! ## The sum over all distances -/

/-- For `0 < a < b ≤ 2` and `2 N b ≤ π`, the bounds at the distances `2 b, 4 b, ..., 2 N b` add up to at
most `sin a / sin² b`. -/
theorem sum_bound {a b : ℝ} (ha : 0 < a) (hab : a < b) (hbpi : b ≤ 2) {N : ℕ} (hNb : (N : ℝ) * (2 * b) ≤ Real.pi) :
    ∑ m ∈ Finset.range N, Real.sin a / (Real.cos a - Real.cos (2 * (m + 1) * b)) ≤
      Real.sin a / Real.sin b ^ 2 := by
  have hpi := Real.pi_gt_three
  have hb0 : 0 < b := ha.trans hab
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hsa : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha.le (by linarith)
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hb1 : 2 * b ≤ Real.pi := by nlinarith
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith)
  have hsb2 : 0 < Real.sin (b / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcab : Real.cos b ≤ Real.cos a :=
    Real.cos_le_cos_of_nonneg_of_le_pi ha.le (by linarith) hab.le
  -- the telescoping function
  set c : ℕ → ℝ := fun m => Real.cos ((2 * m + 1) * b / 2) / Real.sin ((2 * m + 1) * b / 2) with hc
  have hs : ∀ m ≤ N, 0 < Real.sin ((2 * m + 1) * b / 2) := fun m hm => by
    have hm' : (m : ℝ) ≤ N := by exact_mod_cast hm
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    nlinarith
  have hterm : ∀ m ∈ Finset.range N, Real.sin a / (Real.cos a - Real.cos (2 * (m + 1) * b)) ≤
      Real.sin a / (2 * Real.sin b) * (c m - c (m + 1)) := fun m hm => by
    have hm := Finset.mem_range.1 hm
    have hm' : ((m : ℝ) + 1) ≤ N := by exact_mod_cast hm
    have h1 := hs m hm.le
    have h2 := hs (m + 1) hm
    have e : c m - c (m + 1) = 2 * Real.sin b / (Real.cos b - Real.cos (2 * (m + 1) * b)) := by
      simp only [hc]
      rw [div_sub_div _ _ h1.ne' h2.ne']
      have e1 : Real.cos ((2 * m + 1) * b / 2) * Real.sin ((2 * ((m + 1 : ℕ) : ℝ) + 1) * b / 2) -
          Real.sin ((2 * m + 1) * b / 2) * Real.cos ((2 * ((m + 1 : ℕ) : ℝ) + 1) * b / 2) =
          Real.sin b := by
        have : b = (2 * ((m + 1 : ℕ) : ℝ) + 1) * b / 2 - (2 * m + 1) * b / 2 := by push_cast; ring
        conv_rhs => rw [this, Real.sin_sub]
        ring
      have e2 : Real.cos b - Real.cos (2 * (m + 1) * b) =
          2 * (Real.sin ((2 * m + 1) * b / 2) * Real.sin ((2 * ((m + 1 : ℕ) : ℝ) + 1) * b / 2)) := by
        rw [Real.cos_sub_cos, show (b - 2 * (m + 1) * b) / 2 = -((2 * m + 1) * b / 2) by ring,
          Real.sin_neg]
        have : (b + 2 * (m + 1) * b) / 2 = (2 * ((m + 1 : ℕ) : ℝ) + 1) * b / 2 := by
          push_cast; ring
        rw [this]; ring
      rw [e1, e2, mul_div_mul_left _ _ two_ne_zero]
    have hpos : 0 < Real.cos b - Real.cos (2 * (m + 1) * b) := by
      have h3 : b < 2 * (m + 1) * b := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have h4 := Real.cos_lt_cos_of_nonneg_of_le_pi hb0.le (by nlinarith) h3
      linarith
    rw [e]
    calc _ ≤ Real.sin a / (Real.cos b - Real.cos (2 * (m + 1) * b)) :=
          div_le_div_of_nonneg_left hsa.le hpos (by linarith)
      _ = _ := by field_simp
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub']
  have hcb : 0 < Real.cos (b / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcN : -(Real.sin (b / 2) / Real.cos (b / 2)) ≤ c N := by
    have h1 := hs N le_rfl
    have h2 : 0 ≤ Real.cos (N * b) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by have : 0 ≤ (N : ℝ) * b := by positivity
          linarith) (by linarith)
    have h3 : c N + Real.sin (b / 2) / Real.cos (b / 2) =
        Real.cos (N * b) / (Real.sin ((2 * N + 1) * b / 2) * Real.cos (b / 2)) := by
      rw [show (N : ℝ) * b = (2 * N + 1) * b / 2 - b / 2 by ring, Real.cos_sub]
      simp only [hc]
      field_simp
    have h4 : 0 ≤ Real.cos (N * b) / (Real.sin ((2 * N + 1) * b / 2) * Real.cos (b / 2)) := by
      positivity
    linarith
  have hc0 : c 0 = Real.cos (b / 2) / Real.sin (b / 2) := by simp [hc]
  have h2 : Real.sin b = 2 * Real.sin (b / 2) * Real.cos (b / 2) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  calc _ ≤ Real.sin a / (2 * Real.sin b) * (c 0 + Real.sin (b / 2) / Real.cos (b / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by
        have h3 : c 0 + Real.sin (b / 2) / Real.cos (b / 2) = 2 / Real.sin b := by
          rw [hc0, div_add_div _ _ hsb2.ne' hcb.ne', h2, div_eq_div_iff (by positivity)
            (by positivity)]
          linear_combination
            2 * Real.sin (b / 2) * Real.cos (b / 2) * Real.sin_sq_add_cos_sq (b / 2)
        rw [h3]
        field_simp

/-! ## The quadratic form -/

theorem two_sum_mul_le (x y : ℝ) : |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := by
  rw [abs_mul, ← sq_abs x, ← sq_abs y]; nlinarith [sq_nonneg (|x| - |y|)]

/-- A symmetric form with a dominant diagonal. -/
theorem schur_lower {ι : Type*} [DecidableEq ι] (s : Finset ι) (b : ι → ℝ) (Φ M : ι → ι → ℝ)
    {Φ₀ B : ℝ} (hd : ∀ i ∈ s, Φ i i = Φ₀) (hM : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → |Φ i j| ≤ M i j)
    (hsym : ∀ i j, M i j = M j i) (hB : ∀ i ∈ s, ∑ j ∈ s.erase i, M i j ≤ B) :
    (Φ₀ - B) * ∑ i ∈ s, b i ^ 2 ≤ ∑ i ∈ s, ∑ j ∈ s, b i * b j * Φ i j := by
  have h1 : ∀ i ∈ s, ∑ j ∈ s, b i * b j * Φ i j =
      Φ₀ * b i ^ 2 + ∑ j ∈ s.erase i, b i * b j * Φ i j := fun i hi => by
    rw [← Finset.add_sum_erase _ _ hi, hd i hi]; ring
  have h2 : ∀ i ∈ s, -(∑ j ∈ s.erase i, (b i ^ 2 + b j ^ 2) / 2 * M i j) ≤
      ∑ j ∈ s.erase i, b i * b j * Φ i j := fun i hi => by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    obtain ⟨hji, hj⟩ := Finset.mem_erase.1 hj
    have h3 := hM i hi j hj hji
    have h4 := mul_le_mul (two_sum_mul_le (b i) (b j)) h3 (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h4
    linarith [neg_abs_le (b i * b j * Φ i j)]
  have h5 : ∑ i ∈ s, ∑ j ∈ s.erase i, (b i ^ 2 + b j ^ 2) / 2 * M i j =
      ∑ i ∈ s, b i ^ 2 * ∑ j ∈ s.erase i, M i j := by
    have e1 : ∑ i ∈ s, ∑ j ∈ s.erase i, (b i ^ 2 + b j ^ 2) / 2 * M i j =
        (∑ i ∈ s, ∑ j ∈ s.erase i, b i ^ 2 * M i j) / 2 +
          (∑ i ∈ s, ∑ j ∈ s.erase i, b j ^ 2 * M i j) / 2 := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ i ∈ s, ∑ j ∈ s.erase i, b j ^ 2 * M i j =
        ∑ i ∈ s, ∑ j ∈ s.erase i, b i ^ 2 * M i j := by
      rw [Finset.sum_comm' (t' := s) (s' := fun j => s.erase j) (by
        intro x y
        simp only [Finset.mem_erase]
        exact ⟨fun h => ⟨⟨h.2.1.symm, h.1⟩, h.2.2⟩, fun h => ⟨h.1.2, h.1.1.symm, h.2⟩⟩)]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym]
    rw [e1, e2, add_halves]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h6 := Finset.sum_le_sum h2
  rw [Finset.sum_neg_distrib, h5] at h6
  have h7 : ∑ i ∈ s, b i ^ 2 * ∑ j ∈ s.erase i, M i j ≤ ∑ i ∈ s, b i ^ 2 * B :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hB i hi) (sq_nonneg _)
  rw [← Finset.sum_mul] at h7
  linarith

/-! ## Separated points -/

/-- For points in `[δ, π]` with distances at least `δ`, a decreasing function is compared with its values
at the multiples of `δ`. -/
theorem sum_sep_le {ι : Type*} [DecidableEq ι] {Q : Finset ι} {u : ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {g : ℝ → ℝ} (hg : AntitoneOn g (Set.Icc δ Real.pi)) (h0 : ∀ v ∈ Set.Icc δ Real.pi, 0 ≤ g v)
    (hQ : ∀ i ∈ Q, u i ∈ Set.Icc δ Real.pi) (hsep : ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → δ ≤ |u i - u j|) :
    ∑ i ∈ Q, g (u i) ≤ ∑ m ∈ Finset.range ⌊Real.pi / δ⌋₊, g (((m : ℝ) + 1) * δ) := by
  set κ : ι → ℕ := fun i => ⌊u i / δ⌋₊ - 1 with hκ
  have h1 : ∀ i ∈ Q, 1 ≤ ⌊u i / δ⌋₊ := fun i hi => by
    refine Nat.le_floor ?_
    rw [Nat.cast_one, one_le_div hδ]
    exact (hQ i hi).1
  have hκ1 : ∀ i ∈ Q, ((κ i : ℕ) : ℝ) + 1 = ⌊u i / δ⌋₊ := fun i hi => by
    have := h1 i hi
    have h2 : κ i + 1 = ⌊u i / δ⌋₊ := by simp only [hκ]; omega
    exact_mod_cast h2
  have hle : ∀ i ∈ Q, (((κ i : ℕ) : ℝ) + 1) * δ ≤ u i := fun i hi => by
    rw [hκ1 i hi, ← le_div_iff₀ hδ]
    exact Nat.floor_le (div_nonneg (hδ.le.trans (hQ i hi).1) hδ.le)
  have hge : ∀ m : ℕ, δ ≤ ((m : ℝ) + 1) * δ := fun m => by
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hinj : Set.InjOn κ Q := fun i hi j hj hij => by
    by_contra hne
    have h2 := hsep i hi j hj hne
    have h3 := h1 i hi
    have h4 := h1 j hj
    have h5 : ⌊u i / δ⌋₊ = ⌊u j / δ⌋₊ := by simp only [hκ] at hij; omega
    have a1 := Nat.floor_le (div_nonneg (hδ.le.trans (hQ i hi).1) hδ.le)
    have a2 := Nat.floor_le (div_nonneg (hδ.le.trans (hQ j hj).1) hδ.le)
    have b1 := Nat.lt_floor_add_one (u i / δ)
    have b2 := Nat.lt_floor_add_one (u j / δ)
    rw [h5] at a1 b1
    have h6 : |u i / δ - u j / δ| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at h6
    linarith
  calc ∑ i ∈ Q, g (u i) ≤ ∑ i ∈ Q, g ((((κ i : ℕ) : ℝ) + 1) * δ) :=
        Finset.sum_le_sum fun i hi =>
          hg ⟨hge _, (hle i hi).trans (hQ i hi).2⟩ (hQ i hi) (hle i hi)
    _ = ∑ m ∈ Q.image κ, g (((m : ℝ) + 1) * δ) :=
        (Finset.sum_image (f := fun m : ℕ => g (((m : ℝ) + 1) * δ)) hinj).symm
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun m hm _ => h0 _ ⟨hge m, ?_⟩
        · intro m hm
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hm
          rw [Finset.mem_range]
          have h2 : ⌊u i / δ⌋₊ ≤ ⌊Real.pi / δ⌋₊ :=
            Nat.floor_le_floor (div_le_div_of_nonneg_right (hQ i hi).2 hδ.le)
          have := h1 i hi
          simp only [hκ]
          omega
        · have h2 : m + 1 ≤ ⌊Real.pi / δ⌋₊ := Finset.mem_range.1 hm
          rw [← le_div_iff₀ hδ]
          have h3 : ((m : ℝ) + 1) ≤ ⌊Real.pi / δ⌋₊ := by exact_mod_cast h2
          exact h3.trans (Nat.floor_le (by positivity))

/-- The points `u s`, `s ∈ P`, have distances at least `δ` on the circle of length `2π`. -/
def CircSep {ι : Type*} (δ : ℝ) (P : Finset ι) (u : ι → ℝ) : Prop :=
  ∀ s ∈ P, ∀ t ∈ P, s ≠ t → ∀ k : ℤ, δ ≤ |u s - u t + 2 * Real.pi * k|

/-- Each distance occurs at most twice. -/
theorem sum_circ_le {ι : Type*} [DecidableEq ι] {P : Finset ι} {u : ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : CircSep δ P u) {F g : ℝ → ℝ}
    (hF : Function.Periodic F (2 * Real.pi)) (hev : ∀ u, F (-u) = F u)
    (hg : AntitoneOn g (Set.Icc δ Real.pi)) (h0 : ∀ v ∈ Set.Icc δ Real.pi, 0 ≤ g v)
    (hFg : ∀ v ∈ Set.Icc δ Real.pi, F v ≤ g v) {t : ι} (ht : t ∈ P) :
    ∑ s ∈ P.erase t, F (u s - u t) ≤
      2 * ∑ m ∈ Finset.range ⌊Real.pi / δ⌋₊, g (((m : ℝ) + 1) * δ) := by
  set ρ : ι → ℝ := fun s => toIocMod Real.two_pi_pos (-Real.pi) (u s - u t) with hρ
  have h1 : ∀ s, ∃ k : ℤ, ρ s = u s - u t + 2 * Real.pi * k := fun s =>
    ⟨-toIocDiv Real.two_pi_pos (-Real.pi) (u s - u t), by
      have := self_sub_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) (u s - u t)
      rw [zsmul_eq_mul] at this
      simp only [hρ]
      rw [← this]
      push_cast
      ring⟩
  have h2 : ∀ s, F (u s - u t) = F (ρ s) := fun s => by
    have := self_sub_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) (u s - u t)
    simp only [hρ]
    rw [← this, hF.sub_zsmul_eq]
  have h3 : ∀ s, -Real.pi < ρ s ∧ ρ s ≤ Real.pi := fun s => by
    have := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) (u s - u t)
    exact ⟨this.1, this.2.trans (by linarith)⟩
  have h4 : ∀ s ∈ P.erase t, δ ≤ |ρ s| := fun s hs => by
    obtain ⟨k, hk⟩ := h1 s
    rw [hk]
    exact hsep s (Finset.mem_of_mem_erase hs) t ht (Finset.ne_of_mem_erase hs) k
  have h5 : ∀ s ∈ P.erase t, ∀ s' ∈ P.erase t, s ≠ s' → δ ≤ |ρ s - ρ s'| := fun s hs s' hs' hne => by
    obtain ⟨k, hk⟩ := h1 s
    obtain ⟨k', hk'⟩ := h1 s'
    have := hsep s (Finset.mem_of_mem_erase hs) s' (Finset.mem_of_mem_erase hs') hne (k - k')
    rw [hk, hk']
    refine this.trans (le_of_eq ?_)
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl fun s _ => h2 s,
    ← Finset.sum_filter_add_sum_filter_not (P.erase t) fun s => 0 < ρ s, two_mul]
  refine add_le_add ?_ ?_
  · refine (Finset.sum_le_sum fun s hs => ?_).trans
      (sum_sep_le (Q := (P.erase t).filter fun s => 0 < ρ s) (u := ρ) hδ hg h0 ?_ ?_)
    · obtain ⟨hs, hp⟩ := Finset.mem_filter.1 hs
      have := h4 s hs
      rw [abs_of_pos hp] at this
      exact hFg _ ⟨this, (h3 s).2⟩
    · intro s hs
      obtain ⟨hs, hp⟩ := Finset.mem_filter.1 hs
      have := h4 s hs
      rw [abs_of_pos hp] at this
      exact ⟨this, (h3 s).2⟩
    · exact fun s hs s' hs' => h5 s (Finset.mem_filter.1 hs).1 s' (Finset.mem_filter.1 hs').1
  · refine (Finset.sum_le_sum fun s hs => ?_).trans
      (sum_sep_le (Q := (P.erase t).filter fun s => ¬ 0 < ρ s) (u := fun s => -ρ s) hδ hg h0 ?_ ?_)
    · obtain ⟨hs, hp⟩ := Finset.mem_filter.1 hs
      have := h4 s hs
      rw [abs_of_nonpos (not_lt.1 hp)] at this
      rw [← hev]
      exact hFg _ ⟨this, by linarith [(h3 s).1]⟩
    · intro s hs
      obtain ⟨hs, hp⟩ := Finset.mem_filter.1 hs
      have := h4 s hs
      rw [abs_of_nonpos (not_lt.1 hp)] at this
      exact ⟨this, by linarith [(h3 s).1]⟩
    · intro s hs s' hs' hne
      have := h5 s (Finset.mem_filter.1 hs).1 s' (Finset.mem_filter.1 hs').1 hne
      rwa [← abs_neg, neg_sub', ] at this

/-- The constant in Ingham's inequality for the gap `δ`. -/
def ingC (δ : ℝ) (p : ℕ) : ℝ := Real.sin (Real.pi / (2 * p)) / 2 *
  (1 / Real.sin (Real.pi / (4 * p)) ^ 2 - 4 / Real.sin (δ / 2) ^ 2)

/-- The trigonometric sums control the coefficients. -/
theorem ingham {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ Real.pi)
    (hpδ : Real.pi < p * δ) {P : Finset ι} {u : ι → ℝ} (hsep : CircSep δ P u) (b : ι → ℝ) :
    ingC δ p * ∑ s ∈ P, b s ^ 2 ≤
      ∑ k ∈ Finset.range p, (if k = 0 then 1 else 2) * Real.cos (k * (Real.pi / (2 * p))) *
        ((∑ s ∈ P, b s * Real.cos (k * u s)) ^ 2 + (∑ s ∈ P, b s * Real.sin (k * u s)) ^ 2) := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  set a := Real.pi / (2 * p) with ha
  have ha0 : 0 < a := by positivity
  have haδ : a < δ / 2 := by
    rw [ha, div_lt_div_iff₀ (by positivity) two_pos]; linarith
  have ha2 : a ≤ Real.pi / 2 := by linarith
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)
  set g : ℝ → ℝ := fun u => Real.sin a / (Real.cos a - Real.cos u) with hg
  have hcos : ∀ u ∈ Set.Icc δ Real.pi, Real.cos u < Real.cos a := fun u hu =>
    Real.cos_lt_cos_of_nonneg_of_le_pi ha0.le hu.2 (by linarith [hu.1])
  have hganti : AntitoneOn g (Set.Icc δ Real.pi) := fun u hu v hv huv =>
    div_le_div_of_nonneg_left hsa.le (sub_pos.2 (hcos u hu))
      (sub_le_sub_left (Real.cos_le_cos_of_nonneg_of_le_pi (hδ.le.trans hu.1) hv.2 huv) _)
  have hg0 : ∀ v ∈ Set.Icc δ Real.pi, 0 ≤ g v := fun v hv =>
    div_nonneg hsa.le (sub_nonneg.2 (hcos v hv).le)
  have hKneg : ∀ u, ingK a p (-u) = ingK a p u := fun u => by
    simp only [ingK, mul_neg, Real.cos_neg]
  have hKper : Function.Periodic (ingK a p) (2 * Real.pi) := fun u => by
    simp only [ingK]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_add, Real.cos_add_nat_mul_two_pi]
  have hS := schur_lower P b (fun r s => ingK a p (u s - u r))
    (fun r s => |ingK a p (u s - u r)|) (Φ₀ := Real.sin a / (2 * Real.sin (a / 2) ^ 2))
    (B := 2 * Real.sin a / Real.sin (δ / 2) ^ 2) (fun r _ => ?_) (fun r hr s hs hsr => le_rfl)
    (fun r s => by rw [← hKneg, neg_sub]) (fun r hr => ?_)
  · refine le_trans (le_of_eq ?_) (hS.trans (le_of_eq ?_))
    · rw [ingC, show Real.pi / (4 * p) = a / 2 by rw [ha]; ring]
      ring
    · have e1 : ∀ k : ℕ, (∑ r ∈ P, b r * Real.cos (k * u r)) ^ 2 +
          (∑ r ∈ P, b r * Real.sin (k * u r)) ^ 2 =
          ∑ r ∈ P, ∑ s ∈ P, b r * b s * Real.cos (k * (u s - u r)) := fun k => by
        rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [mul_sub, Real.cos_sub]; ring
      simp only [e1, ingK, Finset.mul_sum]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => ?_
      ring
  · rw [sub_self]
    have h := ingK_eq hp 0
    rw [mul_zero, Real.cos_zero, mul_one, ← ha] at h
    have h2 : 1 - Real.cos a = 2 * Real.sin (a / 2) ^ 2 := by
      have := Real.cos_two_mul (a / 2)
      rw [show 2 * (a / 2) = a by ring, Real.cos_sq'] at this
      linarith
    rw [h2] at h
    have h3 : 0 < Real.sin (a / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [eq_div_iff (by positivity)]
    exact h
  · refine (sum_circ_le hδ hsep (F := fun u => |ingK a p u|) (fun u => by simp only [hKper u])
      (fun u => by simp only [hKneg]) hganti hg0 (fun v hv => abs_ingK_le hp (hcos v hv) le_rfl) hr).trans ?_
    have h := sum_bound ha0 haδ (by linarith) (N := ⌊Real.pi / δ⌋₊) (by
      rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), ← le_div_iff₀ hδ]
      exact Nat.floor_le (by positivity))
    have e : ∀ m : ℕ, 2 * ((m : ℝ) + 1) * (δ / 2) = (m + 1) * δ := fun m => by ring
    simp only [e] at h
    refine (mul_le_mul_of_nonneg_left h zero_le_two).trans (le_of_eq ?_)
    ring

end ExponentialWindow
