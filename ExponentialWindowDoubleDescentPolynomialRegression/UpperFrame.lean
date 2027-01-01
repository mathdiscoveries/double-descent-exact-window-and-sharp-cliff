/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.NodeAngles
public import ExponentialWindowDoubleDescentPolynomialRegression.ChebKernel
public import ExponentialWindowDoubleDescentPolynomialRegression.Stability
public import ExponentialWindowDoubleDescentPolynomialRegression.CutPoly

/-!
# An upper bound for sums of exponentials at separated points

For real points `θ_i` with `|θ_i - θ_j| ≥ δ` on an interval of length at most `π` and real `u` the squares
of `∑ u_i cos(k θ_i)` and `∑ u_i sin(k θ_i)` have over `k < p` a sum at most `C (p + 1/(p δ²)) ∑ u_i²`, by
the Fejér kernel. This is the upper bound of section 6.3 of the written proof, there with Selberg's
majorant. The quadratic form of a Dirichlet kernel is in `WindowFrame.lean`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

/-- `|∑ u_i e^{i k θ_i}|²`. -/
def expSq {ι : Type*} (S : Finset ι) (u θ : ι → ℝ) (k : ℝ) : ℝ :=
  (∑ i ∈ S, u i * Real.cos (k * θ i)) ^ 2 + (∑ i ∈ S, u i * Real.sin (k * θ i)) ^ 2

theorem expSq_nonneg {ι : Type*} (S : Finset ι) (u θ : ι → ℝ) (k : ℝ) : 0 ≤ expSq S u θ k := by
  unfold expSq; positivity

theorem expSq_eq {ι : Type*} (S : Finset ι) (u θ : ι → ℝ) (k : ℝ) :
    expSq S u θ k = ∑ i ∈ S, ∑ j ∈ S, u i * u j * Real.cos (k * (θ i - θ j)) := by
  rw [expSq, sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_sub, Real.cos_sub]
  ring

/-- The Fejér kernel as a cosine sum. -/
theorem fejer_sum (m : ℕ) (t : ℝ) : (∑ k ∈ Finset.range m, (if k = 0 then 1 else 2) * (m - k : ℝ) * Real.cos (k * t)) *
    Real.sin (t / 2) ^ 2 = Real.sin (m * t / 2) ^ 2 := by
  by_cases h0 : Real.sin (t / 2) = 0
  · obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.1 h0
    have h1 : Real.sin (m * t / 2) = 0 := by
      rw [show m * t / 2 = ((m * j : ℤ) : ℝ) * Real.pi by push_cast; linear_combination (-(m : ℝ)) * hj]
      exact Real.sin_int_mul_pi _
    rw [h0, h1]
    ring
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : ∑ k ∈ Finset.range (m + 1), (if k = 0 then 1 else 2) * (((m + 1 : ℕ) : ℝ) - k) * Real.cos (k * t) =
        ∑ k ∈ Finset.range m, (if k = 0 then 1 else 2) * (m - k : ℝ) * Real.cos (k * t) + dirK (m + 1) t := by
      have h2 : ∑ k ∈ Finset.range m, (if k = 0 then 1 else 2) * (m - k : ℝ) * Real.cos (k * t) =
          ∑ k ∈ Finset.range (m + 1), (if k = 0 then 1 else 2) * (m - k : ℝ) * Real.cos (k * t) := by
        rw [Finset.sum_range_succ]; simp
      rw [h2, dirK, ingK, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_zero, Real.cos_zero]
      push_cast
      ring
    rw [h1, add_mul, ih]
    have h3 := dirK_mul_sin (p := m + 1) (by omega) h0
    have h4 : dirK (m + 1) t * Real.sin (t / 2) ^ 2 = Real.sin ((((m + 1 : ℕ) : ℝ) - 1 / 2) * t) * Real.sin (t / 2) := by
      rw [← h3]; ring
    rw [h4]
    have e1 : (((m + 1 : ℕ) : ℝ) - 1 / 2) * t = m * t / 2 + ((m + 1 : ℕ) : ℝ) * t / 2 := by push_cast; ring
    have e2 : t / 2 = ((m + 1 : ℕ) : ℝ) * t / 2 - m * t / 2 := by push_cast; ring
    rw [e1, e2, Real.sin_add, Real.sin_sub]
    have c1 := Real.sin_sq_add_cos_sq (m * t / 2)
    have c2 := Real.sin_sq_add_cos_sq (((m + 1 : ℕ) : ℝ) * t / 2)
    linear_combination (Real.sin (((m + 1 : ℕ) : ℝ) * t / 2) ^ 2) * c1 - Real.sin (m * t / 2) ^ 2 * c2

/-- The bound of Schur's test for a symmetric matrix. -/
theorem schur_upper {ι : Type*} [DecidableEq ι] (S : Finset ι) (u : ι → ℝ) (F : ι → ι → ℝ) (hsym : ∀ i j, F i j = F j i)
    {B : ℝ} (hB : ∀ i ∈ S, ∑ j ∈ S, |F i j| ≤ B) : ∑ i ∈ S, ∑ j ∈ S, u i * u j * F i j ≤ B * ∑ i ∈ S, u i ^ 2 := by
  have h1 : ∀ i j, u i * u j * F i j ≤ (u i ^ 2 * |F i j| + u j ^ 2 * |F i j|) / 2 := fun i j => by
    have h2 : u i * u j * F i j ≤ |u i * u j| * |F i j| := by rw [← abs_mul]; exact le_abs_self _
    have h3 := two_sum_mul_le (u i) (u j)
    nlinarith [mul_le_mul_of_nonneg_right h3 (abs_nonneg (F i j))]
  have h4 : ∑ i ∈ S, ∑ j ∈ S, u j ^ 2 * |F i j| = ∑ i ∈ S, ∑ j ∈ S, u i ^ 2 * |F i j| := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym]
  calc ∑ i ∈ S, ∑ j ∈ S, u i * u j * F i j ≤ ∑ i ∈ S, ∑ j ∈ S, (u i ^ 2 * |F i j| + u j ^ 2 * |F i j|) / 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = ∑ i ∈ S, ∑ j ∈ S, u i ^ 2 * |F i j| := by
        simp only [← Finset.sum_div, Finset.sum_add_distrib]
        rw [h4]
        ring
    _ = ∑ i ∈ S, u i ^ 2 * ∑ j ∈ S, |F i j| := by simp only [Finset.mul_sum]
    _ ≤ ∑ i ∈ S, u i ^ 2 * B := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hB i hi) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

theorem sum_expSq_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (u θ : ι → ℝ) (lab : ι → ℤ) (hlab : Set.InjOn lab S)
    {δ : ℝ} (hδ : 0 < δ) (hθ : ∀ i ∈ S, ∀ j ∈ S, |θ i - θ j| ≤ Real.pi)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, δ * |((lab i : ℤ) : ℝ) - lab j| ≤ |θ i - θ j|) {p : ℕ} (hp : 1 ≤ p) :
    ∑ k ∈ Finset.range p, (if k = 0 then 1 else 2) * expSq S u θ k ≤ (4 * p + 4 * Real.pi ^ 2 / (p * δ ^ 2)) * ∑ i ∈ S, u i ^ 2 := by
  have hpi := Real.pi_pos
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  set F : ι → ι → ℝ := fun i j => ∑ k ∈ Finset.range (2 * p), (if k = 0 then 1 else 2) * (((2 * p : ℕ) : ℝ) - k) *
    Real.cos (k * (θ i - θ j)) with hF
  have hsym : ∀ i j, F i j = F j i := fun i j => Finset.sum_congr rfl fun k _ => by
    rw [← Real.cos_neg (k * (θ i - θ j))]; congr 2; ring
  have hdiag : ∀ i, |F i i| ≤ 4 * (p : ℝ) ^ 2 := fun i => by
    have h1 : F i i = ∑ k ∈ Finset.range (2 * p), (if k = 0 then 1 else 2) * (((2 * p : ℕ) : ℝ) - k) :=
      Finset.sum_congr rfl fun k _ => by rw [sub_self, mul_zero, Real.cos_zero, mul_one]
    have h2 : ∀ m : ℕ, ∑ k ∈ Finset.range m, (if k = 0 then (1 : ℝ) else 2) * ((m : ℝ) - k) = (m : ℝ) ^ 2 := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        have h3 : ∑ k ∈ Finset.range m, (if k = 0 then (1 : ℝ) else 2) * (((m + 1 : ℕ) : ℝ) - k) =
            ∑ k ∈ Finset.range m, (if k = 0 then (1 : ℝ) else 2) * ((m : ℝ) - k) +
              ∑ k ∈ Finset.range m, (if k = 0 then (1 : ℝ) else 2) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by push_cast; ring
        have h4 : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), (if k = 0 then (1 : ℝ) else 2) = 2 * m + 1 := fun m => by
          rw [Finset.sum_range_succ']
          simp
          ring
        rw [Finset.sum_range_succ, h3, ih]
        have h5 := h4 m
        rw [Finset.sum_range_succ] at h5
        push_cast
        linear_combination h5
    rw [h1, h2, abs_of_nonneg (by positivity)]
    push_cast
    exact le_of_eq (by ring)
  have hoff : ∀ i ∈ S, ∀ j ∈ S, lab j ≠ lab i → |F i j| ≤ Real.pi ^ 2 / δ ^ 2 * (1 / (((lab i : ℤ) : ℝ) - lab j) ^ 2) := by
    intro i hi j hj hij
    have h1 : 0 < |((lab i : ℤ) : ℝ) - lab j| := abs_pos.2 (sub_ne_zero.2 fun h => hij (by exact_mod_cast h.symm))
    have h2 := hsep i hi j hj
    have h3 := hθ i hi j hj
    set t := θ i - θ j with ht
    have ht0 : 0 < |t| := (mul_pos hδ h1).trans_le h2
    have h4 := fejer_sum (2 * p) t
    have h5 : (|t| / Real.pi) ^ 2 ≤ Real.sin (t / 2) ^ 2 := by
      have h6 := Real.mul_le_sin (x := |t| / 2) (by positivity) (by linarith)
      have h7 : Real.sin (|t| / 2) ^ 2 = Real.sin (t / 2) ^ 2 := by
        rcases abs_cases t with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
        rw [neg_div, Real.sin_neg, neg_sq]
      rw [← h7]
      refine pow_le_pow_left₀ (by positivity) (le_trans (le_of_eq ?_) h6) 2
      field_simp
    have h8 : 0 < (|t| / Real.pi) ^ 2 := by positivity
    have h9 : |F i j| * Real.sin (t / 2) ^ 2 ≤ 1 := by
      rw [← abs_of_nonneg (sq_nonneg (Real.sin (t / 2))), ← abs_mul, hF]
      change |(∑ k ∈ Finset.range (2 * p), _) * _| ≤ 1
      rw [h4, abs_of_nonneg (sq_nonneg _)]
      exact Real.sin_sq_le_one _
    have h10 : |F i j| * (|t| / Real.pi) ^ 2 ≤ 1 := (mul_le_mul_of_nonneg_left h5 (abs_nonneg _)).trans h9
    have h11 : (δ * |((lab i : ℤ) : ℝ) - lab j|) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow, sq_abs] at h11
    have h12 : 0 < (((lab i : ℤ) : ℝ) - lab j) ^ 2 := by rw [← sq_abs]; positivity
    rw [div_mul_div_comm, mul_one, le_div_iff₀ (by positivity)]
    calc |F i j| * (δ ^ 2 * (((lab i : ℤ) : ℝ) - lab j) ^ 2) ≤ |F i j| * |t| ^ 2 := by gcongr
      _ = Real.pi ^ 2 * (|F i j| * (|t| / Real.pi) ^ 2) := by field_simp
      _ ≤ Real.pi ^ 2 * 1 := by gcongr
      _ = _ := mul_one _
  have hrow : ∀ i ∈ S, ∑ j ∈ S, |F i j| ≤ 4 * (p : ℝ) ^ 2 + 4 * Real.pi ^ 2 / δ ^ 2 := fun i hi => by
    rw [← Finset.add_sum_erase S _ hi]
    refine add_le_add (hdiag i) ?_
    have hne : ∀ j ∈ S.erase i, lab j ≠ lab i := fun j hj h =>
      (Finset.mem_erase.1 hj).1 (hlab (Finset.mem_of_mem_erase hj) hi h)
    have h1 := sum_inv_sq_le le_rfl ((lab i : ℤ) : ℝ) ((S.erase i).image lab) fun m hm => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hm
      have h2 : (1 : ℤ) ≤ |lab i - lab j| := Int.one_le_abs (sub_ne_zero.2 (hne j hj).symm)
      exact_mod_cast h2
    rw [Finset.sum_image fun a ha b hb h => hlab (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) h] at h1
    calc ∑ j ∈ S.erase i, |F i j| ≤ ∑ j ∈ S.erase i, Real.pi ^ 2 / δ ^ 2 * (1 / (((lab i : ℤ) : ℝ) - lab j) ^ 2) :=
          Finset.sum_le_sum fun j hj => hoff i hi j (Finset.mem_of_mem_erase hj) (hne j hj)
      _ = Real.pi ^ 2 / δ ^ 2 * ∑ j ∈ S.erase i, 1 / (((lab i : ℤ) : ℝ) - lab j) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ Real.pi ^ 2 / δ ^ 2 * (4 / 1) := by gcongr
      _ = _ := by ring
  have hkey := schur_upper S u F hsym hrow
  have hswap : ∑ k ∈ Finset.range (2 * p), (if k = 0 then 1 else 2) * (((2 * p : ℕ) : ℝ) - k) * expSq S u θ k =
      ∑ i ∈ S, ∑ j ∈ S, u i * u j * F i j := by
    simp only [expSq_eq, hF, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hw : ∀ k : ℕ, (0 : ℝ) ≤ if k = 0 then 1 else 2 := fun k => by split_ifs <;> norm_num
  have hlow : p * ∑ k ∈ Finset.range p, (if k = 0 then 1 else 2) * expSq S u θ k ≤
      ∑ k ∈ Finset.range (2 * p), (if k = 0 then 1 else 2) * (((2 * p : ℕ) : ℝ) - k) * expSq S u θ k := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun k hk => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega : p ≤ 2 * p)) fun k hk _ => ?_)
    · have h1 : (k : ℝ) ≤ p := by exact_mod_cast (Finset.mem_range.1 hk).le
      have h2 := mul_nonneg (hw k) (expSq_nonneg S u θ k)
      push_cast
      nlinarith
    · have h1 : (k : ℝ) ≤ ((2 * p : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_range.1 hk).le
      exact mul_nonneg (mul_nonneg (hw k) (by linarith)) (expSq_nonneg _ _ _ _)
  rw [hswap] at hlow
  have h1 := hlow.trans hkey
  have h2 : (4 * p + 4 * Real.pi ^ 2 / (p * δ ^ 2)) * ∑ i ∈ S, u i ^ 2 =
      ((4 * (p : ℝ) ^ 2 + 4 * Real.pi ^ 2 / δ ^ 2) * ∑ i ∈ S, u i ^ 2) / p := by field_simp
  rw [h2, le_div_iff₀ hp0]
  linarith

/-- The upper bound for the matrix `A Aᵀ` at the nodes, in the Chebyshev basis. -/
theorem exists_upper_frame {r : ℝ → ℝ} (hr : IsDesign r) (Γ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (closed : Bool) (n : ℕ), 2 ≤ n →
    ∀ x : Fin n → ℝ, IsNodes r closed n x → ∀ p : ℕ, n ≤ 2 * p → (p : ℝ) ≤ Γ * n → ∀ (S : Finset (Fin n)) (u : Fin n → ℝ),
      ∑ k ∈ Finset.range p, (if k = 0 then 1 else 2) * expSq S u (fun i => Real.arccos (x i)) k ≤ C * n * ∑ i ∈ S, u i ^ 2 := by
  have hpi := Real.pi_pos
  have hR := zero_lt_one.trans_le hr.one_le_ratioMax
  refine ⟨4 * |Γ| + 8 * ratioMax r ^ 2, by positivity, fun closed n hn x hx p hnp hp S u => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hp1 : 1 ≤ p := by omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
  have h1 := sum_expSq_le S u (fun i => Real.arccos (x i)) (fun i => ((i : ℕ) : ℤ))
    (fun i _ j _ h => by simpa [Fin.ext_iff] using h) (δ := Real.pi / (n * ratioMax r)) (by positivity)
    (fun i _ j _ => by
      have h1 := Real.arccos_nonneg (x i)
      have h2 := Real.arccos_nonneg (x j)
      have h3 := Real.arccos_le_pi (x i)
      have h4 := Real.arccos_le_pi (x j)
      rw [abs_le]; constructor <;> linarith)
    (fun i _ j _ => by
      have h1 := abs_angle_gap hr hn hx j i
      rw [abs_sub_comm (Real.arccos (x i))]
      push_cast
      calc Real.pi / (n * ratioMax r) * |((i : ℕ) : ℝ) - (j : ℕ)| = Real.pi * |((i : ℕ) : ℝ) - (j : ℕ)| / (n * ratioMax r) := by ring
        _ ≤ _ := h1) hp1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have h2 : 4 * Real.pi ^ 2 / (p * (Real.pi / (n * ratioMax r)) ^ 2) = 4 * ratioMax r ^ 2 * n * (n / p) := by field_simp
  have h3 : (n : ℝ) / p ≤ 2 := by rw [div_le_iff₀ hp0]; exact_mod_cast hnp
  have h4 : 4 * ratioMax r ^ 2 * n * (n / p) ≤ 4 * ratioMax r ^ 2 * n * 2 := by gcongr
  have h5 : (p : ℝ) ≤ |Γ| * n := hp.trans (by gcongr; exact le_abs_self _)
  rw [h2]
  linarith

end

end ExponentialWindow
