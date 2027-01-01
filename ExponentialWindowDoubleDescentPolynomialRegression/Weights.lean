/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Fit

/-!
# Uniqueness of the orthonormal polynomials, and the function `v`

Orthonormal polynomials of one weight agree up to signs, and the signs cancel in the variance and in
the fit. The last section computes `v` between consecutive integers. Adapted from the Lean package of
our earlier result on equispaced nodes.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-! ## Uniqueness of the orthonormal polynomials -/

section
variable {w : ℝ → ℝ} (hw : IsWeight w)
include hw

theorem phi_eq_or_neg {φ ψ : ℕ → ℝ[X]} (hφ : IsOrthonormal w φ) (hψ : IsOrthonormal w ψ) (k : ℕ) :
    ψ k = φ k ∨ ψ k = -φ k := by
  obtain ⟨c, hc⟩ := exists_comb hw hφ (p := k + 1) (q := ψ k)
    (by rw [hψ.1 k]; exact_mod_cast Nat.lt_succ_self k)
  have hz : ∀ j : Fin (k + 1), (j : ℕ) < k → c j = 0 := fun j hj => by
    obtain ⟨d, hd⟩ := exists_comb hw hψ (p := k) (q := φ j)
      (by rw [hφ.1 j]; exact_mod_cast hj)
    have h1 : form w hw (ψ k) (φ j) = 0 := by
      rw [← hd, comb_apply, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← smul_eq_C_mul, map_smul, form_phi hw hψ, ite_eq_right i.2.ne', smul_zero]
    have h2 : comb φ (k + 1) (Pi.single j 1) = φ j := by
      simp [comb_apply, Pi.single_apply]
    rw [← hc, ← h2, form_comb hw hφ] at h1
    simpa [Pi.single_apply] using h1
  have h3 : ψ k = C (c (Fin.last k)) * φ k := by
    rw [← hc, comb_apply, Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add, Fin.val_last]
    intro i _
    rw [hz _ (by simp), C_0, zero_mul]
  have h4 : c (Fin.last k) ^ 2 = 1 := by
    have := form_phi hw hψ k k
    rw [h3, ← smul_eq_C_mul, map_smul, map_smul, LinearMap.smul_apply, form_phi hw hφ] at this
    simpa [sq] using this
  rcases mul_self_eq_one_iff.1 ((sq _).symm.trans h4) with h | h
  · left; rw [h3, h, C_1, one_mul]
  · right; rw [h3, h, C_neg, C_1, neg_one_mul]

end

/-- The sign diagonal passes through the pseudoinverse. -/
theorem pinv_mul_diagonal {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) {s : Fin p → ℝ}
    (hs : ∀ k, s k * s k = 1) : pinv (A * diagonal s) = diagonal s * pinv A := by
  have hD : (diagonal s : Matrix (Fin p) (Fin p) ℝ) * diagonal s = 1 := by
    rw [diagonal_mul_diagonal]
    simp [hs]
  have hi : (diagonal s : Matrix (Fin p) (Fin p) ℝ)⁻¹ = diagonal s := inv_eq_right_inv hD
  unfold pinv
  split_ifs
  · have he : (A * diagonal s)ᵀ * (A * diagonal s) = diagonal s * (Aᵀ * A * diagonal s) := by
      simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    rw [he, transpose_mul, diagonal_transpose, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hi]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagonal s) (diagonal s), hD, Matrix.one_mul]
  · rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc A, ← Matrix.mul_assoc (diagonal s), hD,
      Matrix.one_mul, Matrix.mul_assoc]

/-- Two orthonormal sequences of one weight give the same variance and the same fit. -/
theorem variance_fit_congr {w : ℝ → ℝ} (hw : IsWeight w) {φ ψ : ℕ → ℝ[X]}
    (hφ : IsOrthonormal w φ) (hψ : IsOrthonormal w ψ) (n p : ℕ) (x : Fin n → ℝ) :
    variance ψ x p = variance φ x p ∧ ∀ y : Fin n → ℝ, fit ψ x p y = fit φ x p y := by
  have h := phi_eq_or_neg hw hφ hψ
  choose s hs using fun k => show ∃ s : ℝ, s * s = 1 ∧ ψ k = C s * φ k from
    (h k).elim (fun h => ⟨1, by simp, by simp [h]⟩) fun h => ⟨-1, by simp, by simp [h]⟩
  have hD : design ψ x p = design φ x p * diagonal fun k : Fin p => s k := by
    ext i k
    simp [design, (hs k).2, mul_comm]
  have hP : pinv (design ψ x p) = (diagonal fun k : Fin p => s k) * pinv (design φ x p) := by
    rw [hD, pinv_mul_diagonal _ fun k => (hs k).1]
  refine ⟨?_, fun y => ?_⟩
  · simp only [variance, hP, diagonal_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, sq (s k), (hs k).1, one_mul]
  · simp only [fit, hP, ← mulVec_mulVec, mulVec_diagonal]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hs k).2, ← mul_assoc, ← C_mul]
    congr 2
    linear_combination (pinv (design φ x p) *ᵥ y) k * (hs k).1

/-! ## The function `v` -/

theorem invInterp_add {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    invInterp (k + t) = (1 - t) * (1 / k) + t * (1 / (k + 1)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rcases ht.2.eq_or_lt with h | h
  · subst h
    have hf : ⌊(k : ℝ) + 1⌋ = (k : ℤ) + 1 := by
      rw [Int.floor_add_one, Int.floor_natCast]
    simp only [invInterp, hf]
    push_cast
    ring
  · have hf : ⌊(k : ℝ) + t⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [ht.1]
    simp only [invInterp, hf]
    push_cast
    ring

/-- **The function `v`.** It is continuous on `[1, ∞)`, it is `1/k` at every integer `k ≥ 1`, and it
is linear on `[k, k+1]`. -/
theorem invInterp_spec :
    ContinuousOn invInterp (Set.Ici 1) ∧
      ∀ k : ℕ, 1 ≤ k → invInterp k = 1 / k ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, invInterp (k + t) = (1 - t) * (1 / k) + t * (1 / (k + 1)) := by
  refine ⟨?_, fun k hk => ⟨?_, fun t ht => invInterp_add hk ht⟩⟩
  · have hc : ∀ k : ℕ, 1 ≤ k → ContinuousOn invInterp (Set.Icc (k : ℝ) (k + 1)) := fun k hk => by
      have : ContinuousOn (fun m : ℝ => (1 - (m - k)) * (1 / k) + (m - k) * (1 / (k + 1)))
          (Set.Icc (k : ℝ) (k + 1)) := by fun_prop
      refine this.congr fun m hm => ?_
      have h := invInterp_add hk (t := m - k) ⟨by linarith [hm.1], by linarith [hm.2]⟩
      rwa [add_sub_cancel] at h
    intro m hm
    have hm' : (1 : ℝ) ≤ m := hm
    set k := ⌊m⌋₊ with hk
    have hk1 : 1 ≤ k := Nat.le_floor (by simpa using hm')
    have h1 : (k : ℝ) ≤ m := Nat.floor_le (by linarith)
    have h2 : m < k + 1 := Nat.lt_floor_add_one m
    rcases h1.eq_or_lt with he | hlt
    · have hr : ContinuousWithinAt invInterp (Set.Ici m) m := by
        refine ((hc k hk1) m ⟨h1, h2.le⟩).mono_of_mem_nhdsWithin ?_
        rw [he]
        exact Icc_mem_nhdsGE (by linarith)
      rcases hk1.eq_or_lt with h' | h'
      · refine hr.mono fun x hx => ?_
        rw [Set.mem_Ici, ← he, ← h', Nat.cast_one]
        exact hx
      · have hl : ContinuousWithinAt invInterp (Set.Iic m) m := by
          have hkk : ((k - 1 : ℕ) : ℝ) = k - 1 := by
            rw [Nat.cast_sub hk1, Nat.cast_one]
          refine ((hc (k - 1) (by omega)) m ?_).mono_of_mem_nhdsWithin ?_
          · rw [hkk]; constructor <;> linarith
          · rw [hkk, sub_add_cancel, he]
            exact Icc_mem_nhdsLE (by linarith)
        have := hl.union hr
        rw [Set.Iic_union_Ici] at this
        exact this.mono (Set.subset_univ _)
    · exact (((hc k hk1) m ⟨h1, h2.le⟩).continuousAt (Icc_mem_nhds hlt h2)).continuousWithinAt
  · have := invInterp_add hk (t := 0) ⟨le_rfl, zero_le_one⟩
    simpa using this

end ExponentialWindow
