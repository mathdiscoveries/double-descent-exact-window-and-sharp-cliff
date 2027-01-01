/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.ShellMass

/-!
# The mass of a vector in the shells: the inequality

The written section 6.3 with all windows together: if the quadratic form is bounded above, and bounded below on
every window, the part of a vector `c` at the nodes with `2^{-K} ε₁ ≤ |x_i| < ε₁` is at most a constant times `|Aᵀ c|²/n`
plus a small part of `|c|²`. Here `A` is the design matrix in the Chebyshev basis. In the setting of
`sharp_cliff`, `exists_shell_mass` in `ShellBound.lean` checks this for `n ≤ p ≤ Γ n` with
`p ≥ γ₊ n - c'' n u^q`, where `u = 2^{-K} ε₁` and `n u^{q+1} ≥ B (K + 1)`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

/-- The windows of all shells. -/
def shellW (m : ℕ → ℕ) (ε₁ : ℝ) (K : ℕ) : Finset (Σ _ : ℕ, ℤ) := (Finset.range K).sigma fun k => shellJ (m k) (ε₁ / 2 ^ k)

theorem sum_shellW (m : ℕ → ℕ) (ε₁ : ℝ) (K : ℕ) (P : (Σ _ : ℕ, ℤ) → Prop) [DecidablePred P] (f : (Σ _ : ℕ, ℤ) → ℝ) :
    ∑ j ∈ (shellW m ε₁ K).filter P, f j = ∑ k ∈ Finset.range K, ∑ j ∈ (shellJ (m k) (ε₁ / 2 ^ k)).filter (fun j => P ⟨k, j⟩), f ⟨k, j⟩ := by
  rw [Finset.sum_filter, shellW, Finset.sum_sigma]
  exact Finset.sum_congr rfl fun k _ => (Finset.sum_filter _ _).symm

/-- The dyadic shell of a number. -/
theorem exists_shell {ε₁ y : ℝ} (hε₁ : 0 < ε₁) {K : ℕ} (h1 : ε₁ / 2 ^ K ≤ |y|) (h2 : |y| < ε₁) :
    ∃ k < K, ε₁ / 2 ^ k / 2 ≤ |y| ∧ |y| ≤ ε₁ / 2 ^ k := by
  classical
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · rw [h0, pow_zero, div_one] at h1; linarith
    · exact h0
  have hex : ∃ k : ℕ, ε₁ / 2 ^ (k + 1) ≤ |y| := ⟨K - 1, by rwa [Nat.sub_add_cancel hK]⟩
  have hk := Nat.find_spec hex
  have hkK : Nat.find hex ≤ K - 1 := Nat.find_min' hex (by rwa [Nat.sub_add_cancel hK])
  refine ⟨Nat.find hex, by omega, ?_, ?_⟩
  · rw [div_div, ← pow_succ]; exact hk
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0, pow_zero, div_one]; exact h2.le
    · have := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      rw [Nat.sub_add_cancel h0, not_le] at this
      exact this.le

theorem sum_shellW_far {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ 1) (K : ℕ) (m : ℕ → ℕ) (hm : ∀ k < K, 1 ≤ m k) {A' R : ℝ}
    (hA : ∀ k < K, A' ≤ m k * (ε₁ / 2 ^ k)) (hA4 : 4 ≤ A') (hR : 1 ≤ R) (hjb : ∀ k < K, ∀ j ∈ shellJ (m k) (ε₁ / 2 ^ k), |(j : ℝ) / m k| ≤ 1)
    {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) (P : (Σ _ : ℕ, ℤ) → Prop) [DecidablePred P] (hP : ∀ j, P j → ¬|y - (j.2 : ℝ) / m j.1| ≤ R / m j.1) :
    ∑ j ∈ (shellW m ε₁ K).filter P, (shellP (m j.1) j.2).eval y ^ 2 ≤ 3 * (1024 / R) + K * (4096 / A') := by
  rw [sum_shellW]
  refine sum_shells_le hε₁ hε K m hm hA hA4 hy _ (fun k => Finset.filter_subset _ _) (fun k hk => ?_) (by positivity)
  refine sum_shell_far (hm k hk) (fun j hj => hjb k hk j (Finset.mem_filter.1 hj).1) hy hR fun j hj => ?_
  have hm0 : (0 : ℝ) < m k := by exact_mod_cast hm k hk
  have h1 := hP _ (Finset.mem_filter.1 hj).2
  simp only [not_le] at h1
  have h5 : (m k : ℝ) * y - j = m k * (y - (j : ℝ) / m k) := by field_simp
  rw [h5, abs_mul, abs_of_pos hm0]
  rw [div_lt_iff₀ hm0] at h1
  linarith

theorem le_sum_shellW {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ 1) {K : ℕ} {m : ℕ → ℕ} (hm : ∀ k < K, 1 ≤ m k) {A' : ℝ}
    (hA : ∀ k < K, A' ≤ m k * (ε₁ / 2 ^ k)) (hA4 : 4 ≤ A') {y : ℝ} (h1 : ε₁ / 2 ^ K ≤ |y|) (h2 : |y| < ε₁) :
    ((4 / Real.pi ^ 2) ^ 2) ^ 2 ≤ ∑ j ∈ shellW m ε₁ K, (shellP (m j.1) j.2).eval y ^ 2 := by
  obtain ⟨k, hk, h4, h5⟩ := exists_shell hε₁ h1 h2
  have hm0 : (0 : ℝ) < m k := by exact_mod_cast hm k hk
  have hu : ε₁ / 2 ^ k ≤ 1 := (div_le_self hε₁.le (one_le_pow₀ (by norm_num))).trans hε
  obtain ⟨j, hj, h6⟩ := exists_shellJ (hm k hk) (by positivity) hu (by linarith [hA k hk]) h4 h5
  have h7 : ((4 / Real.pi ^ 2) ^ 2) ^ 2 ≤ (shellP (m k) j).eval y ^ 2 := by
    rw [eval_shellP]
    exact pow_le_pow_left₀ (by positivity) (le_cutP (hm k hk) 2 h6) 2
  have h8 := sum_shellW m ε₁ K (fun _ => True) fun j => (shellP (m j.1) j.2).eval y ^ 2
  simp only [Finset.filter_true] at h8
  rw [h8]
  refine h7.trans ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => ∑ j ∈ shellJ (m k) (ε₁ / 2 ^ k), (shellP (m k) j).eval y ^ 2)
    (fun k _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_range.2 hk))
  exact Finset.single_le_sum (f := fun j => (shellP (m k) j).eval y ^ 2) (fun _ _ => sq_nonneg _) hj

/-- `mass_le` for the windows of all shells, with the sums of the cut-offs put in. -/
theorem shell_mass_core {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ 1) (K : ℕ) (m : ℕ → ℕ) (hm : ∀ k < K, 1 ≤ m k) {A' R C : ℝ}
    (hA : ∀ k < K, A' ≤ m k * (ε₁ / 2 ^ k)) (hA4 : 4 ≤ A') (hAK : K * (4096 / A') ≤ 1) (hR : 1 ≤ R) (hC : 0 < C)
    {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) {p : ℕ} (hmp : ∀ k < K, 4 * m k ≤ p)
    (hup : ∀ v : Fin n → ℝ, qf chebOrth x p v ≤ C * n * ∑ i, v i ^ 2)
    (hlow : ∀ k < K, ∀ j ∈ shellJ (m k) (ε₁ / 2 ^ k), ∀ v : Fin n → ℝ, (∀ i ∉ Finset.univ.filter (fun i => |x i - (j : ℝ) / m k| ≤ R / m k), v i = 0) →
      (n / 32 : ℝ) * ∑ i, v i ^ 2 ≤ qf chebOrth x (p - 4 * m k) v) (c : Fin n → ℝ) :
    (n / 32 : ℝ) * ((4 / Real.pi ^ 2) ^ 2) ^ 2 * ∑ i ∈ Finset.univ.filter (fun i => ε₁ / 2 ^ K ≤ |x i| ∧ |x i| < ε₁), c i ^ 2 ≤
      2 * 3082 * qf chebOrth x p c + (2 * (C * n) + n / 32) * (3 * (1024 / R) + K * (4096 / A')) * ∑ i, c i ^ 2 := by
  have hu : ∀ k : ℕ, 0 < ε₁ / 2 ^ k ∧ ε₁ / 2 ^ k ≤ 1 := fun k =>
    ⟨by positivity, (div_le_self hε₁.le (one_le_pow₀ (by norm_num))).trans hε⟩
  have hjb : ∀ k < K, ∀ j ∈ shellJ (m k) (ε₁ / 2 ^ k), |(j : ℝ) / m k| ≤ 1 := fun k hk j hj =>
    ((mem_shellJ (hm k hk) (hu k).2).1 hj).2.trans (hu k).2
  refine mass_le (shellW m ε₁ K) (fun j => shellP (m j.1) j.2) (fun j => p - 4 * m j.1) x
    (fun j => Finset.univ.filter fun i => |x i - (j.2 : ℝ) / m j.1| ≤ R / m j.1) _ (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_ c
  · intro j hj v hv
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hj
    exact hlow j.1 (Finset.mem_range.1 h1) j.2 h2 v hv
  · intro j hj v
    exact (qf_mono chebOrth x (Nat.sub_le _ _) v).trans (hup v)
  · intro c
    refine sum_cut_le isWeight_arcsine isOrthonormal_chebOrth (fun y hy => ?_) (shellW m ε₁ K) (fun j => shellP (m j.1) j.2) (fun j => p - 4 * m j.1) ?_ ?_ x c
    · rw [arcsine]; have := Real.pi_pos; positivity
    · intro j hj
      obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hj
      have h3 := Finset.mem_range.1 h1
      have := natDegree_shellP (hm j.1 h3) j.2
      have := hmp j.1 h3
      omega
    · intro y hy
      have h1 := sum_shellW m ε₁ K (fun _ => True) fun j => (shellP (m j.1) j.2).eval y ^ 2
      simp only [Finset.filter_true] at h1
      rw [h1]
      refine (sum_shells_le hε₁ hε K m hm hA hA4 (Set.Ioo_subset_Icc_self hy) _ (fun k => subset_rfl) (B := 1027) (fun k hk =>
        sum_shell_all (hm k hk) (hjb k hk) (Set.Ioo_subset_Icc_self hy)) (by norm_num)).trans (by linarith)
  · intro i hi
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hi
    exact le_sum_shellW hε₁ hε hm hA hA4 h1 h2
  · intro i
    refine sum_shellW_far hε₁ hε K m hm hA hA4 hR hjb (hx i) _ fun j hj h => hj ?_
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩

end

end ExponentialWindow
