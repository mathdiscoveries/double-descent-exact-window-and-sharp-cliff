/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.CentralMass

/-!
# The mass of a vector in the shells: the choice of the constants

The windows of `shell_mass_core` with `m_k = ⌈β n u_k^q⌉`, `u_k = 2^{-k} ε₁`. Their lower bounds are
`exists_inner_window`, and the upper bound is `exists_upper_frame`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

theorem window_count {β c' n u q : ℝ} {m : ℕ} (hn : 0 < n) (hu : 0 < u) (hu1 : u ≤ 1) (hq : 0 < q) (hβ0 : 0 < β) (hβ : 16 * β ≤ c') (hβ1 : 16 * β ≤ 1)
    (hB : 16 / c' ≤ n * u ^ (q + 1)) (hB2 : 8 ≤ n * u ^ (q + 1)) (hm : m = ⌈β * n * u ^ q⌉₊) :
    1 ≤ m ∧ β * n * u ^ q ≤ m ∧ (4 * m : ℝ) ≤ c' / 2 * (n * u ^ q) ∧ (4 * m : ℝ) ≤ n := by
  have hc' : 0 < c' := by linarith
  have h1 : u ^ (q + 1) ≤ u ^ q := Real.rpow_le_rpow_of_exponent_ge hu hu1 (by linarith)
  have h0 : u ^ q ≤ 1 := Real.rpow_le_one hu.le hu1 hq.le
  have h2 : n * u ^ (q + 1) ≤ n * u ^ q := by gcongr
  have h3 : 0 < β * n * u ^ q := by positivity
  have h4 : (m : ℝ) < β * n * u ^ q + 1 := by rw [hm]; exact Nat.ceil_lt_add_one h3.le
  have h5 : n * u ^ q ≤ n := mul_le_of_le_one_right hn.le h0
  have h6 : 16 ≤ c' * (n * u ^ q) := by
    have := hB.trans h2
    rwa [div_le_iff₀ hc', mul_comm] at this
  have h7 : 0 < n * u ^ q := by positivity
  have h8 : 16 * (β * n * u ^ q) ≤ c' * (n * u ^ q) := by
    have := mul_le_mul_of_nonneg_right hβ h7.le
    linarith
  have h9 : 16 * (β * n * u ^ q) ≤ 1 * (n * u ^ q) := by
    have := mul_le_mul_of_nonneg_right hβ1 h7.le
    linarith
  refine ⟨?_, ?_, by linarith, by linarith⟩
  · rw [hm]; exact Nat.ceil_pos.2 h3
  · rw [hm]; exact Nat.le_ceil _

theorem mass_solve {n c₂ Q M S C E δ : ℝ} (hn : 0 < n) (hc₂ : 0 < c₂) (hS : 0 ≤ S) (hC : 0 < C) (hE : E ≤ δ * c₂ / (64 * C + 1))
    (h : n / 32 * c₂ * M ≤ 2 * 3082 * Q + (2 * (C * n) + n / 32) * E * S) : M ≤ 197248 / c₂ / n * Q + δ * S := by
  have h1 : (2 * (C * n) + n / 32) * E * S ≤ n / 32 * c₂ * (δ * S) := by
    have h2 : (2 * (C * n) + n / 32) * E ≤ n / 32 * c₂ * δ := by
      calc (2 * (C * n) + n / 32) * E ≤ (2 * (C * n) + n / 32) * (δ * c₂ / (64 * C + 1)) := by gcongr
        _ = _ := by field_simp; ring
    calc _ ≤ n / 32 * c₂ * δ * S := by gcongr
      _ = _ := by ring
  refine le_of_mul_le_mul_left ?_ (show 0 < n / 32 * c₂ by positivity)
  calc n / 32 * c₂ * M ≤ 2 * 3082 * Q + n / 32 * c₂ * (δ * S) := by linarith
    _ = _ := by field_simp; ring

/-- The bound for the shells `2^{-K} ε₁ ≤ |x| < ε₁`. -/
theorem exists_shell_mass {r : ℝ → ℝ} {q κ : ℝ} (hr : IsDesign r) (hp : IsPeaked r) (hq : 0 < q) (hκ : 0 < κ) (hk : HasPowerPeak r q κ) (Γ : ℝ) :
    ∃ c'' : ℝ, 0 < c'' ∧ ∀ δ : ℝ, 0 < δ → ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ 1 / 4 ∧ ∃ B : ℝ, 0 < B ∧
      ∀ (closed : Bool) (n : ℕ), 2 ≤ n → ∀ x : Fin n → ℝ, IsNodes r closed n x → ∀ K : ℕ, B * (K + 1) ≤ n * (ε₁ / 2 ^ K) ^ (q + 1) →
        ∀ p : ℕ, n ≤ p → (p : ℝ) ≤ Γ * n → r 0 * n - c'' * (n * (ε₁ / 2 ^ K) ^ q) ≤ p → ∀ c : Fin n → ℝ,
          ∑ i ∈ Finset.univ.filter (fun i => ε₁ / 2 ^ K ≤ |x i| ∧ |x i| < ε₁), c i ^ 2 ≤ B / n * qf chebOrth x p c + δ * ∑ i, c i ^ 2 := by
  obtain ⟨c', hc', hin⟩ := exists_inner_window hr hp hq hκ hk
  obtain ⟨C, hC, hupf⟩ := exists_upper_frame hr Γ
  refine ⟨c' / 2, by positivity, fun δ hδ => ?_⟩
  set c₂ : ℝ := ((4 / Real.pi ^ 2) ^ 2) ^ 2 with hc₂
  have hc₂0 : 0 < c₂ := by have := Real.pi_pos; positivity
  set β : ℝ := min (c' / 16) (1 / 16) with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : 16 * β ≤ c' := by have := min_le_left (c' / 16) (1 / 16 : ℝ); linarith
  have hβ2 : 16 * β ≤ 1 := by have := min_le_right (c' / 16) (1 / 16 : ℝ); linarith
  set D : ℝ := δ * c₂ / (64 * C + 1) with hD
  have hD0 : 0 < D := by positivity
  set R : ℝ := max 1 (6144 / D) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRD : 3 * (1024 / R) ≤ D / 2 := by
    have h1 : 6144 / D ≤ R := le_max_right _ _
    rw [div_le_iff₀ hD0] at h1
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨ε₁, hε₁, hε4, A, hA, hwin⟩ := hin β hβ0 R (by linarith)
  -- the constant
  set B : ℝ := 197248 / c₂ + A + 16 / c' + 8 + 4 / β + 4096 / β + 8192 / (β * D) with hB
  have hB0 : 0 < B := by positivity
  have b0 : 0 < 197248 / c₂ := by positivity
  have b1 : 0 < 16 / c' := by positivity
  have b2 : 0 < 4 / β := by positivity
  have b3 : 0 < 4096 / β := by positivity
  have b4 : 0 < 8192 / (β * D) := by positivity
  refine ⟨ε₁, hε₁, hε4, B, hB0, fun closed n hn x hx K hK p hnp hpΓ hps c => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnp' : (n : ℝ) ≤ p := by exact_mod_cast hnp
  set N : ℝ := n * (ε₁ / 2 ^ K) ^ (q + 1) with hN
  have hBN : B ≤ N := by
    refine le_trans ?_ hK
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    nlinarith
  have hBK : B * K ≤ N := by nlinarith
  have hu : ∀ k : ℕ, 0 < ε₁ / 2 ^ k ∧ ε₁ / 2 ^ k ≤ ε₁ := fun k => ⟨by positivity, div_le_self hε₁.le (one_le_pow₀ (by norm_num))⟩
  have huK : ∀ k < K, ε₁ / 2 ^ K ≤ ε₁ / 2 ^ k := fun k hk => by
    have : (2 : ℝ) ^ k ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hk.le
    gcongr
  have hNk : ∀ k < K, N ≤ n * (ε₁ / 2 ^ k) ^ (q + 1) := fun k hk => by
    have := Real.rpow_le_rpow (hu K).1.le (huK k hk) (by linarith : 0 ≤ q + 1)
    rw [hN]; gcongr
  have hNq : ∀ k < K, n * (ε₁ / 2 ^ K) ^ q ≤ n * (ε₁ / 2 ^ k) ^ q := fun k hk => by
    have := Real.rpow_le_rpow (hu K).1.le (huK k hk) hq.le
    gcongr
  set m : ℕ → ℕ := fun k => ⌈β * n * (ε₁ / 2 ^ k) ^ q⌉₊ with hm
  have hmk : ∀ k < K, 1 ≤ m k ∧ β * n * (ε₁ / 2 ^ k) ^ q ≤ m k ∧ (4 * m k : ℝ) ≤ c' / 2 * (n * (ε₁ / 2 ^ k) ^ q) ∧ (4 * m k : ℝ) ≤ n := fun k hk =>
    window_count hn0 (hu k).1 ((hu k).2.trans (by linarith)) hq hβ0 hβ1 hβ2 (by linarith [hNk k hk]) (by linarith [hNk k hk]) rfl
  have hmp : ∀ k < K, 4 * m k ≤ p := fun k hk => by
    have := (hmk k hk).2.2.2
    exact_mod_cast this.trans hnp'
  have hAm : ∀ k < K, β * N ≤ m k * (ε₁ / 2 ^ k) := fun k hk => by
    calc β * N ≤ β * (n * (ε₁ / 2 ^ k) ^ (q + 1)) := by have := hNk k hk; gcongr
      _ = β * n * (ε₁ / 2 ^ k) ^ q * (ε₁ / 2 ^ k) := by rw [Real.rpow_add_one (hu k).1.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hmk k hk).2.1 (hu k).1.le
  have hN0 : 0 < N := by linarith
  have hβN : 0 < β * N := by positivity
  have hA4 : 4 ≤ β * N := by
    have : 4 / β ≤ N := by linarith
    rwa [div_le_iff₀' hβ0] at this
  have hK1 : K * (4096 / (β * N)) ≤ 1 := by
    have h1 : 4096 / β * K ≤ N := le_trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg K)) hBK
    rw [← mul_div_assoc, div_le_one hβN]
    calc (K : ℝ) * 4096 = β * (4096 / β * K) := by field_simp
      _ ≤ _ := by gcongr
  have hK2 : K * (4096 / (β * N)) ≤ D / 2 := by
    have h1 : 8192 / (β * D) * K ≤ N := le_trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg K)) hBK
    rw [← mul_div_assoc, div_le_iff₀ hβN]
    calc (K : ℝ) * 4096 = D / 2 * β * (8192 / (β * D) * K) := by field_simp; ring
      _ ≤ D / 2 * β * N := by gcongr
      _ = _ := by ring
  have hx1 : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1 := fun i => (hx i).1
  have key := shell_mass_core hε₁ (by linarith) K m (fun k hk => (hmk k hk).1) hAm hA4 hK1 hR1 hC hx1 hmp (fun v =>
    (qf_cheb_le hx1 p v).trans (hupf closed n hn x hx p (by omega) hpΓ Finset.univ v)) (fun k hk j hj v hv => ?_) c
  · refine (mass_solve hn0 hc₂0 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hC (by linarith) key).trans ?_
    gcongr
    · exact qf_nonneg _ _ _ _
    · linarith
  · obtain ⟨h1, h2⟩ := qf_cheb_of_support hx1 (p - 4 * m k) hv
    rw [h1, h2]
    have hm0 : (0 : ℝ) < m k := by exact_mod_cast (hmk k hk).1
    have hjs := (mem_shellJ (hmk k hk).1 ((hu k).2.trans (by linarith))).1 hj
    refine hwin closed n hn x hx (ε₁ / 2 ^ k) (hu k).1 (hu k).2 (by linarith [hNk k hk]) _ hjs.1 hjs.2 (R / m k) (by positivity) ?_ _ ?_ v
    · rw [div_mul_eq_mul_div, div_le_iff₀ hm0]
      exact mul_le_mul_of_nonneg_left (hmk k hk).2.1 (by linarith)
    · rw [Nat.cast_sub (hmp k hk)]
      push_cast
      have h3 := (hmk k hk).2.2.1
      have h4 := mul_le_mul_of_nonneg_left (hNq k hk) (by positivity : 0 ≤ c' / 2)
      linarith

end

end ExponentialWindow
