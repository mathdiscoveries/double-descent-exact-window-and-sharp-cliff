/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.CentralZeros
public import ExponentialWindowDoubleDescentPolynomialRegression.VarianceSplit

/-!
# The norms of the interpolants of the central nodes

The written proof's Lemma 15 for one node at a time, in the setting of `sharp_cliff`: for `p_n/n → γ₊`, `0 < γ₊ n - p_n ≤ T₀ W_n`
and every fixed `ζ > 0` with `4ζ ≤ 1/(q+1)` and `1/(q+1) + ζ < 1` (`exists_central_norm` in `CentralFinal.lean`) the squared
norm of the fit to the unit vector of a node with `|x_i| < n^{-1/(q+1)+ζ}` is for large `n` at most a constant times
`n^{(16q+34)ζ} (1/n + n^{-2+1/(q+1)} e^{n Λ(p_n/n)})`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

theorem exp_mul_log {N : ℝ} (hN : 0 < N) (a c : ℝ) : Real.exp (a * Real.log N + c) = Real.exp c * N ^ a := by
  rw [Real.exp_add, Real.rpow_def_of_pos hN, mul_comm, mul_comm a]

/-- The powers of `n` in the bound for one node. -/
theorem norm_arith {q ζ N W v C₁ C₂ C₃ mT g G : ℝ} {K : ℕ} (hq : 0 < q) (hζ : 0 < ζ) (hN : 1 ≤ N) (hW : 0 ≤ W) (hv : 0 < v)
    (hK : 6 * C₃ + 2 ≤ 4 * K * ζ) (hmT : N ^ ζ ≤ mT) (hG : G ≤ g + 1) :
    W * ((v⁻¹ * Real.exp (2 * (ζ * Real.log N + C₁) + (4 * (2 * q + 3) * ζ * Real.log N + C₂) + 1) / N) ^ 2 * (2 * Real.pi / (1 / N)) +
        (v⁻¹ * Real.exp (2 * (ζ * Real.log N + C₁) + (4 * (2 * q + 3) * ζ * Real.log N + C₂)) / N) ^ 2 * Real.exp G * (2 * Real.pi / N ^ (-(1 / (q + 1)) - 6 * ζ))) +
      (v⁻¹ * (16 / mT ^ 2) ^ K * Real.exp ((ζ * Real.log N + C₁) + 3 * (C₃ * Real.log N))) ^ 2 * Real.exp G ≤
      (W * v⁻¹ ^ 2 * Real.exp (2 * C₁ + C₂ + 1) ^ 2 * (2 * Real.pi) * (1 + Real.exp 1) + v⁻¹ ^ 2 * (16 ^ K) ^ 2 * Real.exp C₁ ^ 2 * Real.exp 1) *
        N ^ ((16 * q + 34) * ζ) * (N ^ (-1 : ℝ) + N ^ (-2 + 1 / (q + 1)) * Real.exp g) := by
  have hN0 : 0 < N := by linarith
  have hpi := Real.pi_pos
  set e₁ := 1 / (q + 1) with he₁
  have he0 : 0 < e₁ := by positivity
  have hGg : Real.exp G ≤ Real.exp 1 * Real.exp g := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have e1 : Real.exp (2 * (ζ * Real.log N + C₁) + (4 * (2 * q + 3) * ζ * Real.log N + C₂) + 1) = Real.exp (2 * C₁ + C₂ + 1) * N ^ ((8 * q + 14) * ζ) := by
    rw [← exp_mul_log hN0]; congr 1; ring
  have e2 : Real.exp (2 * (ζ * Real.log N + C₁) + (4 * (2 * q + 3) * ζ * Real.log N + C₂)) ≤ Real.exp (2 * C₁ + C₂ + 1) * N ^ ((8 * q + 14) * ζ) := by
    rw [← exp_mul_log hN0]; exact Real.exp_le_exp.2 (by linarith)
  have e3 : Real.exp ((ζ * Real.log N + C₁) + 3 * (C₃ * Real.log N)) = Real.exp C₁ * N ^ (ζ + 3 * C₃) := by
    rw [← exp_mul_log hN0]; congr 1; ring
  have e4 : (16 / mT ^ 2) ^ K ≤ 16 ^ K * N ^ (-(2 * K * ζ)) := by
    have h1 : 0 < N ^ ζ := by positivity
    calc (16 / mT ^ 2) ^ K ≤ (16 / (N ^ ζ) ^ 2) ^ K := by gcongr
      _ = _ := by
        rw [div_pow, ← pow_mul, ← Real.rpow_natCast (N ^ ζ), ← Real.rpow_mul hN0.le, Real.rpow_neg hN0.le, div_eq_mul_inv]
        congr 3; push_cast; ring
  have sq1 : ∀ a : ℝ, (N ^ a) ^ 2 = N ^ (2 * a) := fun a => by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
  have mono : ∀ a b : ℝ, a ≤ b → N ^ a ≤ N ^ b := fun a b h => Real.rpow_le_rpow_of_exponent_le hN h
  set A := v⁻¹ ^ 2 * Real.exp (2 * C₁ + C₂ + 1) ^ 2 with hA
  -- the three terms
  have t1 : (v⁻¹ * Real.exp (2 * (ζ * Real.log N + C₁) + (4 * (2 * q + 3) * ζ * Real.log N + C₂) + 1) / N) ^ 2 * (2 * Real.pi / (1 / N)) ≤
      A * (2 * Real.pi) * (N ^ ((16 * q + 34) * ζ) * N ^ (-1 : ℝ)) := by
    have h1 : (v⁻¹ * Real.exp (2 * (ζ * Real.log N + C₁) + (4 * (2 * q + 3) * ζ * Real.log N + C₂) + 1) / N) ^ 2 * (2 * Real.pi / (1 / N)) =
        A * (2 * Real.pi) * (N ^ (2 * ((8 * q + 14) * ζ)) * N ^ (-1 : ℝ)) := by
      rw [e1, ← sq1, Real.rpow_neg_one, hA]; field_simp
    rw [h1]
    have := mono (2 * ((8 * q + 14) * ζ)) ((16 * q + 34) * ζ) (by nlinarith)
    gcongr
  have t2 : (v⁻¹ * Real.exp (2 * (ζ * Real.log N + C₁) + (4 * (2 * q + 3) * ζ * Real.log N + C₂)) / N) ^ 2 * Real.exp G * (2 * Real.pi / N ^ (-e₁ - 6 * ζ)) ≤
      A * (2 * Real.pi) * Real.exp 1 * (N ^ ((16 * q + 34) * ζ) * (N ^ (-2 + e₁) * Real.exp g)) := by
    have h1 : 2 * Real.pi / N ^ (-e₁ - 6 * ζ) = 2 * Real.pi * N ^ (e₁ + 6 * ζ) := by
      rw [show e₁ + 6 * ζ = -(-e₁ - 6 * ζ) by ring, Real.rpow_neg hN0.le (-e₁ - 6 * ζ), div_eq_mul_inv]
    rw [h1]
    calc _ ≤ (v⁻¹ * (Real.exp (2 * C₁ + C₂ + 1) * N ^ ((8 * q + 14) * ζ)) / N) ^ 2 * (Real.exp 1 * Real.exp g) * (2 * Real.pi * N ^ (e₁ + 6 * ζ)) := by gcongr
      _ = A * (2 * Real.pi) * Real.exp 1 * ((N ^ (2 * ((8 * q + 14) * ζ)) * N ^ (e₁ + 6 * ζ) * N ^ (-2 : ℝ)) * Real.exp g) := by
          rw [← sq1, hA, show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; field_simp
      _ = _ := by
          have h2 : N ^ (2 * ((8 * q + 14) * ζ)) * N ^ (e₁ + 6 * ζ) * N ^ (-2 : ℝ) = N ^ ((16 * q + 34) * ζ) * N ^ (-2 + e₁) := by
            rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring
          rw [h2]; ring
  have t3 : (v⁻¹ * (16 / mT ^ 2) ^ K * Real.exp ((ζ * Real.log N + C₁) + 3 * (C₃ * Real.log N))) ^ 2 * Real.exp G ≤
      v⁻¹ ^ 2 * (16 ^ K) ^ 2 * Real.exp C₁ ^ 2 * Real.exp 1 * (N ^ ((16 * q + 34) * ζ) * (N ^ (-2 + e₁) * Real.exp g)) := by
    rw [e3]
    calc _ ≤ (v⁻¹ * (16 ^ K * N ^ (-(2 * K * ζ))) * (Real.exp C₁ * N ^ (ζ + 3 * C₃))) ^ 2 * (Real.exp 1 * Real.exp g) := by
          have : 0 ≤ (16 / mT ^ 2) ^ K := by positivity
          gcongr
      _ = v⁻¹ ^ 2 * (16 ^ K) ^ 2 * Real.exp C₁ ^ 2 * Real.exp 1 * ((N ^ (2 * -(2 * K * ζ)) * N ^ (2 * (ζ + 3 * C₃))) * Real.exp g) := by
          rw [← sq1, ← sq1]; ring
      _ ≤ _ := by
          rw [← Real.rpow_add hN0, ← mul_assoc (N ^ ((16 * q + 34) * ζ)), ← Real.rpow_add hN0]
          have := mono (2 * -(2 * K * ζ) + 2 * (ζ + 3 * C₃)) ((16 * q + 34) * ζ + (-2 + e₁)) (by nlinarith [mul_pos hq hζ])
          gcongr
  calc _ ≤ W * (A * (2 * Real.pi) * (N ^ ((16 * q + 34) * ζ) * N ^ (-1 : ℝ)) + A * (2 * Real.pi) * Real.exp 1 * (N ^ ((16 * q + 34) * ζ) * (N ^ (-2 + e₁) * Real.exp g))) +
        v⁻¹ ^ 2 * (16 ^ K) ^ 2 * Real.exp C₁ ^ 2 * Real.exp 1 * (N ^ ((16 * q + 34) * ζ) * (N ^ (-2 + e₁) * Real.exp g)) := by gcongr
    _ ≤ _ := by
        set X := N ^ ((16 * q + 34) * ζ) with hX
        set Y := N ^ (-1 : ℝ) with hY
        set Z := N ^ (-2 + e₁) * Real.exp g with hZ
        have x0 : 0 ≤ X := by positivity
        have y0 : 0 ≤ Y := by positivity
        have z0 : 0 ≤ Z := by positivity
        have a0 : 0 ≤ A := by positivity
        have b0 : 0 ≤ v⁻¹ ^ 2 * (16 ^ K) ^ 2 * Real.exp C₁ ^ 2 * Real.exp 1 := by positivity
        have f1 : 0 ≤ W * A * (2 * Real.pi) * Real.exp 1 * (X * Y) := by positivity
        have f2 : 0 ≤ W * A * (2 * Real.pi) * (X * Z) := by positivity
        have f3 := mul_nonneg b0 (mul_nonneg x0 y0)
        have f4 : W * v⁻¹ ^ 2 * Real.exp (2 * C₁ + C₂ + 1) ^ 2 = W * A := by rw [hA]; ring
        rw [f4]
        nlinarith

/-- The identities between the scales. -/
theorem scale_facts {q ζ N : ℝ} (hq : 0 < q) (hN : 0 < N) :
    N * N ^ (-(1 / (q + 1)) - (2 * q + 1) * ζ) * (N ^ (-(1 / (q + 1)) + 2 * ζ)) ^ q = N ^ (-ζ) ∧
      N ^ (-(1 / (q + 1)) + 2 * ζ) * N ^ (-(1 / (q + 1)) - 6 * ζ) = (N ^ (-(1 / (q + 1)) - 2 * ζ)) ^ 2 ∧
      N ^ (1 / (q + 1) + ζ) * N ^ (-(1 / (q + 1)) - 2 * ζ) = N ^ (-ζ) ∧
      N ^ (1 / (q + 1) - ζ) * N ^ (-(1 / (q + 1)) + 2 * ζ) = N ^ ζ ∧
      N ^ (-(1 / (q + 1)) + 2 * ζ) / N ^ (-(1 / (q + 1)) - (2 * q + 1) * ζ) = N ^ ((2 * q + 3) * ζ) ∧
      N ^ (1 / (q + 1) - ζ) * (N ^ (1 / (q + 1) + q * ζ / 2) / N) ^ (1 / q) = N ^ (-(ζ / 2)) := by
  have hq1 : q + 1 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Real.rpow_mul hN.le]
    nth_rewrite 1 [← Real.rpow_one N]
    rw [← Real.rpow_add hN, ← Real.rpow_add hN]; congr 1; field_simp; ring
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, ← Real.rpow_add hN]; congr 1; push_cast; ring
  · rw [← Real.rpow_add hN]; congr 1; ring
  · rw [← Real.rpow_add hN]; congr 1; ring
  · rw [← Real.rpow_sub hN]; congr 1; ring
  · nth_rewrite 3 [← Real.rpow_one N]
    rw [← Real.rpow_sub hN, ← Real.rpow_mul hN.le, ← Real.rpow_add hN]; congr 1; field_simp; ring

/-- A negative power of `n` is eventually small. -/
theorem eventually_neg_pow_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-a) ≤ c :=
  ((tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_le_const hc

theorem exists_weight_bound {α β : ℝ} : ∃ W : ℝ, 0 ≤ W ∧ ∀ z : ℝ, |z| ≤ 1 / 4 → jacobi α β z ≤ W := by
  have h1 : ContinuousOn (jacobi α β) (Set.Icc (-1 / 4 : ℝ) (1 / 4)) := (continuousOn_jacobi α β).mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨W, hW⟩ := isCompact_Icc.exists_bound_of_continuousOn h1
  refine ⟨W, (norm_nonneg _).trans (hW 0 (by norm_num)), fun z hz => ?_⟩
  obtain ⟨a, b⟩ := abs_le.1 hz
  exact (le_abs_self _).trans (hW z ⟨by linarith, by linarith⟩)

section

variable {r : ℝ → ℝ} {q κ : ℝ} (hr : IsDesign r) (hp : IsPeaked r) (hq : 0 < q) (hκ : 0 < κ) (hk : HasPowerPeak r q κ)
  {closed : Bool} {x : ∀ n : ℕ, Fin n → ℝ} (hx : ∀ n, 2 ≤ n → IsNodes r closed n (x n))
  {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) {φ : ℕ → ℝ[X]} (hφ : IsOrthonormal (jacobi α β) φ)
  {p : ℕ → ℕ} (hpl : Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 (r 0))) (hlt : ∀ᶠ n : ℕ in atTop, (p n : ℝ) < r 0 * n)
  {T₀ : ℝ} (hT : ∀ᶠ n : ℕ in atTop, r 0 * n - p n ≤ T₀ * cliffScale q n)

/-- The number `m` of the cut-off and the smaller number of coefficients `P`. -/
def cutM (q ζ : ℝ) (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (1 / (q + 1) - ζ)⌉₊

def cutQ (q ζ : ℝ) (K : ℕ) (p : ℕ → ℕ) (n : ℕ) : ℕ := p n - 2 * (cutM q ζ n - 1) * K

theorem cutM_facts {ζ : ℝ} {n : ℕ} (hn : 1 ≤ n) : 1 ≤ cutM q ζ n ∧ (n : ℝ) ^ (1 / (q + 1) - ζ) ≤ cutM q ζ n ∧
    (((cutM q ζ n - 1 : ℕ)) : ℝ) ≤ (n : ℝ) ^ (1 / (q + 1) - ζ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 < (n : ℝ) ^ (1 / (q + 1) - ζ) := by positivity
  have h1 : 1 ≤ cutM q ζ n := Nat.ceil_pos.2 h0
  refine ⟨h1, Nat.le_ceil _, ?_⟩
  rw [Nat.cast_sub h1]
  have : (cutM q ζ n : ℝ) < (n : ℝ) ^ (1 / (q + 1) - ζ) + 1 := Nat.ceil_lt_add_one h0.le
  push_cast; linarith

include hr hp hq hpl hlt hT

/-- The smaller number of coefficients is as close to `γ₊ n` as `p_n`, up to a small power. -/
theorem cutQ_facts {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1 / (q + 1)) (K : ℕ) : ∀ᶠ n : ℕ in atTop, n ≤ cutQ q ζ K p n ∧ (cutQ q ζ K p n : ℝ) < r 0 * n ∧
    cutQ q ζ K p n + 2 * (cutM q ζ n - 1) * K ≤ p n ∧ (p n : ℝ) - cutQ q ζ K p n ≤ 2 * K * (n : ℝ) ^ (1 / (q + 1) - ζ) ∧
    r 0 * n - cutQ q ζ K p n ≤ (n : ℝ) ^ (1 / (q + 1) + ζ) ∧ r 0 * n - cutQ q ζ K p n ≤ (n : ℝ) ^ (1 / (q + 1) + q * ζ / 2) := by
  have hr1 : 1 < r 0 := (hp.lt_one_lt hr).2
  have hq1 : 0 < q + 1 := by linarith
  have he0 : 0 < 1 / (q + 1) := by positivity
  have he1 : 1 / (q + 1) < 1 := by rw [div_lt_one hq1]; linarith
  have c1 := log_pow_le T₀ (q / (q + 1)) hζ (show (0 : ℝ) < 1 / 2 by norm_num)
  have c2 := log_pow_le T₀ (q / (q + 1)) (show 0 < q * ζ / 2 by positivity) (show (0 : ℝ) < 1 / 2 by norm_num)
  have c3 := eventually_neg_pow_le (show 0 < 2 * ζ by linarith) (show 0 < 1 / (4 * K + 1 : ℝ) by positivity)
  have c4 := eventually_neg_pow_le (show 0 < ζ + q * ζ / 2 by positivity) (show 0 < 1 / (4 * K + 1 : ℝ) by positivity)
  have c5 := eventually_neg_pow_le (show 0 < 1 - (1 / (q + 1) - ζ) by linarith) (show 0 < (r 0 - 1) / 2 / (2 * K + 1 : ℝ) by
    have : 0 < r 0 - 1 := by linarith
    positivity)
  filter_upwards [c1, c2, c3, c4, c5, hlt, hT, hpl.eventually_const_le (show (1 + r 0) / 2 < r 0 by linarith), eventually_ge_atTop 1] with n b1 b2 b3 b4 b5 b6 b7 b8 b9
  have hn0 : (0 : ℝ) < n := by exact_mod_cast b9
  obtain ⟨m1, m2, m3⟩ := cutM_facts (q := q) (ζ := ζ) b9
  rw [le_div_iff₀ hn0] at b8
  set D := 2 * (cutM q ζ n - 1) * K with hD
  have hDr : (D : ℝ) ≤ 2 * K * (n : ℝ) ^ (1 / (q + 1) - ζ) := by
    rw [hD]; push_cast [Nat.cast_sub m1] at m3 ⊢
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    nlinarith
  have hpow : ∀ a b : ℝ, (n : ℝ) ^ a * (n : ℝ) ^ b = (n : ℝ) ^ (a + b) := fun a b => (Real.rpow_add hn0 a b).symm
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have d1 : (D : ℝ) ≤ (r 0 - 1) / 2 * n := by
    refine hDr.trans ?_
    have h1 : (n : ℝ) ^ (1 / (q + 1) - ζ) = n * (n : ℝ) ^ (-(1 - (1 / (q + 1) - ζ))) := by
      nth_rewrite 2 [← Real.rpow_one (n : ℝ)]; rw [hpow]; congr 1; ring
    rw [h1]
    rw [le_div_iff₀ (by positivity)] at b5
    have h2 : 0 ≤ (n : ℝ) ^ (-(1 - (1 / (q + 1) - ζ))) := by positivity
    nlinarith
  have hDp : D ≤ p n := by
    have h1 : (D : ℝ) ≤ p n := by nlinarith
    exact_mod_cast h1
  have hPc : ((cutQ q ζ K p n : ℕ) : ℝ) = p n - D := by rw [cutQ, ← hD, Nat.cast_sub hDp]
  have half : ∀ a c : ℝ, a = 1 / (q + 1) + c → T₀ * Real.log n ^ (q / (q + 1)) ≤ 1 / 2 * (n : ℝ) ^ c → (n : ℝ) ^ (-(ζ + c)) ≤ 1 / (4 * K + 1) →
      r 0 * n - (p n - D) ≤ (n : ℝ) ^ a := by
    intro a c ha h1 h2
    have h3 : T₀ * cliffScale q n ≤ 1 / 2 * (n : ℝ) ^ a := by
      rw [cliffScale, ha, ← hpow]
      have : 0 ≤ (n : ℝ) ^ (1 / (q + 1)) := by positivity
      nlinarith
    have h4 : 2 * K * (n : ℝ) ^ (1 / (q + 1) - ζ) ≤ 1 / 2 * (n : ℝ) ^ a := by
      have h5 : (n : ℝ) ^ (1 / (q + 1) - ζ) = (n : ℝ) ^ a * (n : ℝ) ^ (-(ζ + c)) := by rw [hpow, ha]; congr 1; ring
      rw [h5]
      rw [le_div_iff₀ (by positivity)] at h2
      have h6 : 0 ≤ (n : ℝ) ^ a := by positivity
      have h7 : 0 ≤ (n : ℝ) ^ (-(ζ + c)) := by positivity
      nlinarith
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ((n : ℕ) : ℝ) ≤ (cutQ q ζ K p n : ℕ) := by rw [hPc]; linarith
    exact_mod_cast h1
  · rw [hPc]; have : (0 : ℝ) ≤ D := Nat.cast_nonneg D; linarith
  · rw [cutQ, ← hD]; omega
  · rw [hPc]; linarith
  · rw [hPc]; exact half _ ζ rfl b1 (by rw [← two_mul]; exact b3)
  · rw [hPc]; exact half _ (q * ζ / 2) rfl b2 b4

end

end

end ExponentialWindow
