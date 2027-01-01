/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.LowerFinal
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The lower bound for sequences on the scale of the cliff

In the setting of `sharp_cliff`, the scales are put into the bound for one node, and the nodes with `|x_i| < n^{-1/(q+1)-6ζ}` are summed, for
small `ζ > 0`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

variable {r : ℝ → ℝ} {q κ : ℝ} (hr : IsDesign r) (hp : IsPeaked r) (hq : 0 < q) (hκ : 0 < κ) (hk : HasPowerPeak r q κ)
  {closed : Bool} {x : ∀ n : ℕ, Fin n → ℝ} (hx : ∀ n, 2 ≤ n → IsNodes r closed n (x n))
  {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) {φ : ℕ → ℝ[X]} (hφ : IsOrthonormal (jacobi α β) φ)
  {p : ℕ → ℕ} (hpl : Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 (r 0)))
  {T₀ : ℝ} (hT : ∀ᶠ n : ℕ in atTop, r 0 * n - p n ≤ T₀ * cliffScale q n) {c₀ : ℝ} (hc₀ : 0 < c₀) (hs : ∀ᶠ n : ℕ in atTop, c₀ * cliffScale q n ≤ r 0 * n - p n)
  (hnp : ∀ᶠ n : ℕ in atTop, n ≤ p n)

theorem rpow_le_cliffScale {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 3 ≤ n) : (n : ℝ) ^ (1 / (q + 1)) ≤ cliffScale q n := by
  have h1 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  unfold cliffScale
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h2 (by positivity))

/-- The number of coefficients enlarged by the degree of the cut-off. -/
def raise (q ζ : ℝ) (K : ℕ) (p : ℕ → ℕ) (n : ℕ) : ℕ := p n + 2 * (cutM q ζ n - 1) * (K + 1)

theorem cutQ_raise (q ζ : ℝ) (K : ℕ) (p : ℕ → ℕ) (n : ℕ) : cutQ q ζ (K + 1) (raise q ζ K p) n = p n := by
  unfold cutQ raise; exact Nat.add_sub_cancel _ _

theorem cutQ_zero (q ζ : ℝ) (P : ℕ → ℕ) (n : ℕ) : cutQ q ζ 0 P n = P n := by unfold cutQ; simp

include hq hpl hT hc₀ hs in
/-- The enlarged sequence stays below the upper end. -/
theorem raise_facts {ζ : ℝ} (hζ : 0 < ζ) (K : ℕ) : (∀ᶠ n : ℕ in atTop, (raise q ζ K p n : ℝ) < r 0 * n) ∧
    Tendsto (fun n : ℕ => (raise q ζ K p n : ℝ) / n) atTop (𝓝 (r 0)) ∧ ∀ᶠ n : ℕ in atTop, r 0 * n - raise q ζ K p n ≤ T₀ * cliffScale q n := by
  have hle : ∀ n, (p n : ℝ) ≤ raise q ζ K p n := fun n => by unfold raise; exact_mod_cast Nat.le_add_right _ _
  have h1 : ∀ᶠ n : ℕ in atTop, (raise q ζ K p n : ℝ) < r 0 * n := by
    filter_upwards [hs, eventually_neg_pow_le hζ (show 0 < c₀ / (4 * (K + 1)) by positivity), eventually_ge_atTop 3] with n h1 h2 h3
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h4 := mul_le_mul_of_nonneg_left (rpow_le_cliffScale hq h3) hc₀.le
    have h5 := (cutM_facts (q := q) (ζ := ζ) (by omega : 1 ≤ n)).2.2
    have h6 : (n : ℝ) ^ (1 / (q + 1) - ζ) = (n : ℝ) ^ (1 / (q + 1)) * (n : ℝ) ^ (-ζ) := by rw [← Real.rpow_add hn0]; congr 1
    have h7 : (raise q ζ K p n : ℝ) = p n + 2 * ((cutM q ζ n - 1 : ℕ) : ℝ) * (K + 1) := by unfold raise; push_cast; ring
    have h8 : 0 < (n : ℝ) ^ (1 / (q + 1)) := by positivity
    have h9 : 2 * ((cutM q ζ n - 1 : ℕ) : ℝ) * (K + 1) ≤ c₀ / 2 * (n : ℝ) ^ (1 / (q + 1)) := by
      calc _ ≤ 2 * ((n : ℝ) ^ (1 / (q + 1)) * (c₀ / (4 * (K + 1)))) * (K + 1) := by
            gcongr
            exact h5.trans (by rw [h6]; gcongr)
        _ = _ := by field_simp; ring
    rw [h7]
    nlinarith
  refine ⟨h1, tendsto_of_tendsto_of_tendsto_of_le_of_le' hpl tendsto_const_nhds (Eventually.of_forall fun n => ?_) ?_, ?_⟩
  · have := hle n; gcongr
  · filter_upwards [h1, eventually_ge_atTop 1] with n h h2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact ((div_lt_iff₀ hn0).2 h).le
  · filter_upwards [hT] with n h
    linarith [hle n]

/-- The conditions on the scales `T = n^{-e+2ζ}` and `δ = n^{-e-(2q+1)ζ}` with `e = 1/(q+1)`. -/
theorem scale_conditions {q ζ S₀ N : ℝ} (hq : 0 < q) (hζ : 0 < ζ) (hζ3 : (2 * q + 7) * ζ < 1 - 1 / (q + 1)) (hS₀ : 0 < S₀) (hn1 : 1 < N)
    (b5 : N ^ (-ζ) ≤ min (1 / 2) (1 / (4 * S₀ * 2 ^ q))) (b6 : N ^ (-(1 / (q + 1) - 2 * ζ)) ≤ 1 / 8) :
    N ^ (-(1 / (q + 1)) - (2 * q + 1) * ζ) < N ^ (-(1 / (q + 1)) + 2 * ζ) ∧ N ^ (-(1 / (q + 1)) + 2 * ζ) ≤ 1 / 8 ∧
      4 * N * N ^ (-(1 / (q + 1)) - (2 * q + 1) * ζ) * (S₀ * (2 * N ^ (-(1 / (q + 1)) + 2 * ζ)) ^ q) ≤ 1 ∧
      1 ≤ N * N ^ (-(1 / (q + 1)) - (2 * q + 1) * ζ) ∧ N ^ (-(1 / (q + 1)) - 6 * ζ) ≤ N ^ (-(1 / (q + 1)) + 2 * ζ) / 2 := by
  have hn0 : 0 < N := by linarith
  obtain ⟨f1, -, -, -, -, -⟩ := scale_facts (ζ := ζ) hq hn0
  have hqζ := mul_pos hq hζ
  refine ⟨Real.rpow_lt_rpow_of_exponent_lt hn1 (by nlinarith), ?_, ?_, ?_, ?_⟩
  · rw [show -(1 / (q + 1)) + 2 * ζ = -(1 / (q + 1) - 2 * ζ) by ring]; exact b6
  · rw [Real.mul_rpow (by norm_num) (by positivity)]
    calc _ = 4 * S₀ * 2 ^ q * (N * N ^ (-(1 / (q + 1)) - (2 * q + 1) * ζ) * (N ^ (-(1 / (q + 1)) + 2 * ζ)) ^ q) := by ring
      _ ≤ 4 * S₀ * 2 ^ q * (1 / (4 * S₀ * 2 ^ q)) := by rw [f1]; have := b5.trans (min_le_right _ _); gcongr
      _ = 1 := by field_simp
  · have e : N * N ^ (-(1 / (q + 1)) - (2 * q + 1) * ζ) = N ^ (1 - 1 / (q + 1) - (2 * q + 1) * ζ) := by
      nth_rewrite 1 [← Real.rpow_one N]; rw [← Real.rpow_add hn0]; congr 1; ring
    rw [e]; exact Real.one_le_rpow hn1.le (by nlinarith)
  · have e : N ^ (-(1 / (q + 1)) - 6 * ζ) ≤ N ^ (-(1 / (q + 1)) + 2 * ζ) * N ^ (-ζ) := by
      rw [← Real.rpow_add hn0]; exact Real.rpow_le_rpow_of_exponent_le hn1.le (by linarith)
    have h1 := b5.trans (min_le_left _ _)
    have h2 : N ^ (-(1 / (q + 1)) + 2 * ζ) * N ^ (-ζ) ≤ N ^ (-(1 / (q + 1)) + 2 * ζ) * (1 / 2) := by gcongr
    linarith

theorem two_le_cutM {q ζ : ℝ} {n : ℕ} (hn : 1 ≤ n) (b7 : (n : ℝ) ^ (-(1 / (q + 1) - ζ)) ≤ 1 / 2) : 2 ≤ cutM q ζ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : (2 : ℝ) ≤ (n : ℝ) ^ (1 / (q + 1) - ζ) := by
    rw [Real.rpow_neg hn0.le, inv_le_comm₀ (by positivity) (by norm_num)] at b7
    linarith
  exact_mod_cast this.trans (cutM_facts hn).2.1

theorem raise_deg {q ζ : ℝ} {K : ℕ} {p : ℕ → ℕ} {n : ℕ} (h : 2 ≤ cutM q ζ n) : p n + 2 * (cutM q ζ n - 1) * K < raise q ζ K p n := by
  unfold raise
  have : 1 ≤ cutM q ζ n - 1 := by omega
  rw [Nat.mul_succ]; omega

include hr hq hx hα hβ hφ in
/-- The bound for one node and one `n`, with the scales put in. -/
theorem lower_at {ζ S₀ W C₂ C₅ : ℝ} {n P : ℕ} (hζ : 0 < ζ) (hζ3 : (2 * q + 7) * ζ < 1 - 1 / (q + 1)) (hS₀ : 0 < S₀) (hW : 0 < W) (hr0 : 0 < r 0) {K : ℕ} (hK' : C₅ + 1 ≤ 2 * K * ζ)
    (hn : 2 ≤ n) (b4 : n ≤ p n)
    (b5 : (n : ℝ) ^ (-ζ) ≤ min (1 / 2) (1 / (4 * S₀ * 2 ^ q))) (b6 : (n : ℝ) ^ (-(1 / (q + 1) - 2 * ζ)) ≤ 1 / 8) {i : Fin n} (hi : |x n i| < (n : ℝ) ^ (-(1 / (q + 1)) - 6 * ζ))
    (b2 : ∀ z y : ℝ, |z| ≤ (n : ℝ) ^ (-(1 / (q + 1)) + 2 * ζ) → |y| ≤ (n : ℝ) ^ (-(1 / (q + 1)) + 2 * ζ) → |z - y| ≤ (n : ℝ) ^ (-(1 / (q + 1)) - 6 * ζ) →
      n * (potential (density r ((P : ℝ) / n)) z - potential (density r ((P : ℝ) / n)) y) ≤ 1)
    (H : ∀ T δ : ℝ, 0 < δ → δ < T → T ≤ 1 / 8 → 4 * n * δ * (S₀ * (2 * T) ^ q) ≤ 1 → 1 ≤ n * δ →
      ∀ i, |x n i| ≤ T / 2 → n * (potential (density r ((P : ℝ) / n)) (x n i) - potential (density r ((P : ℝ) / n)) 0) ≤ 1 →
      ∀ Q : ℝ[X], Q.degree < p n → (∀ j, Q.eval (x n j) = if j = i then 1 else 0) →
        (4 / Real.pi ^ 2) ^ K ≤ Real.exp (-(n * rate r ((P : ℝ) / n) / 2)) * √(normSq (jacobi α β) Q) *
          (3 * T / δ * (√(2 / (δ * W)) * (2 * T * n) * Real.exp (2 * ζ * Real.log n + C₂ + 8 * Real.log (3 * T / δ))) +
            r 0 * n * (Real.exp (C₅ * Real.log n + 2) * (16 / (cutM q ζ n * T) ^ 2) ^ K))) :
    ((4 / Real.pi ^ 2) ^ K / (6 * √(2 / W) * Real.exp (C₂ + 8 * Real.log 3) + r 0 * (Real.exp 2 * 16 ^ K))) ^ 2 *
      ((n : ℝ) ^ (-2 + 1 / (q + 1) - (38 * q + 63) * ζ) * Real.exp (n * rate r ((P : ℝ) / n))) ≤ normSq (jacobi α β) (fit φ (x n) (p n) (Pi.single i 1)) := by
  have hw := isWeight_jacobi hα hβ
  have hpi := Real.pi_pos
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨hδT, hT8, hsmall, hnδ, hxi2⟩ := scale_conditions hq hζ hζ3 hS₀ hn1 b5 b6
  obtain ⟨-, -, -, f4, -, -⟩ := scale_facts (ζ := ζ) hq hn0
  have m2 := (cutM_facts (q := q) (ζ := ζ) (by omega : 1 ≤ n)).2.1
  have hT0 : 0 < (n : ℝ) ^ (-(1 / (q + 1)) + 2 * ζ) := by positivity
  have hxiT := hi.le.trans hxi2
  have hmod := b2 (x n i) 0 (by linarith) (by rw [abs_zero]; exact hT0.le) (by rw [sub_zero]; exact hi.le)
  have hinj := ((hx n hn).strictMono hr hn).injective
  have key := H _ _ (by positivity) hδT hT8 hsmall hnδ i hxiT hmod
    (fit φ (x n) (p n) (Pi.single i 1)) (degree_fit_lt hφ (x n) (p n) _) fun j => by rw [eval_fit hw hφ hinj b4, Pi.single_apply]
  have hmT : (n : ℝ) ^ ζ ≤ cutM q ζ n * (n : ℝ) ^ (-(1 / (q + 1)) + 2 * ζ) := by rw [← f4]; gcongr
  exact lower_arith hq hζ hn1.le hW hr0 (by positivity) (normSq_nonneg_of_weight hα hβ _) hK' hmT key

include hr hp hq hκ hk hx hα hβ hφ hpl hT hc₀ hs hnp

/-- Section 6.5 of the written proof: the squared norm for a node near `0` is at least `exp(n
Λ(p/n))` times a power of `n` whose exponent is close to `-2 + 1/(q+1)`. -/
theorem exists_central_norm_lower {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : 4 * ζ ≤ 1 / (q + 1)) (hζ2 : 1 / (q + 1) + ζ < 1) (hζ3 : (2 * q + 7) * ζ < 1 - 1 / (q + 1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ i : Fin n, |x n i| < (n : ℝ) ^ (-(1 / (q + 1)) - 6 * ζ) →
      c * ((n : ℝ) ^ (-2 + 1 / (q + 1) - (38 * q + 63) * ζ) * Real.exp (n * rate r ((p n : ℝ) / n))) ≤ normSq (jacobi α β) (fit φ (x n) (p n) (Pi.single i 1)) := by
  obtain ⟨S₀, W, C₂, C₅, hS₀, hW, hC₅, n₀, H⟩ := exists_lower_node hr hp hq hk hα hβ hζ
  obtain ⟨K, hK⟩ := exists_nat_ge ((C₅ + 1) / (2 * ζ))
  have hK' : C₅ + 1 ≤ 2 * K * ζ := by rw [div_le_iff₀ (by linarith)] at hK; linarith
  obtain ⟨hPlt, hPl, hPT⟩ := raise_facts hq hpl hT hc₀ hs hζ K
  have he0 : 0 < 1 / (q + 1) := by positivity
  have hr0 : 0 < r 0 := by linarith [(hp.lt_one_lt hr).2]
  have hpi := Real.pi_pos
  refine ⟨((4 / Real.pi ^ 2) ^ K / (6 * √(2 / W) * Real.exp (C₂ + 8 * Real.log 3) + r 0 * (Real.exp 2 * 16 ^ K))) ^ 2 * Real.exp (-1), by positivity, ?_⟩
  filter_upwards [hPlt, modulus_facts hr hp hq hκ hk hPl hPlt hPT hζ hζ1 hζ2 0, modulus_facts hr hp hq hκ hk hPl hPlt hPT hζ hζ1 hζ2 (K + 1), hnp,
    eventually_neg_pow_le hζ (show 0 < min (1 / 2) (1 / (4 * S₀ * 2 ^ q)) by positivity), eventually_neg_pow_le (show 0 < 1 / (q + 1) - 2 * ζ by linarith) (show (0 : ℝ) < 1 / 8 by norm_num),
    eventually_neg_pow_le (show 0 < 1 / (q + 1) - ζ by linarith) (show (0 : ℝ) < 1 / 2 by norm_num), eventually_ge_atTop n₀, eventually_ge_atTop 2]
    with n b1 ⟨b2, _⟩ ⟨_, b3⟩ b4 b5 b6 b7 b8 hn i hi
  rw [cutQ_zero] at b2
  rw [cutQ_raise] at b3
  have m3 := two_le_cutM (by omega : 1 ≤ n) b7
  have h1 := lower_at (p := p) hr hq hx hα hβ hφ hζ hζ3 hS₀ hW hr0 hK' hn b4 b5 b6 hi b2
    (H closed n b8 hn (x n) (hx n hn) (p n) (raise q ζ K p n) (cutM q ζ n) K (by omega) b4 (raise_deg m3) b1)
  refine le_trans ?_ h1
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ = (n : ℝ) ^ (-2 + 1 / (q + 1) - (38 * q + 63) * ζ) * Real.exp (-1 + n * rate r ((p n : ℝ) / n)) := by rw [Real.exp_add]; ring
    _ ≤ _ := by gcongr; linarith

/-- Proposition 9 (iii) of the written proof, with small powers of `n`: the variance is at least
`exp(n Λ(p/n))/n`, up to the factor `n^{-(38 q + 69) ζ}` and a constant. -/
theorem exists_variance_lower {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : 4 * ζ ≤ 1 / (q + 1)) (hζ2 : 1 / (q + 1) + ζ < 1) (hζ3 : (2 * q + 7) * ζ < 1 - 1 / (q + 1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * ((n : ℝ) ^ (-1 - (38 * q + 69) * ζ) * Real.exp (n * rate r ((p n : ℝ) / n))) ≤ variance φ (x n) (p n) := by
  obtain ⟨c, hc, H⟩ := exists_central_norm_lower hr hp hq hκ hk hx hα hβ hφ hpl hT hc₀ hs hnp hζ hζ1 hζ2 hζ3
  obtain ⟨M, hM, hcount⟩ := exists_node_count_lower hr
  have he0 : 0 < 1 / (q + 1) := by positivity
  have hw := isWeight_jacobi hα hβ
  refine ⟨M / 2 * c, by positivity, ?_⟩
  filter_upwards [H, eventually_neg_pow_le (show 0 < 1 - 1 / (q + 1) - 6 * ζ by nlinarith [mul_pos hq hζ]) (show 0 < M / 8 by positivity),
    eventually_neg_pow_le (show 0 < 1 / (q + 1) + 6 * ζ by positivity) (show (0 : ℝ) < 1 / 2 by norm_num), eventually_ge_atTop 2] with n h1 h2 h3 hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [show -(1 / (q + 1) + 6 * ζ) = -(1 / (q + 1)) - 6 * ζ by ring] at h3
  have h4 := hcount closed n hn (x n) (hx n hn) _ (Real.rpow_pos_of_pos hn0 _) h3
  set a := (n : ℝ) ^ (-(1 / (q + 1)) - 6 * ζ) with ha
  have e1 : (n : ℝ) * a = (n : ℝ) ^ (1 - 1 / (q + 1) - 6 * ζ) := by
    nth_rewrite 1 [← Real.rpow_one (n : ℝ)]; rw [ha, ← Real.rpow_add hn0]; congr 1; ring
  have h5 : 8 / M ≤ (n : ℝ) ^ (1 - 1 / (q + 1) - 6 * ζ) := by
    rw [Real.rpow_neg hn0.le, inv_le_comm₀ (by positivity) (by positivity), inv_div] at h2; exact h2
  rw [div_le_iff₀ hM] at h5
  rw [e1] at h4
  set B := c * ((n : ℝ) ^ (-2 + 1 / (q + 1) - (38 * q + 63) * ζ) * Real.exp (n * rate r ((p n : ℝ) / n))) with hB
  have hB0 : 0 ≤ B := by positivity
  have h6 := Finset.card_nsmul_le_sum (Finset.univ.filter fun i => |x n i| < a) (fun i => normSq (jacobi α β) (fit φ (x n) (p n) (Pi.single i 1))) B
    fun i hi => h1 i (Finset.mem_filter.1 hi).2
  rw [nsmul_eq_mul] at h6
  rw [variance_eq_sum hw hφ]
  refine le_trans ?_ (h6.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => normSq_nonneg_of_weight hα hβ _))
  have h7 : M / 2 * (n : ℝ) ^ (1 - 1 / (q + 1) - 6 * ζ) ≤ ((Finset.univ.filter fun i => |x n i| < a).card : ℝ) := by linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h7 hB0)
  have e2 : (n : ℝ) ^ (-1 - (38 * q + 69) * ζ) = (n : ℝ) ^ (1 - 1 / (q + 1) - 6 * ζ) * (n : ℝ) ^ (-2 + 1 / (q + 1) - (38 * q + 63) * ζ) := by
    rw [← Real.rpow_add hn0]; congr 1; ring
  rw [e2, hB]; ring

end

end ExponentialWindow
