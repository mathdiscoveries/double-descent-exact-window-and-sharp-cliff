/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.CentralBound
public import ExponentialWindowDoubleDescentPolynomialRegression.VarianceBelow

/-!
# The norms of the central interpolants, for all large `n`

In the setting of `sharp_cliff`, the choice of the scales in the bound for one node, for `ζ > 0` with `4ζ ≤ 1/(q+1)` and
`1/(q+1) + ζ < 1`: with `e = 1/(q+1)` the cut-off lives on `|z| ≤ n^{-e+2ζ}`, the zeros of the excess density keep the
distance `n^{-e-(2q+1)ζ}` from the node, and the extremal potential is nearly constant on the distance `n^{-e-6ζ}`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

variable {r : ℝ → ℝ} {q κ : ℝ} (hr : IsDesign r) (hp : IsPeaked r) (hq : 0 < q) (hκ : 0 < κ) (hk : HasPowerPeak r q κ)
  {closed : Bool} {x : ∀ n : ℕ, Fin n → ℝ} (hx : ∀ n, 2 ≤ n → IsNodes r closed n (x n))
  {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) {φ : ℕ → ℝ[X]} (hφ : IsOrthonormal (jacobi α β) φ)
  {p : ℕ → ℕ} (hpl : Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 (r 0))) (hlt : ∀ᶠ n : ℕ in atTop, (p n : ℝ) < r 0 * n)
  {T₀ : ℝ} (hT : ∀ᶠ n : ℕ in atTop, r 0 * n - p n ≤ T₀ * cliffScale q n)

include hr hp hq hκ hk hpl hlt hT

/-- The potential on the distance `n^{-e-6ζ}` and the rate after the loss of the degrees of the cut-off. -/
theorem modulus_facts {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : 4 * ζ ≤ 1 / (q + 1)) (hζ2 : 1 / (q + 1) + ζ < 1) (K : ℕ) : ∀ᶠ n : ℕ in atTop,
    (∀ z y : ℝ, |z| ≤ (n : ℝ) ^ (-(1 / (q + 1)) + 2 * ζ) → |y| ≤ (n : ℝ) ^ (-(1 / (q + 1)) + 2 * ζ) → |z - y| ≤ (n : ℝ) ^ (-(1 / (q + 1)) - 6 * ζ) →
      n * (potential (density r ((cutQ q ζ K p n : ℝ) / n)) z - potential (density r ((cutQ q ζ K p n : ℝ) / n)) y) ≤ 1) ∧
      n * rate r ((cutQ q ζ K p n : ℝ) / n) ≤ n * rate r ((p n : ℝ) / n) + 1 := by
  obtain ⟨s₁, hs₁, h1⟩ := exists_potential_modulus hr hp hq hκ hk
  obtain ⟨s₂, hs₂, C, hC, h2⟩ := exists_rate_sub_le hr hp hq hκ hk
  have he0 : 0 < 1 / (q + 1) := by positivity
  have hs : max s₁ s₂ < r 0 := max_lt hs₁.2 hs₂.2
  have c1 := cutQ_facts hr hp hq hpl hlt hT hζ (by linarith) K
  have c2 := eventually_neg_pow_le hζ (show (0 : ℝ) < 1 / 4 by norm_num)
  have c3 := eventually_neg_pow_le (show 0 < ζ / 2 by linarith) (show 0 < 1 / (C * (2 * K) + 1) by positivity)
  have c4 := eventually_neg_pow_le (show 0 < 1 - (1 / (q + 1) + ζ) by
    linarith) (show 0 < (r 0 - max s₁ s₂) / 2 by linarith)
  have c5 := eventually_neg_pow_le (show 0 < 1 / (q + 1) - 2 * ζ by linarith) one_pos
  filter_upwards [c1, c2, c3, c4, c5, hlt, eventually_ge_atTop 1] with n ⟨a1, a2, a3, a4, a5, a6⟩ b2 b3 b4 b5 b6 b7
  have hn0 : (0 : ℝ) < n := by exact_mod_cast b7
  obtain ⟨-, f2, f3, -, -, f6⟩ := scale_facts (ζ := ζ) hq hn0
  set P := cutQ q ζ K p n with hP
  have hr0 : 0 < r 0 := by linarith [(hp.lt_one_lt hr).2]
  have hγ2 : (P : ℝ) / n < r 0 := (div_lt_iff₀ hn0).2 a2
  have hγ1 : max s₁ s₂ < (P : ℝ) / n := by
    rw [lt_div_iff₀ hn0]
    have e : (n : ℝ) ^ (1 / (q + 1) + ζ) = n * (n : ℝ) ^ (-(1 - (1 / (q + 1) + ζ))) := by
      nth_rewrite 2 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn0]; congr 1; ring
    rw [e] at a5
    have : n * (n : ℝ) ^ (-(1 - (1 / (q + 1) + ζ))) ≤ n * ((r 0 - max s₁ s₂) / 2) := by gcongr
    nlinarith
  have hPp : (P : ℝ) ≤ p n := by exact_mod_cast (by omega : P ≤ p n)
  constructor
  · intro z y hz hy hzy
    have hT1 : (n : ℝ) ^ (-(1 / (q + 1)) + 2 * ζ) ≤ 1 := by rw [show -(1 / (q + 1)) + 2 * ζ = -(1 / (q + 1) - 2 * ζ) by ring]; exact b5
    have hm := h1 _ ⟨(le_max_left _ _).trans_lt hγ1, hγ2⟩ z (abs_le.1 (hz.trans hT1)) y (abs_le.1 (hy.trans hT1))
    set T := (n : ℝ) ^ (-(1 / (q + 1)) + 2 * ζ) with hTd
    have hT0 : 0 < T := by positivity
    have h3 : |z ^ 2 - y ^ 2| ≤ (2 * (n : ℝ) ^ (-(1 / (q + 1)) - 2 * ζ)) ^ 2 := by
      have h4 : |z + y| ≤ 2 * T := (abs_add_le _ _).trans (by linarith)
      calc |z ^ 2 - y ^ 2| = |z + y| * |z - y| := by rw [← abs_mul]; congr 1; ring
        _ ≤ 2 * T * (n : ℝ) ^ (-(1 / (q + 1)) - 6 * ζ) := by gcongr
        _ = 2 * ((n : ℝ) ^ (-(1 / (q + 1)) - 2 * ζ)) ^ 2 := by rw [mul_assoc, f2]
        _ ≤ _ := by nlinarith [sq_nonneg ((n : ℝ) ^ (-(1 / (q + 1)) - 2 * ζ))]
    have h4 : √|z ^ 2 - y ^ 2| ≤ 2 * (n : ℝ) ^ (-(1 / (q + 1)) - 2 * ζ) := (Real.sqrt_le_sqrt h3).trans (le_of_eq (Real.sqrt_sq (by positivity)))
    have h5 : n * (r 0 - (P : ℝ) / n) = r 0 * n - P := by field_simp
    calc _ ≤ n * (2 * (r 0 - (P : ℝ) / n) * √|z ^ 2 - y ^ 2|) := by gcongr
      _ = 2 * (r 0 * n - P) * √|z ^ 2 - y ^ 2| := by rw [← h5]; ring
      _ ≤ 2 * (n : ℝ) ^ (1 / (q + 1) + ζ) * (2 * (n : ℝ) ^ (-(1 / (q + 1)) - 2 * ζ)) := by gcongr
      _ = 4 * (n : ℝ) ^ (-ζ) := by rw [← f3]; ring
      _ ≤ 1 := by linarith
  · have hpn : (p n : ℝ) / n < r 0 := (div_lt_iff₀ hn0).2 b6
    have hle : (P : ℝ) / n ≤ (p n : ℝ) / n := by gcongr
    have hm := h2 _ ⟨((le_max_right _ _).trans_lt hγ1).trans_le hle, hpn⟩ _ ⟨(le_max_right _ _).trans_lt hγ1, hγ2⟩ hle
    have h3 : (r 0 - (P : ℝ) / n) ^ (1 / q) ≤ ((n : ℝ) ^ (1 / (q + 1) + q * ζ / 2) / n) ^ (1 / q) := by
      refine Real.rpow_le_rpow (by linarith) ?_ (by positivity)
      rw [le_div_iff₀ hn0]
      have : (r 0 - (P : ℝ) / n) * n = r 0 * n - P := by field_simp
      rw [this]; exact a6
    have h4 : n * (C * ((p n : ℝ) / n - (P : ℝ) / n) * (r 0 - (P : ℝ) / n) ^ (1 / q)) ≤ 1 := by
      have h5 : n * ((p n : ℝ) / n - (P : ℝ) / n) = p n - P := by field_simp
      have h6 : 0 ≤ (r 0 - (P : ℝ) / n) ^ (1 / q) := Real.rpow_nonneg (by linarith) _
      calc _ = C * (p n - P) * (r 0 - (P : ℝ) / n) ^ (1 / q) := by rw [← h5]; ring
        _ ≤ C * (2 * K * (n : ℝ) ^ (1 / (q + 1) - ζ)) * ((n : ℝ) ^ (1 / (q + 1) + q * ζ / 2) / n) ^ (1 / q) := by gcongr
        _ = C * (2 * K) * (n : ℝ) ^ (-(ζ / 2)) := by rw [← f6]; ring
        _ ≤ C * (2 * K) * (1 / (C * (2 * K) + 1)) := by gcongr
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
    have h7 := mul_le_mul_of_nonneg_left hm hn0.le
    linarith

include hr hα hβ hφ in
omit hp hq hκ hk hx hpl hlt hT in
/-- `central_norm_core` with the potentials of the nodes and of the excess density. -/
theorem central_norm_step {n p P m K : ℕ} (hn : 2 ≤ n) (hnP : n ≤ P) (hm : 1 ≤ m) (hdeg : P + 2 * (m - 1) * K ≤ p) {x : Fin n → ℝ} (hx : IsNodes r closed n x)
    (i : Fin n) (y : Fin (P - n) → ℝ) {T W δ a₀ E₁ E₂ E₃ : ℝ} (hW : ∀ z : ℝ, |z| ≤ 1 / 4 → jacobi α β z ≤ W) (hW0 : 0 ≤ W) (hT : 0 < T) (hT4 : T ≤ 1 / 4)
    (hxi : |x i| ≤ T / 2) (ha₀ : 0 < a₀) (hδ : 0 < δ) (hy : ∀ j, δ ≤ |x i - y j|)
    (ha1 : ∀ z, |z| ≤ 1 / 4 → (∏ l ∈ Finset.univ.erase i, |z - x l|) * max |z - x i| (1 / n) ≤ Real.exp (n * potential (rho r) z + E₁))
    (ha2 : Real.exp (n * potential (rho r) (x i) - E₁) * n ≤ ∏ l ∈ Finset.univ.erase i, |x i - x l|)
    (ha3 : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∏ l ∈ Finset.univ.erase i, |z - x l| ≤ Real.exp (n * potential (rho r) z + E₃))
    (hb1 : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∏ j, |z - y j| ≤ Real.exp (n * potential (excess r ((P : ℝ) / n)) z + E₃))
    (hb2 : Real.exp (n * potential (excess r ((P : ℝ) / n)) (x i) - E₃) ≤ ∏ j, |x i - y j|)
    (hb3 : ∀ z, |z| ≤ T → ∏ j, |z - y j| ≤ (∏ j, |x i - y j|) *
      Real.exp (n * (potential (excess r ((P : ℝ) / n)) z - potential (excess r ((P : ℝ) / n)) (x i)) + E₂))
    (hmod : ∀ z, |z| ≤ T → |z - x i| ≤ a₀ → n * (potential (density r ((P : ℝ) / n)) z - potential (density r ((P : ℝ) / n)) (x i)) ≤ 1) :
    normSq (jacobi α β) (fit φ x p (Pi.single i 1)) ≤
      W * ((((4 / Real.pi ^ 2) ^ K)⁻¹ * Real.exp (2 * E₁ + E₂ + 1) / n) ^ 2 * (2 * Real.pi / (1 / n)) +
          (((4 / Real.pi ^ 2) ^ K)⁻¹ * Real.exp (2 * E₁ + E₂) / n) ^ 2 * Real.exp (n * rate r ((P : ℝ) / n)) * (2 * Real.pi / a₀)) +
        (((4 / Real.pi ^ 2) ^ K)⁻¹ * (16 / (m * T) ^ 2) ^ K * Real.exp (E₁ + 3 * E₃)) ^ 2 * Real.exp (n * rate r ((P : ℝ) / n)) := by
  have hw := isWeight_jacobi hα hβ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hγ0 : 0 < (P : ℝ) / n := by
    have : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
    positivity
  have hx1 : x i ∈ Set.Icc (-1 : ℝ) 1 := (hx i).1
  have hsplit : ∀ z ∈ Set.Icc (-1 : ℝ) 1, potential (rho r) z + potential (excess r ((P : ℝ) / n)) z - (potential (rho r) (x i) + potential (excess r ((P : ℝ) / n)) (x i)) =
      potential (density r ((P : ℝ) / n)) z - potential (density r ((P : ℝ) / n)) (x i) := fun z hz => by
    rw [potential_split hr hγ0 hz, potential_split hr hγ0 hx1]
  refine central_norm_core hw hφ hw.integral_eq_one (fun z hz => ?_) hn hnP hm hdeg (hx.strictMono hr hn).injective i y (fun j h => ?_)
    (fun z _ hz => hW z (by linarith)) hW0 hT hT4 hxi ha₀ ha1 ha2 ha3 hb1 hb2 hb3 (fun z hz hzx => ?_) (fun z hz => ?_)
  · obtain ⟨c, hc, h⟩ := (jacobi_spec.1 α β hα hβ).1
    rw [h]
    have := Real.rpow_nonneg (by linarith [hz.2] : 0 ≤ 1 - z) α
    have := Real.rpow_nonneg (by linarith [hz.1] : 0 ≤ 1 + z) β
    positivity
  · have := hy j; rw [h, sub_self, abs_zero] at this; linarith
  · rw [hsplit z (abs_le.1 (by linarith))]; exact hmod z hz hzx
  · rw [hsplit z hz]
    have := mul_le_mul_of_nonneg_left (potential_sub_le hr hγ0 hz hx1) hn0.le
    linarith

include hr hq hα hβ hφ in
omit hp hκ hk hx hpl hlt hT in
/-- The bound for one node and one `n`, with the scales put in. -/
theorem central_norm_at {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : 4 * ζ ≤ 1 / (q + 1)) {n p P K : ℕ} (hn : 2 ≤ n) (hnP : n ≤ P) (hdeg : P + 2 * (cutM q ζ n - 1) * K ≤ p)
    {x : Fin n → ℝ} (hx : IsNodes r closed n x) (i : Fin n) {W C₁ C₂ C₅ g S₀ : ℝ} (hW : ∀ z : ℝ, |z| ≤ 1 / 4 → jacobi α β z ≤ W) (hW0 : 0 ≤ W)
    (hK : 6 * C₅ + 2 ≤ 4 * K * ζ) (hS₀ : 0 < S₀) (b3 : (n : ℝ) ^ (-ζ) ≤ min (1 / 2) (1 / (4 * S₀ * 2 ^ q))) (b4 : (n : ℝ) ^ (-(1 / (q + 1) - 2 * ζ)) ≤ 1 / 8)
    (hC₂ : C₂ = 2 + 4 * Real.log 3 + 10 * Real.pi) (hi : |x i| < (n : ℝ) ^ (-(1 / (q + 1)) + ζ))
    (hzer : ∀ T δ x₀ : ℝ, 0 < δ → δ < T → T ≤ 1 / 8 →
      |x₀| ≤ T → 4 * n * δ * (S₀ * (2 * T) ^ q) ≤ 1 → ∃ y : Fin (P - n) → ℝ, (∀ j, δ ≤ |x₀ - y j|) ∧
      (∀ z ∈ Set.Icc (-1 : ℝ) 1, ∏ j, |z - y j| ≤ Real.exp (n * potential (excess r ((P : ℝ) / n)) z + C₅ * Real.log n)) ∧
      Real.exp (n * potential (excess r ((P : ℝ) / n)) x₀ - C₅ * Real.log n) ≤ ∏ j, |x₀ - y j| ∧
      ∀ z, |z| ≤ T → ∏ j, |z - y j| ≤ (∏ j, |x₀ - y j|) *
        Real.exp (n * (potential (excess r ((P : ℝ) / n)) z - potential (excess r ((P : ℝ) / n)) x₀) + (2 + 4 * Real.log (3 * T / δ) + 10 * Real.pi)))
    (hcr : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∏ l ∈ Finset.univ.erase i, |z - x l| ≤ Real.exp (n * potential (rho r) z + C₅ * Real.log n))
    (d1 : ∀ z, |z| ≤ 1 / 4 → (∏ l ∈ Finset.univ.erase i, |z - x l|) * max |z - x i| (1 / n) ≤ Real.exp (n * potential (rho r) z + (ζ * Real.log n + C₁)))
    (d2 : Real.exp (n * potential (rho r) (x i) - (ζ * Real.log n + C₁)) * n ≤ ∏ l ∈ Finset.univ.erase i, |x i - x l|)
    (b1 : ∀ z y : ℝ, |z| ≤ (n : ℝ) ^ (-(1 / (q + 1)) + 2 * ζ) → |y| ≤ (n : ℝ) ^ (-(1 / (q + 1)) + 2 * ζ) → |z - y| ≤ (n : ℝ) ^ (-(1 / (q + 1)) - 6 * ζ) →
      n * (potential (density r ((P : ℝ) / n)) z - potential (density r ((P : ℝ) / n)) y) ≤ 1)
    (b2 : n * rate r ((P : ℝ) / n) ≤ g + 1) :
    normSq (jacobi α β) (fit φ x p (Pi.single i 1)) ≤
      (W * ((4 / Real.pi ^ 2) ^ K)⁻¹ ^ 2 * Real.exp (2 * C₁ + C₂ + 1) ^ 2 * (2 * Real.pi) * (1 + Real.exp 1) +
          ((4 / Real.pi ^ 2) ^ K)⁻¹ ^ 2 * (16 ^ K) ^ 2 * Real.exp C₁ ^ 2 * Real.exp 1) *
        (n : ℝ) ^ ((16 * q + 34) * ζ) * ((n : ℝ) ^ (-1 : ℝ) + (n : ℝ) ^ (-2 + 1 / (q + 1)) * Real.exp g) := by
  have hpi := Real.pi_pos
  have he0 : 0 < 1 / (q + 1) := by positivity
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨f1, -, -, f4, f5, -⟩ := scale_facts (ζ := ζ) hq hn0
  obtain ⟨m1, m2, -⟩ := cutM_facts (q := q) (ζ := ζ) (by omega : 1 ≤ n)
  set T := (n : ℝ) ^ (-(1 / (q + 1)) + 2 * ζ) with hTd
  set δ := (n : ℝ) ^ (-(1 / (q + 1)) - (2 * q + 1) * ζ) with hδd
  have hT0 : 0 < T := by positivity
  have hδ0 : 0 < δ := by positivity
  have hT8 : T ≤ 1 / 8 := by rw [hTd, show -(1 / (q + 1)) + 2 * ζ = -(1 / (q + 1) - 2 * ζ) by ring]; exact b4
  have hδT : δ < T := Real.rpow_lt_rpow_of_exponent_lt hn1 (by nlinarith [mul_pos hq hζ])
  have hxi : |x i| ≤ T / 2 := by
    refine hi.le.trans ?_
    have e : (n : ℝ) ^ (-(1 / (q + 1)) + ζ) = T * (n : ℝ) ^ (-ζ) := by rw [hTd, ← Real.rpow_add hn0]; congr 1; ring
    rw [e]
    have := b3.trans (min_le_left _ _)
    nlinarith
  have hsmall : 4 * n * δ * (S₀ * (2 * T) ^ q) ≤ 1 := by
    rw [Real.mul_rpow (by norm_num) hT0.le]
    calc _ = 4 * S₀ * 2 ^ q * (n * δ * T ^ q) := by ring
      _ ≤ 4 * S₀ * 2 ^ q * (1 / (4 * S₀ * 2 ^ q)) := by rw [f1]; have := b3.trans (min_le_right _ _); gcongr
      _ = 1 := by field_simp
  obtain ⟨y, hy1, hy2, hy3, hy4⟩ := hzer T δ (x i) hδ0 hδT hT8 (by linarith) hsmall
  have hE₂ : 2 + 4 * Real.log (3 * T / δ) + 10 * Real.pi = 4 * (2 * q + 3) * ζ * Real.log n + C₂ := by
    rw [mul_div_assoc, f5, Real.log_mul (by norm_num) (by positivity), Real.log_rpow hn0, hC₂]; ring
  rw [hE₂] at hy4
  have key := central_norm_step hr hα hβ hφ hn hnP m1 hdeg hx i y
    (T := T) (W := W) (δ := δ) (a₀ := (n : ℝ) ^ (-(1 / (q + 1)) - 6 * ζ)) (E₁ := ζ * Real.log n + C₁) (E₂ := 4 * (2 * q + 3) * ζ * Real.log n + C₂) (E₃ := C₅ * Real.log n)
    hW hW0 hT0 (by linarith) hxi (by positivity) hδ0 hy1 d1 d2 hcr hy2 hy3 hy4
    (fun z hz hzx => b1 z _ hz (by linarith) hzx)
  refine key.trans ?_
  have hmT : (n : ℝ) ^ ζ ≤ cutM q ζ n * T := by rw [← f4]; gcongr
  exact norm_arith hq hζ hn1.le hW0 (by positivity) hK hmT b2

include hx hα hβ hφ

/-- Lemma 15 of the written proof for one node: the squared norm of the interpolant that is `1` at a
node near `0` and `0` at the other nodes. -/
theorem exists_central_norm {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : 4 * ζ ≤ 1 / (q + 1)) (hζ2 : 1 / (q + 1) + ζ < 1) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ i : Fin n,
    |x n i| < (n : ℝ) ^ (-(1 / (q + 1)) + ζ) → normSq (jacobi α β) (fit φ (x n) (p n) (Pi.single i 1)) ≤
      C * (n : ℝ) ^ ((16 * q + 34) * ζ) * ((n : ℝ) ^ (-1 : ℝ) + (n : ℝ) ^ (-2 + 1 / (q + 1)) * Real.exp (n * rate r ((p n : ℝ) / n))) := by
  obtain ⟨S₀, hS₀, C₃, hC₃, hzer⟩ := exists_central_zeros hr hp hq hk
  obtain ⟨C₄, hC₄, hcr⟩ := exists_node_prod hr
  obtain ⟨C₁, hC₁, n₁, hpr⟩ := exists_node_prod_precise hr hζ
  obtain ⟨W, hW0, hW⟩ := exists_weight_bound (α := α) (β := β)
  have hpi := Real.pi_pos
  obtain ⟨K, hK⟩ := exists_nat_ge ((6 * max C₃ C₄ + 2) / (4 * ζ))
  have hK' : 6 * max C₃ C₄ + 2 ≤ 4 * K * ζ := by rw [div_le_iff₀ (by linarith)] at hK; linarith
  have he0 : 0 < 1 / (q + 1) := by positivity
  refine ⟨W * ((4 / Real.pi ^ 2) ^ K)⁻¹ ^ 2 * Real.exp (2 * C₁ + (2 + 4 * Real.log 3 + 10 * Real.pi) + 1) ^ 2 * (2 * Real.pi) * (1 + Real.exp 1) +
          ((4 / Real.pi ^ 2) ^ K)⁻¹ ^ 2 * (16 ^ K) ^ 2 * Real.exp C₁ ^ 2 * Real.exp 1, ?_, ?_⟩
  rotate_left
  · filter_upwards [cutQ_facts hr hp hq hpl hlt hT hζ (by linarith) K, modulus_facts hr hp hq hκ hk hpl hlt hT hζ hζ1 hζ2 K,
      eventually_neg_pow_le hζ (show 0 < min (1 / 2) (1 / (4 * S₀ * 2 ^ q)) by positivity),
      eventually_neg_pow_le (show 0 < 1 / (q + 1) - 2 * ζ by linarith) (show (0 : ℝ) < 1 / 8 by norm_num), eventually_ge_atTop n₁, eventually_ge_atTop 2]
      with n ⟨a1, a2, a3, _⟩ ⟨b1, b2⟩ b3 b4 b5 b6 i hi
    have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hC3le : C₃ * Real.log n ≤ max C₃ C₄ * Real.log n := mul_le_mul_of_nonneg_right (le_max_left _ _) hL
    have hC4le : C₄ * Real.log n ≤ max C₃ C₄ * Real.log n := mul_le_mul_of_nonneg_right (le_max_right _ _) hL
    have ht : (n : ℝ) ^ (-(1 / (q + 1)) + ζ) ≤ 1 / 4 := by
      have : (n : ℝ) ^ (-(1 / (q + 1)) + ζ) ≤ (n : ℝ) ^ (-(1 / (q + 1) - 2 * ζ)) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
      linarith
    obtain ⟨d1, d2⟩ := hpr closed n b5 b6 (x n) (hx n b6) i (by linarith)
    exact central_norm_at hr hq hα hβ hφ hζ hζ1 b6 a1 a3 (hx n b6) i hW hW0 hK' hS₀ b3 b4 rfl hi
      (fun T δ x₀ h1 h2 h3 h4 h5 => by
        obtain ⟨y, hy1, hy2, hy3, hy4⟩ := hzer n b6 _ a1 a2 T δ x₀ h1 h2 h3 h4 h5
        exact ⟨y, hy1, fun z hz => (hy2 z hz).trans (Real.exp_le_exp.2 (add_le_add le_rfl hC3le)), le_trans (Real.exp_le_exp.2 (sub_le_sub_left hC3le _)) hy3, hy4⟩)
      (fun z hz => ((hcr closed n b6 (x n) (hx n b6) z hz).2.1 i).trans (Real.exp_le_exp.2 (add_le_add le_rfl hC4le)))
      (fun z hz => (d1 z hz).trans (le_of_eq (by rw [add_assoc]))) (le_trans (le_of_eq (by rw [sub_sub])) d2) b1 b2
  · positivity

end

end ExponentialWindow
