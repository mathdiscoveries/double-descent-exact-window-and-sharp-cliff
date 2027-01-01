/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.InghamHalf
public import ExponentialWindowDoubleDescentPolynomialRegression.NodeAngles
public import ExponentialWindowDoubleDescentPolynomialRegression.JacobiSpec

/-!
# Lemma 4: stability above the window

For `p ≥ γ n` with `γ > γ₊` and large `n` the smallest eigenvalue of `A Aᵀ` is at least `c n`; this is proved
for the arcsine weight. In the form used here, for every Jacobi weight with exponents at least `-1/2`, the
interpolant of least norm to data `y` has `‖q‖² ≤ (C/n) ∑ y_i²`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

theorem sum_chebOrth_sq {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1)
    (S : Finset (Fin n)) (p : ℕ) (c : Fin n → ℝ) :
    ∑ k : Fin p, (∑ i ∈ S, c i * (chebOrth k).eval (x i)) ^ 2 =
      ∑ k ∈ Finset.range p,
        (if k = 0 then 1 else 2) * (∑ i ∈ S, c i * Real.cos (k * Real.arccos (x i))) ^ 2 := by
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ∀ i, (chebOrth k).eval (x i) =
      (if (k : ℕ) = 0 then 1 else √2) * Real.cos (k * Real.arccos (x i)) := fun i => by
    conv_lhs => rw [← Real.cos_arccos (hx i).1 (hx i).2]
    rw [eval_chebOrth_cos]
    split_ifs with h
    · simp [h]
    · rfl
  have h2 : ∑ i ∈ S, c i * (chebOrth k).eval (x i) =
      (if (k : ℕ) = 0 then 1 else √2) * ∑ i ∈ S, c i * Real.cos (k * Real.arccos (x i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [h1]; ring
  rw [h2, mul_pow]
  congr 1
  split_ifs
  · norm_num
  · exact Real.sq_sqrt zero_le_two

/-- The interpolating polynomial of least norm for the arcsine weight. -/
theorem normSq_fit_cheb_le {n p : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (hnp : n < p) {L : ℝ}
    (hL : 0 < L) (h : ∀ c : Fin n → ℝ, L * ∑ j, c j ^ 2 ≤
      ∑ k : Fin p, (∑ j, c j * (chebOrth k).eval (x j)) ^ 2) (y : Fin n → ℝ) :
    normSq arcsine (fit chebOrth x p y) ≤ (∑ j, y j ^ 2) / L := by
  have hO := isOrthonormal_chebOrth
  set A := design chebOrth x p with hA
  set z := (A * Aᵀ)⁻¹ *ᵥ y with hz
  have hd : pinv A *ᵥ y = Aᵀ *ᵥ z := by
    rw [hz, mulVec_mulVec, pinv, ite_eq_right (not_le.2 hnp)]
  have hAd : A *ᵥ (Aᵀ *ᵥ z) = y := by
    rw [← hd, mulVec_mulVec, design_mul_pinv isWeight_arcsine hO hx hnp.le, one_mulVec]
  have h1 : normSq arcsine (fit chebOrth x p y) = ∑ k, (Aᵀ *ᵥ z) k ^ 2 := by
    rw [fit_eq_comb, normSq_comb isWeight_arcsine hO, ← hA, hd]
  have h2 : ∑ k, (Aᵀ *ᵥ z) k ^ 2 = ∑ j, z j * y j := by
    have : ∑ k, (Aᵀ *ᵥ z) k ^ 2 = (Aᵀ *ᵥ z) ⬝ᵥ (Aᵀ *ᵥ z) := by
      simp only [dotProduct, sq]
    rw [this, mulVec_transpose, ← dotProduct_mulVec, ← mulVec_transpose, hAd]
    rfl
  have h3 : L * ∑ j, z j ^ 2 ≤ ∑ k, (Aᵀ *ᵥ z) k ^ 2 := by
    refine (h z).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    congr 1
    simp only [mulVec, dotProduct, transpose_apply, hA, design, of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h4 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z y
  rw [h1]
  set X := ∑ k, (Aᵀ *ᵥ z) k ^ 2
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hY0 : 0 ≤ ∑ j, y j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← h2] at h4
  rw [le_div_iff₀ hL]
  rcases hX0.eq_or_lt with h5 | h5
  · rw [← h5, zero_mul]; exact hY0
  · have h6 : X ^ 2 * L ≤ X * ∑ j, y j ^ 2 := by
      calc X ^ 2 * L ≤ (∑ j, z j ^ 2) * (∑ j, y j ^ 2) * L := by gcongr
        _ = (L * ∑ j, z j ^ 2) * ∑ j, y j ^ 2 := by ring
        _ ≤ _ := by gcongr
    have h7 : X * (X * L) ≤ X * ∑ j, y j ^ 2 := by linarith
    exact le_of_mul_le_mul_left h7 h5

/-- The Jacobi weights are at most a constant times the arcsine weight. -/
theorem jacobi_le {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Set.Ioo (-1 : ℝ) 1, jacobi α β x ≤ C * arcsine x := by
  have hpi := Real.pi_pos
  have h1 := integral_jac_pos hα hβ
  refine ⟨2 ^ (α + 1 / 2) * 2 ^ (β + 1 / 2) * Real.pi / ∫ t in (-1 : ℝ)..1, jac α β t,
    by positivity, fun x hx => ?_⟩
  rw [jacobi_eq, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (jac_le hα hβ hx) h1.le

theorem normSq_mono_weight {w w' : ℝ → ℝ} (hw : IsWeight w) (hw' : IsWeight w') {C : ℝ}
    (h : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, w x ≤ C * w' x) (q : ℝ[X]) :
    normSq w q ≤ C * normSq w' q := by
  have hi : ∀ {v : ℝ → ℝ}, IsWeight v →
      IntervalIntegrable (fun x => q.eval x ^ 2 * v x) volume (-1) 1 := fun hv =>
    hv.integrable.continuousOn_mul (q.continuous.pow 2).continuousOn
  rw [normSq, normSq, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) (hi hw) ((hi hw').const_mul _)
    fun x hx => ?_
  calc _ ≤ q.eval x ^ 2 * (C * w' x) := mul_le_mul_of_nonneg_left (h x hx) (sq_nonneg _)
    _ = _ := by ring

/-- Lower bound for the cosine sums of coefficients on a set `S` of separated nodes; the form of Lemma 4 that is also used away
from the centre. -/
theorem exists_frame {κ : ℝ} (h0 : 0 < κ) (h1 : κ < 1) {m₀ : ℝ} (hm₀ : 0 < m₀) :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ ∀ (n : ℕ), n₀ ≤ n → 2 ≤ n → ∀ x : Fin n → ℝ,
      (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) → ∀ (M : ℝ) (S : Finset (Fin n)), m₀ ≤ M →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
          Real.pi / (n * M) ≤ |Real.arccos (x i) - Real.arccos (x j)|) →
        (∀ i ∈ S, Real.arccos (x i) ≠ 0 → Real.arccos (x i) ≠ Real.pi →
          Real.pi / (n * M) ≤ 2 * Real.arccos (x i) ∧
            Real.pi / (n * M) ≤ 2 * (Real.pi - Real.arccos (x i))) →
        ∀ p : ℕ, 1 ≤ p → n * M ≤ κ * p → ∀ c' : Fin n → ℝ, c * p * ∑ i ∈ S, c' i ^ 2 ≤
          ∑ k : Fin p, (∑ i ∈ S, c' i * (chebOrth k).eval (x i)) ^ 2 := by
  have hpi := Real.pi_pos
  obtain ⟨c, δ₀, hc, hδ₀, hδ₀1, H⟩ := exists_ingC_ge h0 h1
  refine ⟨c / 2, ⌈Real.pi / (m₀ * δ₀)⌉₊, by positivity,
    fun n hn0 hn x hx M S hM hd he p hp hpM c' => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hM0 : 0 < M := hm₀.trans_le hM
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  set δ := Real.pi / (n * M) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ δ₀ := by
    have h2 := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).2 hn0)
    rw [div_le_iff₀ (by positivity)] at h2
    rw [hδ, div_le_iff₀ (by positivity)]
    calc Real.pi ≤ n * (m₀ * δ₀) := h2
      _ ≤ n * (M * δ₀) := by gcongr
      _ = _ := by ring
  have h2 : Real.pi ≤ κ * (p * δ) := by
    have h3 : κ * (p * δ) = Real.pi * (κ * p / (n * M)) := by rw [hδ]; ring
    rw [h3]
    exact le_mul_of_one_le_right hpi.le ((one_le_div (by positivity)).2 hpM)
  have h3 := H δ p hδ0 hδ1 hp h2
  have h4 : Real.pi < p * δ := by
    have : 0 < (p : ℝ) * δ := by positivity
    nlinarith
  rw [sum_chebOrth_sq hx]
  refine le_trans ?_ (ingham_cos hp hδ0 ((hδ1.trans hδ₀1).trans (by linarith [Real.pi_gt_three])) h4
    (le_trans (by positivity) h3) (θ := fun i => Real.arccos (x i))
    (fun i _ => ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩) hd he c')
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith

/-- Lemma 4 for the arcsine weight. -/
theorem exists_frame_nodes {r : ℝ → ℝ} (hr : IsDesign r) {γ : ℝ} (hγ : ratioMax r < γ) :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ ∀ (closed : Bool) (n : ℕ), n₀ ≤ n → 2 ≤ n → ∀ x : Fin n → ℝ,
      IsNodes r closed n x → ∀ p : ℕ, γ * n ≤ p → ∀ c' : Fin n → ℝ, c * n * ∑ i, c' i ^ 2 ≤
        ∑ k : Fin p, (∑ i, c' i * (chebOrth k).eval (x i)) ^ 2 := by
  have hr1 := hr.one_le_ratioMax
  have hpi := Real.pi_pos
  have hγ0 : 0 < γ := by linarith
  obtain ⟨c, n₀, hc, H⟩ := exists_frame (κ := ratioMax r / γ) (by positivity)
    ((div_lt_one hγ0).2 hγ) (m₀ := 1) one_pos
  refine ⟨c, n₀, hc, fun closed n hn0 hn x hx p hp c' => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hM : 0 < ratioMax r := by linarith
  have hpn : (n : ℝ) ≤ p := by nlinarith
  have hp1 : 1 ≤ p := by
    have : (1 : ℝ) ≤ p := by linarith
    exact_mod_cast this
  refine le_trans ?_ (H n hn0 hn x (fun i => (hx i).1) (ratioMax r) Finset.univ hr1
    (fun i _ j _ hij => ?_) (fun i _ h0 h1 => ⟨?_, ?_⟩) p hp1 ?_ c')
  · have : 0 ≤ ∑ i, c' i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    gcongr
  · refine le_trans ?_ (abs_angle_gap hr hn hx i j)
    have h2 : (1 : ℝ) ≤ |(j : ℝ) - i| := by
      have : ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) ≠ 0 := fun h => hij (Fin.ext (by omega))
      have := Int.one_le_abs this
      exact_mod_cast this
    gcongr
    exact le_mul_of_one_le_right hpi.le h2
  · exact (angle_end hr hn hx hM i).2 (fun t ht => hr.le_ratioMax ⟨(hx i).1.1.trans ht.1, ht.2⟩) h0
  · exact (angle_end hr hn hx hM i).1 (fun t ht => hr.le_ratioMax ⟨ht.1, ht.2.trans (hx i).1.2⟩) h1
  · rw [div_mul_eq_mul_div, le_div_iff₀ hγ0]
    calc (n : ℝ) * ratioMax r * γ = ratioMax r * (γ * n) := by ring
      _ ≤ _ := by gcongr

/-- Lemma 4: the interpolants of least norm are bounded by the data. -/
theorem exists_fit_le {r : ℝ → ℝ} (hr : IsDesign r) {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β)
    {γ : ℝ} (hγ : ratioMax r < γ) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ φ : ℕ → ℝ[X], IsOrthonormal (jacobi α β) φ →
      ∀ (closed : Bool) (n : ℕ), n₀ ≤ n → 2 ≤ n → ∀ x : Fin n → ℝ, IsNodes r closed n x →
        ∀ p : ℕ, γ * n ≤ p → ∀ y : Fin n → ℝ,
          normSq (jacobi α β) (fit φ x p y) ≤ C / n * ∑ i, y i ^ 2 := by
  obtain ⟨c, n₀, hc, H⟩ := exists_frame_nodes hr hγ
  obtain ⟨C, hC, hCw⟩ := jacobi_le hα hβ
  refine ⟨C / c, n₀, by positivity, fun φ hφ closed n hn0 hn x hx p hp y => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : n < p := by
    have := hr.one_le_ratioMax
    have : (n : ℝ) < p := by nlinarith
    exact_mod_cast this
  have hinj := (hx.strictMono hr hn).injective
  have hL : 0 < c * n := by positivity
  have h4 := normSq_fit_cheb_le hinj hnp hL (H closed n hn0 hn x hx p hp) y
  refine (normSq_fit_le (isWeight_jacobi hα hβ) hφ hinj hnp.le y (q := fit chebOrth x p y)
    (degree_fit_lt isOrthonormal_chebOrth x p y)
    (eval_fit isWeight_arcsine isOrthonormal_chebOrth hinj hnp.le y)).trans
    ((normSq_mono_weight (isWeight_jacobi hα hβ) isWeight_arcsine hCw _).trans ?_)
  calc _ ≤ C * ((∑ j, y j ^ 2) / (c * n)) := by gcongr
    _ = _ := by field_simp

end ExponentialWindow
