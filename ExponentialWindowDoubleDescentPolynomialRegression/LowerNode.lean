/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.LowerCore

/-!
# The interpolant of a central node is large

The lower bound of the written section 6.5 for one node, by interpolation, in the setting of `sharp_cliff`: the value `1` of the
interpolant at the node is written with its values at the zeros of the excess density. The zeros in `[-T, T]` give the main
term, and the cut-off makes the other terms small.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

variable {r : ℝ → ℝ} {q κ : ℝ} (hr : IsDesign r) (hp : IsPeaked r) (hq : 0 < q) (hk : HasPowerPeak r q κ)
  {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β)

/-- The sum over the zeros is split into the zeros in `[-T, T]` and the others. -/
theorem sum_split_le {m : ℕ} (y : Fin m → ℝ) (f : Fin m → ℝ) {T A B N M : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hN : ((Finset.univ.filter fun k => |y k| ≤ T).card : ℝ) ≤ N)
    (hM : (m : ℝ) ≤ M) (h1 : ∀ k, |y k| ≤ T → f k ≤ A) (h2 : ∀ k, T < |y k| → f k ≤ B) : ∑ k, f k ≤ N * A + M * B := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun k => |y k| ≤ T]
  refine add_le_add ?_ ?_
  · refine (Finset.sum_le_card_nsmul _ _ A fun k hk => h1 k (Finset.mem_filter.1 hk).2).trans ?_
    rw [nsmul_eq_mul]; gcongr
  · refine (Finset.sum_le_card_nsmul _ _ B fun k hk => h2 k (not_le.1 (Finset.mem_filter.1 hk).2)).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hM) hB
    have := Finset.card_filter_le (Finset.univ : Finset (Fin m)) fun k => ¬|y k| ≤ T
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this

/-- The cut-off at a zero outside `[-T, T]`. -/
theorem cut_far {m K : ℕ} (hm : 1 ≤ m) {T y x : ℝ} (hT : 0 < T) (hy : T < |y|) (hx : |x| ≤ T / 2) (h2 : |y - x| ≤ 2) (h0 : y - x ≠ 0) :
    |(cutP m K).eval (y - x)| ≤ (16 / (m * T) ^ 2) ^ K := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨b5, -⟩ := cutP_mem hm K h2
  have h1 : T / 2 ≤ |y - x| := by have := abs_sub_abs_le_abs_sub y x; linarith
  rw [abs_of_nonneg b5]
  refine (cutP_le hm K h2 h0).trans ?_
  refine pow_le_pow_left₀ (by positivity) ?_ K
  have h3 : (T / 2) ^ 2 ≤ (y - x) ^ 2 := by rw [← sq_abs (y - x)]; gcongr
  have h4 : 0 < (y - x) ^ 2 := by positivity
  rw [mul_pow, mul_pow]
  calc 4 / ((m : ℝ) ^ 2 * (y - x) ^ 2) ≤ 4 / ((m : ℝ) ^ 2 * (T / 2) ^ 2) := by gcongr
    _ = _ := by field_simp; norm_num

/-- The distance `η = 2/(M₀ n)` from the nodes is small enough. -/
theorem eta_facts {M₀ M₁ n δ : ℝ} (hM₁ : 1 ≤ M₁) (hM0 : 64 * M₁ ≤ M₀) (hn : 2 ≤ n) (hn₃ : M₀ ≤ n) (hnδ : 1 ≤ n * δ) :
    1 / n ^ 2 ≤ 2 / (M₀ * n) ∧ 2 / (M₀ * n) ≤ 1 / 8 ∧ 4 * (2 / (M₀ * n)) * (M₁ * n * (δ + 2 * (2 / (M₀ * n))) + 4) ≤ δ := by
  have hn0 : 0 < n := by linarith
  have hM : 0 < M₀ := by linarith
  have h4 : 1 / n ≤ δ := by rw [div_le_iff₀ hn0]; linarith
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) h4
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  · have e : 4 * (2 / (M₀ * n)) * (M₁ * n * (δ + 2 * (2 / (M₀ * n))) + 4) = 8 * (M₁ / M₀) * δ + (32 * (M₁ / M₀) / M₀ + 32 / M₀) * (1 / n) := by field_simp; ring
    have h1 : M₁ / M₀ ≤ 1 / 64 := by rw [div_le_div_iff₀ hM (by norm_num)]; linarith
    have h2 : 32 / M₀ ≤ 1 / 2 := by rw [div_le_div_iff₀ hM (by norm_num)]; linarith
    have h3 : 32 * (M₁ / M₀) / M₀ ≤ 1 / 4 := by rw [div_le_div_iff₀ hM (by norm_num)]; linarith
    rw [e]
    calc _ ≤ 8 * (1 / 64) * δ + (1 / 4 + 1 / 2) * δ := by gcongr
      _ ≤ δ := by linarith

/-- The two sums together. -/
theorem lower_combine {C₃ g X l C₁ C₁' C₆ M N R A L D B : ℝ} (hX : 0 ≤ X) (hR : 0 ≤ R) (hB : 0 ≤ B) :
    N * (A * X * D * Real.exp (1 - g + ((l + C₁) + (l + C₁') + (5 / 2 + L + 20 * Real.pi)))) +
      R * (Real.exp (C₆ / 2 * M) * X * B * 2 * Real.exp (1 - g + 4 * (C₃ * M))) ≤
    Real.exp (-g) * X * (N * (A * D * Real.exp (2 * l + (1 + (C₁ + C₁' + (5 / 2 + 20 * Real.pi))) + L)) + R * (Real.exp ((C₆ / 2 + 4 * C₃) * M + 2) * B)) := by
  have hc := two_exp_one_le
  have e1 : Real.exp (1 - g + ((l + C₁) + (l + C₁') + (5 / 2 + L + 20 * Real.pi))) = Real.exp (-g) * Real.exp (2 * l + (1 + (C₁ + C₁' + (5 / 2 + 20 * Real.pi))) + L) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (C₆ / 2 * M) * X * B * 2 * Real.exp (1 - g + 4 * (C₃ * M)) = Real.exp (-g) * X * (Real.exp ((C₆ / 2 + 4 * C₃) * M) * (2 * Real.exp 1) * B) := by
    rw [show 1 - g + 4 * (C₃ * M) = -g + (1 + 4 * (C₃ * M)) by ring, Real.exp_add, Real.exp_add,
      show (C₆ / 2 + 4 * C₃) * M = C₆ / 2 * M + 4 * (C₃ * M) by ring, Real.exp_add (C₆ / 2 * M)]
    ring
  rw [e1, e2, mul_add, Real.exp_add _ 2]
  refine add_le_add (le_of_eq (by ring)) ?_
  calc _ ≤ R * (Real.exp (-g) * X * (Real.exp ((C₆ / 2 + 4 * C₃) * M) * Real.exp 2 * B)) := by gcongr
    _ = _ := by ring

include hr hp hq hk hα hβ

/-- Section 6.5 of the written proof for one node near `0`: the lower bound for the norm of the
interpolant, with all parameters free. -/
theorem exists_lower_node {ζ : ℝ} (hζ : 0 < ζ) : ∃ S₀ W C₂ C₅ : ℝ, 0 < S₀ ∧ 0 < W ∧ 0 ≤ C₅ ∧ ∃ n₀ : ℕ, ∀ (closed : Bool) (n : ℕ), n₀ ≤ n → 2 ≤ n → ∀ x : Fin n → ℝ, IsNodes r closed n x →
    ∀ p P m K : ℕ, 1 ≤ m → n ≤ p → p + 2 * (m - 1) * K < P → (P : ℝ) < r 0 * n → ∀ T δ : ℝ, 0 < δ → δ < T → T ≤ 1 / 8 → 4 * n * δ * (S₀ * (2 * T) ^ q) ≤ 1 → 1 ≤ n * δ →
    ∀ i, |x i| ≤ T / 2 → n * (potential (density r ((P : ℝ) / n)) (x i) - potential (density r ((P : ℝ) / n)) 0) ≤ 1 →
    ∀ Q : ℝ[X], Q.degree < p → (∀ j, Q.eval (x j) = if j = i then 1 else 0) →
      (4 / Real.pi ^ 2) ^ K ≤ Real.exp (-(n * rate r ((P : ℝ) / n) / 2)) * √(normSq (jacobi α β) Q) *
        (3 * T / δ * (√(2 / (δ * W)) * (2 * T * n) * Real.exp (2 * ζ * Real.log n + C₂ + 8 * Real.log (3 * T / δ))) +
          r 0 * n * (Real.exp (C₅ * Real.log n + 2) * (16 / (m * T) ^ 2) ^ K)) := by
  obtain ⟨S₀, M₁, hS₀, hM₁, hexc, k₀, hz⟩ := exists_good_zeros hr hp hq hk
  obtain ⟨M₀, hM01, hM0, C₁', hC₁', n₁, hlow⟩ := exists_node_prod_lower hr hζ (64 * M₁)
  obtain ⟨C₁, hC₁, n₂, hpre⟩ := exists_node_prod_precise hr hζ
  obtain ⟨C₃, hC₃, hcrude⟩ := exists_crude_prods hr (r 0) k₀
  obtain ⟨C₄, hC₄, hcrn⟩ := exists_node_prod hr
  obtain ⟨C₆, hC₆, hsup⟩ := exists_sq_sup_le hα hβ (r 0)
  obtain ⟨W, hW, hWle⟩ := exists_weight_lower hα hβ
  have hpi := Real.pi_pos
  refine ⟨S₀, W, 1 + (C₁ + C₁' + (5 / 2 + 20 * Real.pi)), C₆ / 2 + 4 * max C₃ C₄, hS₀, hW, by have := le_max_left C₃ C₄; positivity,
    max (max n₁ n₂) ⌈M₀⌉₊, fun closed n hn₀ hn x hx p P m K hm hnp hdeg hP T δ hδ hδT hT hsmall hnδ i hxi hmod Q hQ hQ1 => ?_⟩
  have hn₁ : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn₀)
  have hn₂ : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn₀)
  have hn₃ : M₀ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn₀)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hL : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hT0 : 0 < T := hδ.trans hδT
  have hM : 0 < M₀ := by linarith
  have hnP : n < P := by omega
  -- the zeros
  set η := 2 / (M₀ * n) with hηd
  obtain ⟨hη1, hη2, hη3⟩ := eta_facts hM₁ hM0 hn2 hn₃ hnδ
  rw [← hηd] at hη1 hη2 hη3
  obtain ⟨y, hymono, hyI, hd, hyU, hyx, hyy, hynear⟩ := hz closed n hn x hx P hnP hP T δ η hδ hδT hT hsmall hη1 hη2 hη3
    (fun t => Q.eval t ^ 2) (by fun_prop) (fun t => sq_nonneg _)
  obtain ⟨hratio, hcount⟩ := central_zeros_facts hr hq hS₀ hexc hn hnP hP hδ hδT hT hsmall hyI hd
  set γ := (P : ℝ) / n with hγ
  have hγ0 : 0 < γ := by have : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
                         positivity
  have hinj := (hx.strictMono hr hn).injective
  have hpk : 0 < 1 / (n : ℝ) ^ k₀ := by positivity
  have hxy : ∀ k j, y k ≠ x j := fun k j h => by have := hyx k j; rw [h, sub_self, abs_zero] at this; linarith
  have hxiI := (hx i).1
  have hxiT : |x i| ≤ T := by linarith
  have hsplit : ∀ z ∈ Set.Icc (-1 : ℝ) 1, potential (rho r) z + potential (excess r γ) z = potential (density r γ) z := fun z hz => potential_split hr hγ0 hz
  have hpot : ∀ k, n * potential (rho r) (x i) - n * potential (rho r) (y k) + n * (potential (excess r γ) (x i) - potential (excess r γ) (y k)) ≤ 1 - n * rate r γ / 2 := fun k => by
    have h1 := hsplit _ hxiI
    have h2 := hsplit _ (hyI k)
    rw [hyU k] at h2
    have h3 : n * potential (rho r) (x i) - n * potential (rho r) (y k) + n * (potential (excess r γ) (x i) - potential (excess r γ) (y k)) =
        n * (potential (density r γ) (x i) - potential (density r γ) 0) - n * rate r γ / 2 := by
      rw [← h1]
      linear_combination (n : ℝ) * (-1) * h2
    linarith
  have hprod : ∀ k, 0 < ∏ l ∈ Finset.univ.erase i, |y k - x l| := fun k => Finset.prod_pos fun l _ => abs_pos.2 (sub_ne_zero.2 (hxy k l))
  have hprod2 : ∀ k, 0 < ∏ l ∈ Finset.univ.erase k, |y k - y l| := fun k => Finset.prod_pos fun l hl =>
    abs_pos.2 (sub_ne_zero.2 fun h => Finset.ne_of_mem_erase hl (hymono.injective h).symm)
  have hall : ∀ k, ∏ l, |y k - x l| = |y k - x i| * ∏ l ∈ Finset.univ.erase i, |y k - x l| := fun k =>
    (Finset.mul_prod_erase _ (fun l => |y k - x l|) (Finset.mem_univ i)).symm
  have hdist2 : ∀ k, |y k - x i| ≤ 2 := fun k => abs_le.2 ⟨by linarith [(hyI k).1, hxiI.2], by linarith [(hyI k).2, hxiI.1]⟩
  have hN : 0 ≤ normSq (jacobi α β) Q := normSq_nonneg_of_weight hα hβ Q
  have h0 := lagrange_lower hm hnp hdeg hinj i hymono.injective hxy hQ hQ1
  refine h0.trans ?_
  have hr0 : 0 < r 0 := by linarith [(hp.lt_one_lt hr).2]
  have hQnat : (Q.natDegree : ℝ) ≤ r 0 * n := by
    have h1 : Q.natDegree ≤ p := natDegree_le_of_degree_le hQ.le
    have h2 : (Q.natDegree : ℝ) ≤ P := by exact_mod_cast h1.trans (by omega)
    linarith
  have hnear : ∀ k, |y k| ≤ T → |Q.eval (y k)| * |(cutP m K).eval (y k - x i)| * ((∏ l ∈ Finset.univ.erase i, |x i - x l|) / ∏ l ∈ Finset.univ.erase i, |y k - x l|) *
      ((∏ l ∈ Finset.univ.erase k, |x i - y l|) / ∏ l ∈ Finset.univ.erase k, |y k - y l|) ≤
        √(2 / (δ * W)) * √(normSq (jacobi α β) Q) * (2 * T * n) * Real.exp (1 - n * rate r γ / 2 + ((ζ * Real.log n + C₁) + (ζ * Real.log n + C₁') + (5 / 2 + 8 * Real.log (3 * T / δ) + 20 * Real.pi))) := fun k hk => by
    obtain ⟨a1, a2, a3⟩ := hynear k hk
    refine near_term (abs_nonneg _) ?_ (abs_nonneg _) ?_ hn0 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (hprod k) (Finset.prod_nonneg fun _ _ => abs_nonneg _) (hprod2 k)
      (u₀ := n * potential (rho r) (x i)) (u := n * potential (rho r) (y k)) (d := |y k - x i|) (s := n * (potential (excess r γ) (x i) - potential (excess r γ) (y k))) ?_ ?_ ?_
      (hratio k hk a2 (x i) hxiT) (hpot k)
    · rw [← Real.sqrt_mul (by positivity)]
      refine Real.abs_le_sqrt (a3.trans ?_)
      calc _ ≤ 2 / δ * (normSq (jacobi α β) Q / W) := mul_le_mul_of_nonneg_left (integral_sq_le hα hβ hW hWle Q hT0 hT) (by positivity)
        _ = _ := by field_simp
    · obtain ⟨b1, b2⟩ := cutP_mem hm K (hdist2 k)
      rw [abs_of_nonneg b1]; exact b2
    · have h1 := (hpre closed n hn₂ hn x hx i (by linarith)).1 (x i) (by linarith)
      rw [sub_self, abs_zero, max_eq_right (by positivity)] at h1
      rw [← add_assoc]; exact h1
    · rw [← hall]; exact hlow closed n hn₁ hn x hx (y k) (by linarith) a1
    · calc _ ≤ |y k| + |x i| := abs_sub _ _
        _ ≤ _ := by linarith
  have hfar : ∀ k, T < |y k| → |Q.eval (y k)| * |(cutP m K).eval (y k - x i)| * ((∏ l ∈ Finset.univ.erase i, |x i - x l|) / ∏ l ∈ Finset.univ.erase i, |y k - x l|) *
      ((∏ l ∈ Finset.univ.erase k, |x i - y l|) / ∏ l ∈ Finset.univ.erase k, |y k - y l|) ≤
        Real.exp (C₆ / 2 * Real.log n) * √(normSq (jacobi α β) Q) * (16 / (m * T) ^ 2) ^ K * 2 * Real.exp (1 - n * rate r γ / 2 + 4 * (max C₃ C₄ * Real.log n)) := fun k hk => by
    obtain ⟨b1, b2⟩ := hcrude closed n hn x hx
    obtain ⟨b3, b4⟩ := b2 P hnP.le hP.le y hyI hd k
    have c3 : C₃ * Real.log n ≤ max C₃ C₄ * Real.log n := mul_le_mul_of_nonneg_right (le_max_left _ _) hL
    have c4 : C₄ * Real.log n ≤ max C₃ C₄ * Real.log n := mul_le_mul_of_nonneg_right (le_max_right _ _) hL
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    refine far_term (abs_nonneg _) ?_ (abs_nonneg _) ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) (hprod k) (Finset.prod_nonneg fun _ _ => abs_nonneg _) (hprod2 k)
      (u₀ := n * potential (rho r) (x i)) (u := n * potential (rho r) (y k)) (d := |y k - x i|) (t₀ := n * potential (excess r γ) (x i)) (t := n * potential (excess r γ) (y k)) ?_ ?_ (hdist2 k) ?_ ?_ ?_
    · have h1 := hsup n hn Q hQnat (y k) (hyI k)
      have h2 : Real.exp (C₆ / 2 * Real.log n) = √(Real.exp (C₆ * Real.log n)) := by rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
      rw [h2, ← Real.sqrt_mul (Real.exp_pos _).le]
      exact Real.abs_le_sqrt h1
    · exact cut_far hm hT0 hk hxi (hdist2 k) (sub_ne_zero.2 (hxy k i))
    · exact ((hcrn closed n hn x hx _ hxiI).2.1 i).trans (Real.exp_le_exp.2 (by linarith))
    · rw [← hall]; exact (Real.exp_le_exp.2 (by linarith)).trans (b1 _ (hyI k) (hyx k))
    · exact (b3 _ hxiI).trans (Real.exp_le_exp.2 (by linarith))
    · exact (Real.exp_le_exp.2 (by linarith)).trans (b4 (hyy k))
    · have := hpot k; linarith
  have hM' : ((P - n : ℕ) : ℝ) ≤ r 0 * n := le_trans (by exact_mod_cast Nat.sub_le _ _) hP.le
  refine (sum_split_le y _ (by positivity) (by positivity) hcount hM' hnear hfar).trans ?_
  rw [show 2 * ζ * Real.log n = 2 * (ζ * Real.log n) by ring]
  exact lower_combine (Real.sqrt_nonneg _) (by positivity) (by positivity)

end

end ExponentialWindow
