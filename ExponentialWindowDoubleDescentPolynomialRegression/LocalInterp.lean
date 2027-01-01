/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.LocalVariance
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Lemma 5, both bounds

The setting is that of `LocalVariance.lean`. The upper bound constructs a polynomial that nearly interpolates the unit vector at `x_{i_n}`, with an error
at the nodes that is small in the mean square. The lower bound tests the exact interpolant against the same
kernels, multiplied by a power of `1 - y²`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-- The quotient of the weight and the arcsine density. -/
def wq (α β : ℝ) (y : ℝ) : ℝ := jacobi α β y / arcsine y

theorem continuousOn_arcsine : ContinuousOn arcsine (Set.Ioo (-1) 1) := by
  refine ContinuousOn.div continuousOn_const (by fun_prop) fun y hy => ?_
  have : 0 < √(1 - y ^ 2) := Real.sqrt_pos.2 (by nlinarith [hy.1, hy.2])
  have := Real.pi_pos
  positivity

theorem continuousOn_jacobi (α β : ℝ) : ContinuousOn (jacobi α β) (Set.Ioo (-1) 1) :=
  (continuousOn_jac α β).div_const _

theorem exists_wq_bound {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) :
    ContinuousOn (wq α β) (Set.Ioo (-1) 1) ∧ (∀ y ∈ Set.Ioo (-1 : ℝ) 1, 0 < wq α β y) ∧
      (∀ y ∈ Set.Ioo (-1 : ℝ) 1, wq α β y * arcsine y = jacobi α β y) ∧
      ∃ G : ℝ, ∀ y ∈ Set.Ioo (-1 : ℝ) 1, |wq α β y| ≤ G := by
  have h0 : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, 0 < wq α β y := fun y hy =>
    div_pos (jacobi_pos hα hβ hy) (arcsine_pos hy)
  obtain ⟨C, hC, h⟩ := jacobi_le hα hβ
  refine ⟨(continuousOn_jacobi α β).div continuousOn_arcsine fun y hy => (arcsine_pos hy).ne', h0,
    fun y hy => div_mul_cancel₀ _ (arcsine_pos hy).ne', C, fun y hy => ?_⟩
  rw [abs_of_pos (h0 y hy), wq, div_le_iff₀ (arcsine_pos hy)]
  exact h y hy

/-- The weight `(1 - y²)^{2s} η/w` is bounded for a suitable `s`. -/
theorem exists_dual_weight {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) : ∃ (s : ℕ) (G : ℝ),
    ∀ y ∈ Set.Ioo (-1 : ℝ) 1, |((1 - y ^ 2) ^ s) ^ 2 / wq α β y| ≤ G := by
  obtain ⟨c, hc, h⟩ := jacobi_ge hα hβ
  set M := max 0 (max α β) with hM
  have hM0 : 0 ≤ M := le_max_left _ _
  have hpi := Real.pi_pos
  refine ⟨⌈M⌉₊ + 1, 1 / (Real.pi * c), fun y hy => ?_⟩
  have hw := jacobi_pos hα hβ hy
  have hη := arcsine_pos hy
  have ht : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have ht1 : 1 - y ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
  set t := 1 - y ^ 2 with htdef
  have h1 : 0 < wq α β y := div_pos hw hη
  rw [abs_of_nonneg (by positivity), div_le_iff₀ h1, wq, arcsine, ← htdef]
  have h2 := h y hy
  rw [← htdef] at h2
  have h3 : (t ^ (⌈M⌉₊ + 1)) ^ 2 ≤ t ^ M * √t := by
    have e1 : (t ^ (⌈M⌉₊ + 1)) ^ 2 = t ^ ((2 * ((⌈M⌉₊ : ℝ) + 1)) : ℝ) := by
      rw [← pow_mul, ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    rw [e1, Real.sqrt_eq_rpow, ← Real.rpow_add ht]
    refine Real.rpow_le_rpow_of_exponent_ge ht ht1 ?_
    have := Nat.le_ceil M
    linarith
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  calc (t ^ (⌈M⌉₊ + 1)) ^ 2 ≤ t ^ M * √t := h3
    _ = 1 / (Real.pi * c) * (c * t ^ M / (1 / (Real.pi * √t))) := by field_simp
    _ ≤ _ := by gcongr

section

variable {r : ℝ → ℝ} (hr : IsDesign r) {closed : Bool} {x : ∀ n : ℕ, Fin n → ℝ}
  (hx : ∀ n, 2 ≤ n → IsNodes r closed n (x n)) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (-1 : ℝ) 1) {i : ℕ → ℕ}
  (hi : Tendsto (fun n => level closed n (i n)) atTop (𝓝 (cdf r x₀))) {p : ℕ → ℕ} {γ : ℝ}
  (hp : Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 γ)) (hp1 : ∀ᶠ n in atTop, 1 ≤ p n)

include hr hx hx₀ hi hp hp1

/-- The values at the nodes far from `x_{i_n}`. -/
theorem exists_tail (J : Finset ℤ) (u : ℤ → ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ F₀ : Finset ℤ, J ⊆ F₀ ∧
    ∀ᶠ n : ℕ in atTop, ∀ T : Finset ℤ, Disjoint T F₀ → (∀ k ∈ T, 0 ≤ (i n : ℤ) + k ∧
      (i n : ℤ) + k < n) →
        ∑ k ∈ T, ((ckAt x i p J u n).eval (atZ (x n) (i n + k)) / n) ^ 2 ≤ ε := by
  classical
  have hpi := Real.pi_pos
  have hM : 0 < ratioMax r := by linarith [hr.one_le_ratioMax]
  set A := ∑ j ∈ J, (|u j| * ratioMax r) ^ 2 with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : Summable fun k : ℤ => A * ∑ j ∈ J, 1 / ((k - j : ℤ) : ℝ) ^ 2 := by
    refine Summable.mul_left _ (summable_sum fun j _ => ?_)
    exact (Real.summable_one_div_int_pow.2 one_lt_two).comp_injective (sub_left_injective (b := j))
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 hs ε hε
  refine ⟨s ∪ J, Finset.subset_union_right, ?_⟩
  filter_upwards [(Finset.eventually_all J).2 fun j _ => eventually_index hr hx₀ hi j, hp1,
    eventually_ge_atTop 2] with n h1 h2 hn T hT hTn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h3 := hs T (Finset.disjoint_of_subset_right Finset.subset_union_left hT)
  refine le_trans (Finset.sum_le_sum fun k hk => ?_) ((Real.le_norm_self _).trans h3.le)
  have hkJ : ∀ j ∈ J, k ≠ j := fun j hj h => by
    refine Finset.disjoint_left.1 hT hk (Finset.mem_union_right _ ?_)
    rwa [h]
  have hX := hx n hn
  have h4 : |(ckAt x i p J u n).eval (atZ (x n) (i n + k)) / n| ≤
      ∑ j ∈ J, |u j| * ratioMax r * (1 / |((k - j : ℤ) : ℝ)|) := by
    rw [ckAt, eval_ckSum, Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [atZ_of _ (hTn k hk).1 (hTn k hk).2, atZ_of _ (h1 j hj).1 (h1 j hj).2]
    set a : Fin n := ⟨((i n : ℤ) + j).toNat, by have := h1 j hj; omega⟩ with ha
    set b : Fin n := ⟨((i n : ℤ) + k).toNat, by have := hTn k hk; omega⟩ with hb
    have hab : |((b : ℕ) : ℝ) - (a : ℕ)| = |((k - j : ℤ) : ℝ)| := by
      have e1 : (((b : ℕ) : ℤ) : ℝ) = (((i n : ℤ) + k : ℤ) : ℝ) := by
        congr 1
        exact Int.toNat_of_nonneg (hTn k hk).1
      have e2 : (((a : ℕ) : ℤ) : ℝ) = (((i n : ℤ) + j : ℤ) : ℝ) := by
        congr 1
        exact Int.toNat_of_nonneg (h1 j hj).1
      rw [Int.cast_natCast] at e1 e2
      rw [e1, e2]
      congr 1
      push_cast
      ring
    have hkj : 0 < |((k - j : ℤ) : ℝ)| := by
      rw [abs_pos]
      exact_mod_cast sub_ne_zero.2 (hkJ j hj)
    have h5 := abs_angle_gap hr hn hX a b
    rw [hab] at h5
    have h6 : 0 < |Real.arccos (x n a) - Real.arccos (x n b)| := lt_of_lt_of_le (by positivity) h5
    have h7 := abs_eval_ck_le h2 (θ := Real.arccos (x n a)) (θ' := Real.arccos (x n b))
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      (sub_ne_zero.1 (abs_pos.1 h6))
    rw [Real.cos_arccos (hX b).1.1 (hX b).1.2] at h7
    rw [abs_div, abs_mul, abs_of_pos hn0, div_le_iff₀ hn0]
    calc |u j| * |(ck (p n) (Real.arccos (x n a))).eval (x n b)| ≤ |u j| *
          (Real.pi / (Real.pi * |((k - j : ℤ) : ℝ)| / (n * ratioMax r))) := by
          refine mul_le_mul_of_nonneg_left (h7.trans ?_) (abs_nonneg _)
          exact div_le_div_of_nonneg_left hpi.le (by positivity) h5
      _ = _ := by field_simp
  calc _ = |(ckAt x i p J u n).eval (atZ (x n) (i n + k)) / n| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ j ∈ J, |u j| * ratioMax r * (1 / |((k - j : ℤ) : ℝ)|)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h4 2
    _ ≤ A * ∑ j ∈ J, (1 / |((k - j : ℤ) : ℝ)|) ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [div_pow, sq_abs, one_pow]

/-- Lemma 5 (ii), the approximate interpolant. -/
theorem exists_local_interp {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) (hγ : r x₀ ≤ γ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∃ q : ℝ[X], q.degree < p n ∧
      n * normSq (jacobi α β) q ≤ jacobi α β x₀ / rho r x₀ * invInterp (γ / r x₀) + ε ∧
      ∑ l : Fin n, (q.eval (x n l) - if (l : ℕ) = i n then 1 else 0) ^ 2 ≤ ε := by
  classical
  have hr0 := hr.pos x₀ hx₀
  have hη0 := arcsine_pos hx₀
  have hw0 := jacobi_pos hα hβ hx₀
  have hm : 1 ≤ γ / r x₀ := (one_le_div hr0).2 hγ
  set m := γ / r x₀ with hmdef
  obtain ⟨hgc, hg0, hgη, G, hG⟩ := exists_wq_bound hα hβ
  set W := jacobi α β x₀ / rho r x₀ with hW
  have hW0 : 0 < W := div_pos hw0 (hr.rho_pos hx₀)
  set ε₁ := min (ε / 8) ((ε / (2 * (W + 1))) ^ 2) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min (by positivity) (by positivity)
  obtain ⟨J, -, hJ1, hJ2⟩ := exists_symbol hm hε₁0
  set u : ℤ → ℝ := fun j => ug m j / r x₀ with hu
  set S := ∑ k ∈ J, ∑ j ∈ J, ug m k * ug m j * tz m (j - k) with hS
  have hSle : S ≤ invInterp m + ε / (2 * (W + 1)) := by
    have h1 : √ε₁ ≤ ε / (2 * (W + 1)) := by
      rw [Real.sqrt_le_left (by positivity)]
      exact min_le_right _ _
    linarith [(abs_le.1 hJ2).2]
  -- the values near the node
  have hval := fun k => tendsto_eval_ckAt hr hx hx₀ hi hp hp1 J u k
  have hsum : ∀ k, ∑ j ∈ J, u j * (r x₀ * tz m (j - k)) = ∑ j ∈ J, ug m j * tz m (j - k) := fun k =>
    Finset.sum_congr rfl fun j _ => by rw [hu]; field_simp
  obtain ⟨F₀, hJF, htail⟩ := exists_tail hr hx hx₀ hi hp hp1 J u (ε := ε / 8) (by positivity)
  set F := insert 0 F₀ with hF
  have hnear := tendsto_finsetSum F fun k _ =>
    ((hval k).sub_const (if k = 0 then (1 : ℝ) else 0)).pow 2
  rw [Finset.sum_congr rfl fun k _ => by rw [hsum k]] at hnear
  have hnear2 : ∑ k ∈ F, (∑ j ∈ J, ug m j * tz m (j - k) - if k = 0 then (1 : ℝ) else 0) ^ 2 < ε / 4 :=
    (hJ1 F).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  -- the norm
  have hnorm := tendsto_norm_weight hr hx hx₀ hi hp hp1 J u hgc hG
  have hlim : wq α β x₀ * (r x₀ * ∑ k ∈ J, ∑ j ∈ J, u k * u j * tz m (j - k)) < W * invInterp m + ε := by
    have e1 : ∑ k ∈ J, ∑ j ∈ J, u k * u j * tz m (j - k) = S / r x₀ ^ 2 := by
      rw [hS, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by rw [hu]; ring
    have e2 : wq α β x₀ * (r x₀ * (S / r x₀ ^ 2)) = W * S := by
      rw [wq, hW, rho]
      field_simp
    rw [e1, e2]
    have h1 := mul_le_mul_of_nonneg_left hSle hW0.le
    have h2 : W * (ε / (2 * (W + 1))) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  filter_upwards [hnear.eventually_lt_const hnear2, htail, hnorm.eventually_lt_const hlim,
    eventually_index hr hx₀ hi 0, eventually_ge_atTop 2] with n h1 h2 h3 h4 hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hev : ∀ y, ((1 / (n : ℝ)) • ckAt x i p J u n).eval y = (ckAt x i p J u n).eval y / n := fun y => by
    rw [eval_smul, smul_eq_mul]; ring
  refine ⟨(1 / (n : ℝ)) • ckAt x i p J u n, ?_, ?_, ?_⟩
  · exact (degree_smul_le _ _).trans_lt (degree_ckSum_lt _ _ _ _)
  · refine le_trans (le_of_eq ?_) h3.le
    rw [normSq, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr_uIoo fun y hy => ?_
    rw [Set.uIoo_of_le (by norm_num)] at hy
    change (n : ℝ) * (((1 / (n : ℝ)) • ckAt x i p J u n).eval y ^ 2 * jacobi α β y) =
      (ckAt x i p J u n).eval y ^ 2 * (wq α β y * arcsine y) / n
    rw [hev, hgη y hy]
    field_simp
  · set H : ℤ → ℝ := fun k => ((ckAt x i p J u n).eval (atZ (x n) (i n + k)) / n -
      if k = 0 then (1 : ℝ) else 0) ^ 2 with hH
    set κ : Fin n → ℤ := fun l => ((l : ℕ) : ℤ) - i n with hκ
    have hκi : Function.Injective κ := fun a b hab => by
      simp only [hκ] at hab
      exact Fin.ext (by omega)
    have e1 : ∀ l : Fin n, (((1 / (n : ℝ)) • ckAt x i p J u n).eval (x n l) -
        if (l : ℕ) = i n then 1 else 0) ^ 2 = H (κ l) := fun l => by
      rw [hev, hH]
      simp only [hκ]
      rw [add_sub_cancel, atZ_coe]
      congr 2
      by_cases h : (l : ℕ) = i n
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
    rw [Finset.sum_congr rfl fun l _ => e1 l,
      ← Finset.sum_image (f := H) (s := Finset.univ) (g := κ) hκi.injOn]
    set T := Finset.univ.image κ with hT
    rw [← Finset.sum_inter_add_sum_sdiff T F]
    have h5 : ∑ k ∈ T ∩ F, H k ≤ ∑ k ∈ F, H k :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun k _ _ => sq_nonneg _
    have h6 : ∑ k ∈ T \ F, H k ≤ ε / 8 := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_)) (h2 (T \ F) ?_ ?_)
      · have : k ≠ 0 := fun h => (Finset.mem_sdiff.1 hk).2 (by rw [h]; exact Finset.mem_insert_self _ _)
        rw [hH]
        simp only
        rw [ite_eq_right this, sub_zero]
      · exact Finset.disjoint_of_subset_right (Finset.subset_insert _ _) Finset.sdiff_disjoint
      · intro k hk
        obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hk).1
        have := l.2
        simp only [hκ]
        omega
    linarith

/-- Lemma 5 (i). -/
theorem local_lower {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) {φ : ℕ → ℝ[X]}
    (hφ : IsOrthonormal (jacobi α β) φ) (hnp : ∀ᶠ n in atTop, n ≤ p n) (hγ : r x₀ ≤ γ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ h : i n < n,
      jacobi α β x₀ / rho r x₀ * invInterp (γ / r x₀) - ε ≤
        n * normSq (jacobi α β) (fit φ (x n) (p n) (Pi.single ⟨i n, h⟩ 1)) := by
  classical
  have hr0 := hr.pos x₀ hx₀
  have hη0 := arcsine_pos hx₀
  have hw0 := jacobi_pos hα hβ hx₀
  have hwt := isWeight_jacobi hα hβ
  have hm : 1 ≤ γ / r x₀ := (one_le_div hr0).2 hγ
  set m := γ / r x₀ with hmdef
  have hv0 : 0 < invInterp m := by
    obtain ⟨h0, h1, h2⟩ := fl_facts hm
    rw [invInterp_natFloor hm]
    have : 0 < 1 - (m - ⌊m⌋₊) := by linarith
    positivity
  obtain ⟨hgc, hg0, hgη, -⟩ := exists_wq_bound hα hβ
  obtain ⟨s, G, hG⟩ := exists_dual_weight hα hβ
  set W := jacobi α β x₀ / rho r x₀ with hW
  have hW0 : 0 < W := div_pos hw0 (hr.rho_pos hx₀)
  set v := invInterp m with hv
  set ε₁ := (min (v / 2) (ε / (2 * (W + 1)))) ^ 2 with hε₁
  have hmin : 0 < min (v / 2) (ε / (2 * (W + 1))) := lt_min (by positivity) (by positivity)
  obtain ⟨J, h0J, -, hJ2⟩ := exists_symbol hm (pow_pos hmin 2 : 0 < ε₁)
  rw [Real.sqrt_sq hmin.le] at hJ2
  set S := ∑ k ∈ J, ∑ j ∈ J, ug m k * ug m j * tz m (j - k) with hS
  have hS1 : v / 2 ≤ S := by
    linarith [(abs_le.1 hJ2).1, min_le_left (v / 2) (ε / (2 * (W + 1)))]
  have hS2 : S ≤ v + ε / (2 * (W + 1)) := by
    linarith [(abs_le.1 hJ2).2, min_le_right (v / 2) (ε / (2 * (W + 1)))]
  have hS0 : 0 < S := by linarith
  set D : ℝ[X] := (1 - X ^ 2) ^ s with hD
  have hDe : ∀ y, D.eval y = (1 - y ^ 2) ^ s := fun y => by simp [hD]
  have hDd : D.natDegree ≤ 2 * s := by
    have : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree
    exact natDegree_pow_le.trans (by nlinarith)
  set g : ℝ → ℝ := fun y => ((1 - y ^ 2) ^ s) ^ 2 / wq α β y with hg
  have hgcont : ContinuousOn g (Set.Ioo (-1) 1) :=
    ContinuousOn.div (by fun_prop) hgc fun y hy => (hg0 y hy).ne'
  -- the degrees
  set p' : ℕ → ℕ := fun n => p n + 2 * s with hp'def
  have hp' : Tendsto (fun n : ℕ => (p' n : ℝ) / n) atTop (𝓝 γ) := by
    have h1 := hp.add ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * (s : ℝ)))
    rw [mul_zero, add_zero] at h1
    refine h1.congr fun n => ?_
    simp only [hp'def]
    push_cast
    ring
  have hp1' : ∀ᶠ n in atTop, 1 ≤ p' n := hp1.mono fun n h => by simp only [hp'def]; omega
  have hnorm := tendsto_norm_weight hr hx hx₀ hi hp' hp1' J (ug m) hgcont hG
  have hD0 : 0 < (1 - x₀ ^ 2) ^ s := pow_pos (by nlinarith [hx₀.1, hx₀.2]) _
  have hgx0 : 0 < g x₀ := div_pos (pow_pos hD0 2) (hg0 x₀ hx₀)
  have hD1 : Tendsto (fun n => (v * D.eval (atZ (x n) (i n + 0))) ^ 2) atTop
      (𝓝 ((v * (1 - x₀ ^ 2) ^ s) ^ 2)) := by
    have := (D.continuous.tendsto x₀).comp (tendsto_atZ hr hx hx₀ hi 0)
    rw [hDe] at this
    exact (this.const_mul v).pow 2
  have hquot := hD1.div hnorm (by positivity)
  have hlim : W * v - ε < (v * (1 - x₀ ^ 2) ^ s) ^ 2 / (g x₀ * (r x₀ * S)) := by
    have e1 : (v * (1 - x₀ ^ 2) ^ s) ^ 2 / (g x₀ * (r x₀ * S)) = W * (v ^ 2 / S) := by
      have := hg0 x₀ hx₀
      rw [hg, hW, rho]
      simp only [wq]
      field_simp
    rw [e1]
    have h1 : v - ε / (2 * (W + 1)) ≤ v ^ 2 / S := by
      rw [le_div_iff₀ hS0]
      set e := ε / (2 * (W + 1)) with he
      have he0 : 0 < e := by positivity
      rcases le_total v e with h | h
      · nlinarith [mul_nonneg (sub_nonneg.2 h) hS0.le, sq_nonneg v]
      · calc (v - e) * S ≤ (v - e) * (v + e) := mul_le_mul_of_nonneg_left hS2 (by linarith)
          _ ≤ _ := by nlinarith [sq_nonneg e]
    have h2 := mul_le_mul_of_nonneg_left h1 hW0.le
    have h3 : W * (ε / (2 * (W + 1))) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  filter_upwards [hquot.eventually_const_lt hlim, hnp, hnorm.eventually_const_lt (by positivity :
    0 < g x₀ * (r x₀ * S)), (Finset.eventually_all J).2 fun j _ => eventually_index hr hx₀ hi j,
    (Finset.eventually_all J).2 fun j _ => cdf_atZ hr hx hx₀ hi j, eventually_ge_atTop 2]
    with n h1 h2 h3 h4 h4' hn h
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hinj := ((hx n hn).strictMono hr hn).injective
  set Q := fit φ (x n) (p n) (Pi.single ⟨i n, h⟩ 1) with hQ
  set K := ckAt x i p' J (ug m) n with hK
  have hQd : Q.degree < p n := degree_fit_lt hφ _ _ _
  have hDQ : (D * Q).degree < p' n := by
    rcases eq_or_ne Q 0 with h0 | h0
    · rw [h0, mul_zero, degree_zero]
      exact WithBot.bot_lt_coe _
    · have h5 := (natDegree_lt_iff_degree_lt h0).2 hQd
      refine lt_of_le_of_lt degree_le_natDegree ?_
      have : (D * Q).natDegree < p' n := by
        refine natDegree_mul_le.trans_lt ?_
        simp only [hp'def]
        omega
      exact_mod_cast this
  have hform : form arcsine isWeight_arcsine K (D * Q) = v * D.eval (atZ (x n) (i n + 0)) := by
    rw [hK, ckAt, form_ckSum _ _ _ hDQ, Finset.sum_eq_single 0]
    · rw [Real.cos_arccos (h4' 0 h0J).1.1 (h4' 0 h0J).1.2, eval_mul]
      have : Q.eval (atZ (x n) (i n + 0)) = 1 := by
        rw [add_zero, show ((i n : ℕ) : ℤ) = (((⟨i n, h⟩ : Fin n) : ℕ) : ℤ) from rfl, atZ_coe, hQ,
          eval_fit hwt hφ hinj h2, Pi.single_eq_same]
      rw [this, mul_one, ug, ite_eq_left rfl]
    · intro j hj hj0
      rw [Real.cos_arccos (h4' j hj).1.1 (h4' j hj).1.2, eval_mul]
      have : Q.eval (atZ (x n) (i n + j)) = 0 := by
        rw [atZ_of _ (h4 j hj).1 (h4 j hj).2, hQ, eval_fit hwt hφ hinj h2, Pi.single_eq_of_ne]
        intro h5
        have h6 := congrArg Fin.val h5
        have := h4 j hj
        simp only at h6
        omega
      rw [this, mul_zero, mul_zero]
    · exact fun h => absurd h0J h
  -- the Cauchy-Schwarz inequality
  have hCS := sq_integral_le (f := fun y => Q.eval y) (g := fun y => K.eval y) (a := jacobi α β)
    (b := fun y => g y * arcsine y) (c := fun y => D.eval y * arcsine y)
    (hwt.integrable.continuousOn_mul (Q.continuous.pow 2).continuousOn)
    (by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
      have h5 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1
        (intervalIntegrable_arcsine.continuousOn_mul (K.continuous.pow 2).continuousOn)
      refine (h5.bdd_mul (c := G) (hgcont.aestronglyMeasurable measurableSet_Ioo) ?_).congr
        (Eventually.of_forall fun y => ?_)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy using hG y hy
      · change g y * (K.eval y ^ 2 * arcsine y) = K.eval y ^ 2 * (g y * arcsine y)
        ring)
    (by
      have h5 := intervalIntegrable_eval_mul isWeight_arcsine (Q * K * D)
      refine h5.congr fun y _ => ?_
      simp only [eval_mul]
      ring)
    fun y hy => by
      have b1 := jacobi_pos hα hβ hy
      have b2 := arcsine_pos hy
      have b3 := hg0 y hy
      refine ⟨b1, mul_nonneg (div_nonneg (sq_nonneg _) b3.le) b2.le, le_of_eq ?_⟩
      rw [hDe, hg]
      simp only [wq]
      field_simp
  have e1 : ∫ y in (-1 : ℝ)..1, Q.eval y * K.eval y * (D.eval y * arcsine y) =
      v * D.eval (atZ (x n) (i n + 0)) := by
    rw [← hform, form_apply]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [eval_mul]
    ring
  rw [e1] at hCS
  change _ ≤ normSq (jacobi α β) Q * _ at hCS
  set B := ∫ y in (-1 : ℝ)..1, K.eval y ^ 2 * (g y * arcsine y) with hB
  change _ < _ / (B / n) at h1
  refine h1.le.trans ?_
  have hB0 : 0 < B / n := h3
  rw [div_le_iff₀ hB0]
  calc _ ≤ _ := hCS
    _ = _ := by field_simp

end

end ExponentialWindow
