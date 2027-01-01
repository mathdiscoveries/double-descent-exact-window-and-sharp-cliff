/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.QuantileCells
public import ExponentialWindowDoubleDescentPolynomialRegression.GoodPoint
public import ExponentialWindowDoubleDescentPolynomialRegression.NodeSum
public import ExponentialWindowDoubleDescentPolynomialRegression.CentralZeros

/-!
# The zeros for the lower bound

For small `T`, `δ` and `η`, with the conditions of `exists_good_zeros`, one zero `y_k` is chosen in each interval `[u_k, v_k]` of `exists_quantiles`. All zeros keep the distance `n^{-k₀}` from the nodes
and from each other. The zeros in `[-T, T]` keep the distance `η` from the nodes and the distance `δ` from the other zeros, and there
a given continuous nonnegative function is at most `2/δ` times its integral over `[-2T, 2T]`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

variable {r : ℝ → ℝ} {q κ : ℝ} (hr : IsDesign r) (hp : IsPeaked r) (hq : 0 < q) (hk : HasPowerPeak r q κ)

include hr in
/-- A good point in an interval that meets `[-T, T]`. -/
theorem near_point {m₀ M₁ ω δω : ℝ} (H : CenterBounds r m₀ M₁ ω δω) {closed : Bool} {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : IsNodes r closed n x)
    {u v z T δ η : ℝ} (hz : z ∈ Set.Icc u v) (hzT : |z| ≤ T) (hδ : 0 < δ) (hδv : δ ≤ v - u) (hδT : δ ≤ T) (hT : T ≤ 1 / 8) (hη : 0 < η) (hη1 : η ≤ 1 / 8)
    (hηc : 4 * η * (M₁ * n * (δ + 2 * η) + 4) ≤ δ) {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ y, 0 ≤ f y) :
    ∃ y ∈ Set.Icc u v, (∀ i, η ≤ |y - x i|) ∧ f y ≤ 2 / δ * ∫ t in Set.Icc (-(2 * T)) (2 * T), f t := by
  obtain ⟨z1, z2⟩ := abs_le.1 hzT
  obtain ⟨u', h1, h2, h3, h4⟩ : ∃ u', u ≤ u' ∧ u' + δ ≤ v ∧ z - δ ≤ u' ∧ u' ≤ z := by
    refine ⟨max u (z - δ), le_max_left _ _, ?_, le_max_right _ _, max_le hz.1 (by linarith)⟩
    rcases max_cases u (z - δ) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · linarith
    · linarith [hz.2]
  have hd := (hx.disc hr hn).interval (fun i _ => (hx i).1) hr.intervalIntegrable_rho (show u' - η < u' + δ + η by linarith)
  have e2 : Set.Ioo (-1 : ℝ) 1 ∩ Set.Ioo (u' - η) (u' + δ + η) = Set.Ioo (u' - η) (u' + δ + η) :=
    Set.inter_eq_right.2 fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have h5 := (H.cdf_bounds hr (a := u' - η) (b := u' + δ + η) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)).2
  rw [hr.cdf_sub ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo] at h5
  rw [e2] at hd
  have h6 := (abs_le.1 hd).2
  have h7 : (n : ℝ) * ∫ y in Set.Ioo (u' - η) (u' + δ + η), rho r y ≤ n * (M₁ * (u' + δ + η - (u' - η))) := by gcongr
  have h8 : ((Finset.univ.filter fun i => x i ∈ Set.Ioo (u' - η) (u' + δ + η)).card : ℝ) ≤ M₁ * n * (δ + 2 * η) + 4 := by
    have : n * (M₁ * (u' + δ + η - (u' - η))) = M₁ * n * (δ + 2 * η) := by ring
    linarith
  obtain ⟨y, hy, hy1, hy2⟩ := exists_good_point x (show u' < u' + δ by linarith) hη.le (s := Finset.univ.filter fun i => x i ∈ Set.Ioo (u' - η) (u' + δ + η))
    (fun i hi y hy => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ioo, not_and_or, not_lt] at hi
      rcases hi with h | h
      · exact le_trans (by linarith [hy.1]) (le_abs_self _)
      · exact le_trans (by linarith [hy.2]) (neg_le_abs _))
    (by
      have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 4 * η by linarith)
      linarith) hf hf0
  refine ⟨y, ⟨h1.trans hy.1, hy.2.trans h2⟩, hy1, hy2.trans ?_⟩
  rw [show u' + δ - u' = δ by ring]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hf.continuousOn.integrableOn_Icc (Eventually.of_forall hf0)
    (Eventually.of_forall fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)) (by positivity)

include hr hp hq hk

/-- The mass of the excess density in an interval near the centre. -/
theorem exists_local_mass : ∃ S₀ : ℝ, 0 < S₀ ∧
    (∀ γ ∈ Set.Ioo 0 (r 0), ∀ᵐ t ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), |t| ≤ 1 / 4 → excess r γ t ≤ S₀ * |t| ^ q) ∧ ∀ γ ∈ Set.Ioo 0 (r 0), ∀ T : ℝ, 0 < T → T ≤ 1 / 8 → ∀ u v : ℝ, -(2 * T) ≤ u → u ≤ v → v ≤ 2 * T →
    ∫ t in u..v, excess r γ t ≤ S₀ * (2 * T) ^ q * (v - u) := by
  obtain ⟨S₀, hS₀, h⟩ := exists_excess_bound hr hp hq hk
  refine ⟨S₀, hS₀, h, fun γ hγ T hT hT8 u v hu huv hv => ?_⟩
  have hi := (excess_integrable hr hγ.1).mono_set (show Set.uIcc u v ⊆ Set.uIcc (-1) 1 by
    rw [Set.uIcc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]; exact Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  have h1 : ∫ t in u..v, excess r γ t ≤ ∫ _ in u..v, S₀ * (2 * T) ^ q := by
    refine intervalIntegral.integral_mono_ae_restrict huv hi intervalIntegrable_const ?_
    rw [← restrict_Ioo_eq_restrict_Icc]
    have h9 := ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo (show -1 ≤ u by linarith) (show v ≤ 1 by linarith)) le_rfl) (h γ hγ)
    filter_upwards [h9, ae_restrict_mem measurableSet_Ioo] with t a1 a2
    have h6 : |t| ≤ 2 * T := abs_le.2 ⟨by linarith [a2.1], by linarith [a2.2]⟩
    refine (a1 (by linarith)).trans ?_
    have := Real.rpow_le_rpow (abs_nonneg t) h6 hq.le
    gcongr
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith

/-- The points `y_k` for Section 6.5 of the written proof: they follow `h_γ - ρ`, lie where the
potential has its maximum, keep away from the nodes and from each other, and a given function is not
large at those near `0`. -/
theorem exists_good_zeros : ∃ S₀ M₁ : ℝ, 0 < S₀ ∧ 1 ≤ M₁ ∧
    (∀ γ ∈ Set.Ioo 0 (r 0), ∀ᵐ t ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), |t| ≤ 1 / 4 → excess r γ t ≤ S₀ * |t| ^ q) ∧ ∃ k₀ : ℕ, ∀ (closed : Bool) (n : ℕ), 2 ≤ n → ∀ x : Fin n → ℝ, IsNodes r closed n x →
    ∀ P : ℕ, n < P → (P : ℝ) < r 0 * n → ∀ T δ η : ℝ, 0 < δ → δ < T → T ≤ 1 / 8 → 4 * n * δ * (S₀ * (2 * T) ^ q) ≤ 1 → 1 / (n : ℝ) ^ 2 ≤ η → η ≤ 1 / 8 →
    4 * η * (M₁ * n * (δ + 2 * η) + 4) ≤ δ → ∀ f : ℝ → ℝ, Continuous f → (∀ y, 0 ≤ f y) → ∃ y : Fin (P - n) → ℝ, StrictMono y ∧
      (∀ k, y k ∈ Set.Icc (-1 : ℝ) 1) ∧ Disc Finset.univ y n (excess r ((P : ℝ) / n)) 1 ∧
      (∀ k, potential (density r ((P : ℝ) / n)) (y k) = potential (density r ((P : ℝ) / n)) 0 + rate r ((P : ℝ) / n) / 2) ∧
      (∀ k i, 1 / (n : ℝ) ^ k₀ ≤ |y k - x i|) ∧ (∀ k j, j ≠ k → 1 / (n : ℝ) ^ k₀ ≤ |y k - y j|) ∧
      ∀ k, |y k| ≤ T → (∀ i, η ≤ |y k - x i|) ∧ (∀ j, j ≠ k → δ ≤ |y k - y j|) ∧ f (y k) ≤ 2 / δ * ∫ t in Set.Icc (-(2 * T)) (2 * T), f t := by
  obtain ⟨S₀, hS₀, hexc, hloc⟩ := exists_local_mass hr hp hq hk
  obtain ⟨m₀, M₁, H⟩ := exists_centerBounds hr
  obtain ⟨δω, H⟩ := H 1 one_pos
  have hr0 : 1 < r 0 := (hp.lt_one_lt hr).2
  obtain ⟨k, hk'⟩ := exists_le_pow (64 * (2 * r 0) ^ 2)
  refine ⟨S₀, M₁, hS₀, H.one_le, hexc, k + 3, fun closed n hn x hx P hnP hP T δ η hδ hδT hT hsmall hη0 hη1 hηc f hf hf0 => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hη : 0 < η := lt_of_lt_of_le (by positivity) hη0
  have hT0 : 0 < T := hδ.trans hδT
  obtain ⟨u, v, h1, h2, h3⟩ := exists_quantiles hr hp hn hnP hP
  set γ := (P : ℝ) / n with hγ
  have hγ1 : γ ∈ Set.Ioo 0 (r 0) := ⟨by have : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
                                        positivity, (div_lt_iff₀ hn0).2 hP⟩
  have hcirc : IsCirc (ang (excess r γ)) (2 * r 0) := (isCirc_excess hr hγ1.1).mono (by
    rw [hp.ratioMax_eq hr, max_eq_left hγ1.2.le]; linarith)
  -- an interval with a mass of at least `1/4`
  have hlen : ∀ a ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ Set.Icc (-1 : ℝ) 1, a ≤ b → 1 / 4 ≤ (n : ℝ) * ∫ t in a..b, excess r γ t → 4 * n * (1 / (n : ℝ) ^ (k + 3)) ≤ b - a :=
    fun a ha b hb hab h => by
      have h4 := (le_abs_self _).trans (abs_integral_le_sqrt (ang_bound hcirc) ha.1 hab hb.2 (by linarith))
      have h5 : 1 / (4 * n * (2 * r 0)) ≤ √(b - a) := by
        rw [div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left h4 hn0.le
        nlinarith
      have h6 := (Real.le_sqrt' (by positivity)).1 h5
      refine le_trans ?_ h6
      have h7 := hk' n hn
      rw [div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), pow_add]
      calc 4 * (n : ℝ) * (4 * n * (2 * r 0)) ^ 2 = 64 * (2 * r 0) ^ 2 * (n : ℝ) ^ 3 := by ring
        _ ≤ (n : ℝ) ^ k * (n : ℝ) ^ 3 := by gcongr
        _ = _ := by ring
  have hpk : 0 < 1 / (n : ℝ) ^ (k + 3) := by positivity
  have hlow : ∀ a b, -(2 * T) ≤ a → a ≤ b → b ≤ 2 * T → 1 / 4 ≤ (n : ℝ) * ∫ t in a..b, excess r γ t → δ ≤ b - a := fun a b ha hab hb h => by
    by_contra h4
    rw [not_le] at h4
    have h5 := mul_le_mul_of_nonneg_left (hloc γ hγ1 T hT0 hT a b ha hab hb) hn0.le
    have h6 : 0 < S₀ * (2 * T) ^ q := by positivity
    have h7 : n * (S₀ * (2 * T) ^ q * (b - a)) < n * (S₀ * (2 * T) ^ q * δ) := by gcongr
    linarith
  have key : ∀ j, ∃ y ∈ Set.Icc (u j) (v j), (∀ i, 1 / (n : ℝ) ^ (k + 3) ≤ |y - x i|) ∧
      (|y| ≤ T → (∀ i, η ≤ |y - x i|) ∧ f y ≤ 2 / δ * ∫ t in Set.Icc (-(2 * T)) (2 * T), f t) := fun j => by
    obtain ⟨a1, a2, a3, a4⟩ := h1 j
    by_cases hz : ∃ z ∈ Set.Icc (u j) (v j), |z| ≤ T
    · obtain ⟨z, hz, hzT⟩ := hz
      have hl : δ ≤ v j - u j := by
        by_contra h
        rw [not_le] at h
        obtain ⟨z1, z2⟩ := abs_le.1 hzT
        exact absurd (hlow _ _ (by linarith [hz.2]) a3.le (by linarith [hz.1]) a4.symm.le) (not_le.2 h)
      obtain ⟨y, b1, b2, b3⟩ := near_point hr H hn hx hz hzT hδ hl hδT.le hT hη hη1 hηc hf hf0
      refine ⟨y, b1, fun i => le_trans ?_ (b2 i), fun _ => ⟨b2, b3⟩⟩
      exact (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hn1 (by omega))).trans hη0
    · have hl := hlen _ a1 _ a2 a3.le a4.symm.le
      obtain ⟨y, b1, b2, -⟩ := exists_good_point x a3 hpk.le (s := Finset.univ) (fun i hi => absurd (Finset.mem_univ i) hi)
        (by rw [Finset.card_univ, Fintype.card_fin]; linarith) hf hf0
      exact ⟨y, b1, b2, fun h => absurd ⟨y, b1, h⟩ hz⟩
  choose y hy1 hy2 hy3 using key
  obtain ⟨hd, hord⟩ := h3 y hy1
  have hyI : ∀ j, y j ∈ Set.Icc (-1 : ℝ) 1 := fun j => ⟨(h1 j).1.1.trans (hy1 j).1, (hy1 j).2.trans (h1 j).2.1.2⟩
  have hs1 : ∀ i j, i < j → 1 / (n : ℝ) ^ (k + 3) ≤ y j - y i := fun i j hij => by
    obtain ⟨b1, b2⟩ := hord i j hij
    have := hlen _ (hyI i) _ (hyI j) b1.le (by linarith)
    nlinarith
  have hs2 : ∀ i j, i < j → |y i| ≤ T ∨ |y j| ≤ T → δ ≤ y j - y i := fun i j hij h => by
    obtain ⟨b1, b2⟩ := hord i j hij
    by_contra h4
    rw [not_le] at h4
    have h5 : -(2 * T) ≤ y i ∧ y j ≤ 2 * T := by
      rcases h with h | h <;> obtain ⟨z1, z2⟩ := abs_le.1 h <;> constructor <;> linarith
    exact absurd (hlow _ _ h5.1 b1.le h5.2 (by linarith)) (not_le.2 h4)
  refine ⟨y, fun i j hij => (hord i j hij).1, hyI, hd, fun j => h2 j _ (hy1 j), hy2, fun i j hij => ?_, fun i hi => ⟨(hy3 i hi).1, fun j hij => ?_, (hy3 i hi).2⟩⟩
  · rcases lt_or_gt_of_ne hij with h | h
    · exact (hs1 j i h).trans (le_abs_self _)
    · rw [abs_sub_comm]; exact (hs1 i j h).trans (le_abs_self _)
  · rcases lt_or_gt_of_ne hij with h | h
    · exact (hs2 j i h (Or.inr hi)).trans (le_abs_self _)
    · rw [abs_sub_comm]; exact (hs2 i j h (Or.inl hi)).trans (le_abs_self _)

end

end ExponentialWindow
