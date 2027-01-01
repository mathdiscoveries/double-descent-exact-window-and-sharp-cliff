/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.GapFlat
public import ExponentialWindowDoubleDescentPolynomialRegression.NodeFacts

/-!
# Cells of the excess density away from the gap

The zeros `y_k` for the lower bound are taken in the intervals `[u_k, v_k]` on which the counting function `n ∫_{-1}^{y} ν` runs
from `k + 5/8` to `k + 7/8`. In the gap this function is a multiple of `1/2`, so these intervals do not meet the gap. Two of the zeros
have at least `3/4` of this function between them.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

/-- Every level of the counting function is attained. -/
theorem exists_level {h : ℝ → ℝ} (hi : IntervalIntegrable h volume (-1) 1) {M c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ M * ∫ x in (-1 : ℝ)..1, h x) :
    ∃ b ∈ Set.Icc (-1 : ℝ) 1, M * ∫ x in (-1 : ℝ)..b, h x = c := by
  have hcont : ContinuousOn (fun b => M * ∫ x in (-1 : ℝ)..b, h x) (Set.Icc (-1) 1) := by
    refine continuousOn_const.mul ?_
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := h) (a := -1) (b := 1)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).1 hi |> fun h => by rwa [Set.uIcc_of_le (by norm_num)])
    rwa [Set.uIcc_of_le (by norm_num)] at this
  obtain ⟨b, hb, hb'⟩ := intermediate_value_Icc (by norm_num) hcont (show c ∈ _ from by
    rw [intervalIntegral.integral_same, mul_zero]; exact ⟨hc0, hc⟩)
  exact ⟨b, hb, hb'⟩

/-- The integral of a nonnegative function grows with the upper end. -/
theorem integral_mono_end {h : ℝ → ℝ} (hi : IntervalIntegrable h volume (-1) 1) (h0 : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), 0 ≤ h x)
    {y z : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hz : z ∈ Set.Icc (-1 : ℝ) 1) (hyz : y ≤ z) :
    ∫ x in (-1 : ℝ)..y, h x ≤ ∫ x in (-1 : ℝ)..z, h x := by
  have hs : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ v ∈ Set.Icc (-1 : ℝ) 1, IntervalIntegrable h volume u v := fun u hu v hv => hi.mono_set (by
    rw [Set.uIcc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]; exact Set.uIcc_subset_Icc hu hv)
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hs (-1) ⟨le_rfl, by norm_num⟩ _ hy) (hs _ hy _ hz)
  have h2 : 0 ≤ ∫ x in y..z, h x := by
    rw [intervalIntegral.integral_of_le hyz, integral_Ioc_eq_integral_Ioo]
    exact integral_nonneg_of_ae (ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo hy.1 hz.2) le_rfl) h0)
  linarith

variable {r : ℝ → ℝ} (hr : IsDesign r) (hp : IsPeaked r)
include hr hp

/-- Intervals of equal `(h_γ - ρ)`-mass on which the potential has its maximum. Section 6.5 of the
written proof is replaced by an interpolation at one point from each interval. -/
theorem exists_quantiles {n P : ℕ} (hn : 2 ≤ n) (hnP : n < P) (hP : (P : ℝ) < r 0 * n) : ∃ u v : Fin (P - n) → ℝ,
    (∀ k, u k ∈ Set.Icc (-1 : ℝ) 1 ∧ v k ∈ Set.Icc (-1 : ℝ) 1 ∧ u k < v k ∧ (n : ℝ) * ∫ t in u k..v k, excess r ((P : ℝ) / n) t = 1 / 4) ∧
      (∀ k, ∀ y ∈ Set.Icc (u k) (v k), potential (density r ((P : ℝ) / n)) y = potential (density r ((P : ℝ) / n)) 0 + rate r ((P : ℝ) / n) / 2) ∧
      ∀ y : Fin (P - n) → ℝ, (∀ k, y k ∈ Set.Icc (u k) (v k)) → Disc Finset.univ y n (excess r ((P : ℝ) / n)) 1 ∧
        ∀ j k, j < k → y j < y k ∧ 3 / 4 ≤ (n : ℝ) * ∫ t in y j..y k, excess r ((P : ℝ) / n) t := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set γ := (P : ℝ) / n with hγ
  have hγ1 : γ ∈ Set.Ioo 1 (r 0) := ⟨(one_lt_div hn0).2 (by exact_mod_cast hnP), (div_lt_iff₀ hn0).2 hP⟩
  have hγ0 : 0 < γ := by linarith [hγ1.1]
  have hi := excess_integrable hr hγ0
  have h0 := excess_nonneg hr hγ1.1.le
  have hm : (n : ℝ) * ∫ x in (-1 : ℝ)..1, excess r γ x = ((P - n : ℕ) : ℝ) := by
    rw [integral_excess hr hγ0, Nat.cast_sub hnP.le, hγ]; field_simp
  have hs : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ v ∈ Set.Icc (-1 : ℝ) 1, IntervalIntegrable (excess r γ) volume u v := fun u hu v hv => hi.mono_set (by
    rw [Set.uIcc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]; exact Set.uIcc_subset_Icc hu hv)
  have hadd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ v ∈ Set.Icc (-1 : ℝ) 1, (n : ℝ) * ∫ x in u..v, excess r γ x =
      n * (∫ x in (-1 : ℝ)..v, excess r γ x) - n * ∫ x in (-1 : ℝ)..u, excess r γ x := fun u hu v hv => by
    have := intervalIntegral.integral_add_adjacent_intervals (hs (-1) ⟨le_rfl, by norm_num⟩ _ hu) (hs _ hu _ hv)
    rw [← this]; ring
  have hmono : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ v ∈ Set.Icc (-1 : ℝ) 1, u ≤ v → (n : ℝ) * ∫ x in (-1 : ℝ)..u, excess r γ x ≤ n * ∫ x in (-1 : ℝ)..v, excess r γ x :=
    fun u hu v hv huv => mul_le_mul_of_nonneg_left (integral_mono_end hi h0 hu hv huv) hn0.le
  have hlt : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ v ∈ Set.Icc (-1 : ℝ) 1, (n : ℝ) * ∫ x in (-1 : ℝ)..u, excess r γ x < n * ∫ x in (-1 : ℝ)..v, excess r γ x → u < v :=
    fun u hu v hv h => by
      by_contra h1
      exact absurd (hmono v hv u hu (not_lt.1 h1)) (not_le.2 h)
  have hkm : ∀ k : Fin (P - n), ((k : ℕ) : ℝ) + 1 ≤ ((P - n : ℕ) : ℝ) := fun k => by exact_mod_cast k.2
  have e1 : ∀ k : Fin (P - n), ∃ b ∈ Set.Icc (-1 : ℝ) 1, (n : ℝ) * ∫ x in (-1 : ℝ)..b, excess r γ x = k + 5 / 8 := fun k =>
    exists_level hi (by positivity) (by rw [hm]; linarith [hkm k])
  have e2 : ∀ k : Fin (P - n), ∃ b ∈ Set.Icc (-1 : ℝ) 1, (n : ℝ) * ∫ x in (-1 : ℝ)..b, excess r γ x = k + 7 / 8 := fun k =>
    exists_level hi (by positivity) (by rw [hm]; linarith [hkm k])
  choose u hu1 hu2 using e1
  choose v hv1 hv2 using e2
  obtain ⟨b, hb, hb1, hb2⟩ := exists_excess_gap hr hp hγ1
  have huI : ∀ k, ∀ y ∈ Set.Icc (u k) (v k), y ∈ Set.Icc (-1 : ℝ) 1 := fun k y hy => ⟨(hu1 k).1.trans hy.1, hy.2.trans (hv1 k).2⟩
  have hlev : ∀ k, ∀ y ∈ Set.Icc (u k) (v k), (k : ℝ) + 5 / 8 ≤ n * ∫ x in (-1 : ℝ)..y, excess r γ x ∧ (n : ℝ) * ∫ x in (-1 : ℝ)..y, excess r γ x ≤ k + 7 / 8 :=
    fun k y hy => ⟨(hu2 k).symm.le.trans (hmono _ (hu1 k) _ (huI k y hy) hy.1), (hmono _ (huI k y hy) _ (hv1 k) hy.2).trans (hv2 k).le⟩
  refine ⟨u, v, fun k => ⟨hu1 k, hv1 k, hlt _ (hu1 k) _ (hv1 k) (by rw [hu2, hv2]; linarith), ?_⟩, fun k y hy => hb1 y (huI k y hy) ?_, fun y hy => ⟨?_, fun j k hjk => ?_⟩⟩
  · rw [hadd _ (hu1 k) _ (hv1 k), hu2, hv2]; ring
  · by_contra h
    have h1 := hb2 y (not_le.1 h)
    obtain ⟨h2, h3⟩ := hlev k y hy
    have h4 : (n : ℝ) * ((γ - 1) / 2) = ((P - n : ℕ) : ℝ) / 2 := by
      rw [Nat.cast_sub hnP.le, hγ]; field_simp
    rw [h1, h4] at h2 h3
    have h5 : 2 * (k : ℕ) + 1 < P - n := by
      have : ((2 * (k : ℕ) + 1 : ℕ) : ℝ) < ((P - n : ℕ) : ℝ) := by push_cast at h2 ⊢; linarith
      exact_mod_cast this
    have h6 : P - n < 2 * (k : ℕ) + 2 := by
      have : ((P - n : ℕ) : ℝ) < ((2 * (k : ℕ) + 2 : ℕ) : ℝ) := by push_cast at h3 ⊢; linarith
      exact_mod_cast this
    omega
  · obtain ⟨c, hc⟩ := exists_cells hi hm
    refine disc_of_cells hi h0 hn0.le hm hc fun k => ?_
    have h1 := hc k k.2.le
    have h2 := hc (k + 1) k.2
    obtain ⟨h3, h4⟩ := hlev k (y k) (hy k)
    refine ⟨(hlt _ h1.1 _ (huI k _ (hy k)) ?_).le, (hlt _ (huI k _ (hy k)) _ h2.1 ?_).le⟩
    · rw [h1.2]; linarith
    · rw [h2.2]; push_cast; linarith
  · have h1 := (hlev j (y j) (hy j)).2
    have h2 := (hlev k (y k) (hy k)).1
    have h3 : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast hjk
    have hyj := huI j _ (hy j)
    have hyk := huI k _ (hy k)
    refine ⟨hlt _ hyj _ hyk (by linarith), ?_⟩
    rw [hadd _ hyj _ hyk]; linarith

end

end ExponentialWindow
