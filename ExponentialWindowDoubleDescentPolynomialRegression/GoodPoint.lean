/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Defs
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A good point in an interval

In an interval of length `ℓ` there is a point at the distance at least `η` from given points, at which a continuous nonnegative
function is at most twice its mean, if at most `ℓ/(4η)` of the given points are near the interval.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

/-- In an interval with few nodes near it there is a point that keeps a distance `η` from all nodes and at which a given
continuous nonnegative function is at most twice its mean. This chooses the points `y_k` for Section 6.5 of the written
proof. -/
theorem exists_good_point {n : ℕ} (x : Fin n → ℝ) {u v η : ℝ} (huv : u < v) (hη : 0 ≤ η) {s : Finset (Fin n)}
    (hs : ∀ i, i ∉ s → ∀ y ∈ Set.Icc u v, η ≤ |y - x i|) (hc : 4 * η * s.card ≤ v - u) {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ y, 0 ≤ f y) :
    ∃ y ∈ Set.Icc u v, (∀ i, η ≤ |y - x i|) ∧ f y ≤ 2 / (v - u) * ∫ t in Set.Icc u v, f t := by
  have hl : 0 < v - u := by linarith
  set B : Set ℝ := ⋃ i ∈ s, Set.Ioo (x i - η) (x i + η) with hB
  have hBm : MeasurableSet B := Finset.measurableSet_biUnion _ fun i _ => measurableSet_Ioo
  have hBv : volume B ≤ ENNReal.ofReal ((v - u) / 2) := by
    calc volume B ≤ ∑ i ∈ s, volume (Set.Ioo (x i - η) (x i + η)) := measure_biUnion_finset_le _ _
      _ = ∑ _i ∈ s, ENNReal.ofReal (2 * η) := Finset.sum_congr rfl fun i _ => by rw [Real.volume_Ioo]; congr 1; ring
      _ = ENNReal.ofReal (s.card * (2 * η)) := by rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (p := (s.card : ℝ)) (by positivity), ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  set G := Set.Icc u v \ B with hG
  have hGm : MeasurableSet G := measurableSet_Icc.diff hBm
  have hGtop : volume G ≠ ⊤ := ((measure_mono Set.sdiff_subset).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have hGv : (v - u) / 2 ≤ volume.real G := by
    have h1 : volume (Set.Icc u v) - volume B ≤ volume G := le_measure_sdiff
    rw [Real.volume_Icc] at h1
    have h2 : ENNReal.ofReal ((v - u) / 2) ≤ volume G := by
      refine le_trans ?_ h1
      refine le_trans ?_ (tsub_le_tsub_left hBv _)
      rw [← ENNReal.ofReal_sub _ (by linarith)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have h3 := ENNReal.toReal_mono hGtop h2
    rwa [ENNReal.toReal_ofReal (by linarith)] at h3
  have hG0 : volume G ≠ 0 := fun h => by rw [measureReal_def, h] at hGv; simp at hGv; linarith
  have hfi : IntegrableOn f (Set.Icc u v) := hf.continuousOn.integrableOn_Icc
  obtain ⟨y, hy, hy2⟩ := exists_le_setAverage hG0 hGtop (hfi.mono_set Set.sdiff_subset)
  refine ⟨y, hy.1, fun i => ?_, hy2.trans ?_⟩
  · by_cases hi : i ∈ s
    · by_contra h
      obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 h)
      exact hy.2 (Set.mem_biUnion hi ⟨by linarith, by linarith⟩)
    · exact hs i hi y hy.1
  · rw [setAverage_eq, smul_eq_mul]
    have h1 : ∫ t in G, f t ≤ ∫ t in Set.Icc u v, f t :=
      setIntegral_mono_set hfi (Eventually.of_forall hf0) (Eventually.of_forall Set.sdiff_subset)
    have h2 : (volume.real G)⁻¹ ≤ 2 / (v - u) := by
      rw [show 2 / (v - u) = ((v - u) / 2)⁻¹ by rw [inv_div]]
      exact inv_anti₀ (by linarith) hGv
    have h3 : 0 ≤ ∫ t in G, f t := setIntegral_nonneg hGm fun t _ => hf0 t
    calc _ ≤ 2 / (v - u) * ∫ t in G, f t := mul_le_mul_of_nonneg_right h2 h3
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

end

end ExponentialWindow
