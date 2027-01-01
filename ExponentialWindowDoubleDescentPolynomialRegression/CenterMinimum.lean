/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.ExplicitRate
public import ExponentialWindowDoubleDescentPolynomialRegression.NodeFacts

/-!
# The potential of a density with one peak is smallest at the centre

For a design density with one peak at `0` and `1 ≤ γ ≤ γ₊` the potential of `h_γ` has its minimum over
`[-1, 1]` at `0`. For every `n ≥ 2` a node has at most the distance `A/n` from `0`, with a constant `A`.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

variable {r : ℝ → ℝ} (hr : IsDesign r) (hp : IsPeaked r)

theorem exists_innerInv (hr : IsDesign r) (hp : IsPeaked r) : ∃ a, IsInnerInv r a := by
  have hex : ∀ s, ∃ y, s ∈ Set.Ioo 1 (r 0) → y ∈ Set.Ioo (0 : ℝ) 1 ∧ innerMean r y = s := fun s => by
    by_cases hs : s ∈ Set.Ioo 1 (r 0)
    · obtain ⟨y, hy, -⟩ := exists_innerMean hr hp hs
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose a ha' using hex
  exact ⟨a, fun s hs => ha' s hs⟩

include hr hp in
theorem center_le_of_mem {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 (r 0)) (φ : ℝ) :
    cpot 0 (dens r γ) (Real.pi / 2) ≤ cpot 0 (dens r γ) φ := by
  have hγ0 : 0 < γ := by linarith [hγ.1]
  obtain ⟨a, ha⟩ := exists_innerInv hr hp
  obtain ⟨K, hK⟩ := exists_potential_innerDensity hr hp ha hγ
  have hae := (density_isExtremal hr hγ0).ae_eq hr (isExtremal_innerDensity hr hp ha hγ)
  have h1 := potential_congr_ae hae
  have hmc := isCirc_dens hr hγ0
  have h2 : ∀ ψ, 2 * cpot 0 (dens r γ) ψ - Real.log 2 * ∫ t in (-1 : ℝ)..1, density r γ t =
      K - ∫ s in Set.Ioo γ (r 0), gapGreen (a s) (Real.cos ψ) := fun ψ => by
    rw [← hK _ (cos_mem_Icc ψ), ← h1]
    exact (potential_cos hmc ψ).symm
  have h3 := h2 (Real.pi / 2)
  have h4 := h2 φ
  rw [Real.cos_pi_div_two] at h3
  have h5 : ∫ s in Set.Ioo γ (r 0), gapGreen (a s) (Real.cos φ) ≤
      ∫ s in Set.Ioo γ (r 0), gapGreen (a s) 0 := by
    refine setIntegral_mono_on (integrableOn_gapGreen hr hp ha hγ _)
      (integrableOn_gapGreen hr hp ha hγ _) measurableSet_Ioo fun s hs => ?_
    obtain ⟨h6, -⟩ := mem_of_Ioo hr hp ha hγ hs
    rw [gapGreen_zero h6.1.le h6.2]
    exact gapGreen_le h6.1.le h6.2 _
  linarith

include hr hp in
/-- Section 6.1 of the written proof: for a peaked ratio and `1 ≤ γ ≤ γ₊` the potential has its
minimum over `[-1, 1]` at `0`. -/
theorem center_eq_pmin {γ : ℝ} (h1 : 1 ≤ γ) (h2 : γ ≤ ratioMax r) :
    cpot 0 (dens r γ) (Real.pi / 2) = pmin (dens r γ) := by
  have hγ0 : 0 < γ := by linarith
  have hmc := isCirc_dens hr hγ0
  have hlt := hp.lt_one_lt hr
  have hmax := hp.ratioMax_eq hr
  have key : ∀ φ, cpot 0 (dens r γ) (Real.pi / 2) ≤ cpot 0 (dens r γ) φ := fun φ => by
    rcases h2.eq_or_lt with h3 | h3
    · have h4 : ∀ ψ, cpot 0 (dens r γ) ψ = γ * (0 / 2) := fun ψ => by
        rw [cpot_congr_ae (dens_eq_of_ratioMax_le hr h3.ge) 0 ψ, cpot_const le_rfl]
      rw [h4, h4]
    · rcases h1.eq_or_lt with h4 | h4
      · subst h4
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨δ, hδ, H⟩ := exists_cpot_dens_bound hr (ratioMax r) (half_pos hε)
        set γ' := 1 + min δ (ratioMax r - 1) / 2 with hγ'
        have h5 : 0 < min δ (ratioMax r - 1) := lt_min hδ (by linarith)
        have h6 := min_le_left δ (ratioMax r - 1)
        have h7 := min_le_right δ (ratioMax r - 1)
        have h8 := H 1 γ' one_pos (by linarith) (by linarith) (by linarith) (by
          rw [hγ', abs_sub_comm, add_sub_cancel_left, abs_of_pos (by linarith)]
          linarith)
        have h9 := center_le_of_mem hr hp (γ := γ') ⟨by linarith, by linarith⟩ φ
        have h10 := abs_le.1 (h8 (Real.pi / 2))
        have h11 := abs_le.1 (h8 φ)
        linarith
      · exact center_le_of_mem hr hp ⟨h4, by linarith⟩ φ
  refine le_antisymm ?_ (pmin_le_cpot hmc _)
  obtain ⟨ψ, hψ⟩ := (isLeast_pmin hmc).1
  rw [← hψ]
  exact key ψ

include hr in
/-- An interval of mass at least `5/n` contains a node. -/
theorem exists_node_mem {closed : Bool} {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : IsNodes r closed n x) {a b : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1)
    (h : 5 ≤ n * (cdf r b - cdf r a)) : ∃ i, x i ∈ Set.Icc a b := by
  by_contra hcon
  push Not at hcon
  have hd := hx.disc hr hn
  have h1 := abs_le.1 (hd b hb).1
  have h2 := abs_le.1 (hd a ha).2
  have hab : a ≤ b := by
    by_contra h3
    push Not at h3
    have := hr.strictMonoOn_cdf hb ha h3
    have hn0 : (0 : ℝ) < n := by
      have : 0 < n := by omega
      exact_mod_cast this
    nlinarith
  have h3 : (Finset.univ.filter fun i => x i ≤ b) = Finset.univ.filter fun i => x i < a := by
    refine Finset.filter_congr fun i _ => ⟨fun h4 => ?_, fun h4 => h4.le.trans hab⟩
    by_contra h5
    exact hcon i ⟨not_lt.1 h5, h4⟩
  rw [h3] at h1
  simp only [cdf] at h
  linarith

theorem abs_arcsin_le {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |Real.arcsin x| ≤ 2 * |x| := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → |Real.arcsin y| ≤ 2 * |y| := fun y h0 h1 => by
    have h2 := Real.arcsin_nonneg.2 h0
    have h3 := Real.mul_le_sin h2 (Real.arcsin_le_pi_div_two y)
    rw [Real.sin_arcsin (by linarith) h1, div_mul_eq_mul_div, div_le_iff₀ hpi] at h3
    rw [abs_of_nonneg h2, abs_of_nonneg h0]
    nlinarith
  rcases le_total 0 x with h | h
  · exact key x h hx.2
  · have h1 := key (-x) (by linarith) (by linarith [hx.1])
    rwa [Real.arcsin_neg, abs_neg, abs_neg] at h1

include hr hp in
/-- Section 6.1 of the written proof: a node at a distance of at most `A/n` from `0`. -/
theorem exists_center_node : ∃ A : ℝ, 0 ≤ A ∧ ∀ (closed : Bool) (n : ℕ), 2 ≤ n → ∀ x : Fin n → ℝ,
    IsNodes r closed n x → ∃ i, |x i| ≤ A / n := by
  have hpi := Real.pi_pos
  set c := r (1 / 2) with hc
  have hc0 : 0 < c := hr.pos _ ⟨by norm_num, by norm_num⟩
  set A := 5 * Real.pi / c + 1 with hA
  refine ⟨2 * A, by positivity, fun closed n hn x hx => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  rcases le_or_gt (A / n) (1 / 2) with h | h
  · have hb : A / n ∈ Set.Icc (-1 : ℝ) 1 := ⟨by
      have : 0 ≤ A / n := by positivity
      linarith, by linarith⟩
    have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
    have hA0 : 0 ≤ A / n := by positivity
    obtain ⟨i, hi⟩ := exists_node_mem hr hn hx h0 hb (by
      rw [hr.cdf_sub h0 hb]
      have h1 : ∫ _ in (0 : ℝ)..A / n, c / Real.pi ≤ ∫ t in (0 : ℝ)..A / n, rho r t := by
        refine intervalIntegral.integral_mono_on hA0 intervalIntegrable_const
          (hr.intervalIntegrable h0 hb) fun t ht => ?_
        have h2 : c ≤ r t := hp.antitoneOn ⟨ht.1, by linarith [ht.2]⟩
          ⟨by norm_num, by norm_num⟩ (ht.2.trans h)
        have h3 : 1 / Real.pi ≤ arcsine t := by
          have h4 : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 (by nlinarith [ht.1, ht.2])
          have h5 : √(1 - t ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg t])
          rw [arcsine]
          refine one_div_le_one_div_of_le (by positivity) ?_
          nlinarith
        calc c / Real.pi = c * (1 / Real.pi) := by ring
          _ ≤ r t * arcsine t := mul_le_mul h2 h3 (by positivity) (hc0.le.trans h2)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
      calc (5 : ℝ) ≤ n * (A / n * (c / Real.pi)) := by
            rw [hA]
            field_simp
            nlinarith
        _ ≤ _ := by gcongr)
    refine ⟨i, ?_⟩
    rw [abs_of_nonneg hi.1]
    have hA1 : 0 < A := by positivity
    exact hi.2.trans (by gcongr; linarith)
  · refine ⟨⟨0, by omega⟩, ?_⟩
    have h1 : 1 ≤ 2 * A / n := by
      rw [mul_div_assoc]
      linarith
    exact (abs_le.2 (hx _).1).trans h1

end

end ExponentialWindow
