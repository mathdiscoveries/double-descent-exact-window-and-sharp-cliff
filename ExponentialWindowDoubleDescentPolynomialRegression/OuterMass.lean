/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Localize
public import ExponentialWindowDoubleDescentPolynomialRegression.UpperEnd
public import ExponentialWindowDoubleDescentPolynomialRegression.PeakMeasure
public import ExponentialWindowDoubleDescentPolynomialRegression.Stability
public import ExponentialWindowDoubleDescentPolynomialRegression.NodeAngles

/-!
# The mass of a vector away from the centre

The outer window of the written section 6.3: a cut-off polynomial of a fixed degree and the frame bound
`exists_frame` for the nodes with `|x_i| ≥ ε/2`, at which `r ≤ r(ε/2) < γ₊`. The last inequality uses that `r` has one peak and
`(r(0) - r(x))/x^q → κ > 0` as `x` decreases to `0`. The quadratic form is the one of the Chebyshev basis.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

theorem peak_strict {r : ℝ → ℝ} {q κ : ℝ} (hp : IsPeaked r) (hκ : 0 < κ) (hk : HasPowerPeak r q κ) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : r x < r 0 := by
  obtain ⟨δ, hδ, h⟩ := hk.bounds (half_pos hκ)
  set y := min x (δ / 2) with hy
  have hy0 : 0 < y := lt_min hx (by linarith)
  have hyd : y < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have h1 := (h y hy0 hyd).1
  have h2 : 0 < y ^ q := Real.rpow_pos_of_pos hy0 q
  have h3 := hp.antitoneOn (a := y) (b := x) ⟨hy0.le, (min_le_left _ _).trans hx1⟩ ⟨hx.le, hx1⟩ (min_le_left _ _)
  nlinarith [mul_pos hκ h2]

/-- A cut-off polynomial: at most `2` on `[-1, 1]`, small near `0` and at least `1/2` away from `0`. -/
theorem exists_outer_cut {ε e : ℝ} (hε : 0 < ε) (he : 0 < e) (he1 : e ≤ 1 / 2) : ∃ χ : ℝ[X], ∀ y ∈ Set.Icc (-1 : ℝ) 1,
    |χ.eval y| ≤ 2 ∧ (|y| ≤ ε / 2 → |χ.eval y| ≤ e) ∧ (ε ≤ |y| → 1 / 2 ≤ χ.eval y) := by
  set F : ℝ → ℝ := fun y => max 0 (min 1 (2 * |y| / ε - 1)) with hF
  have hFc : ContinuousOn F (Set.Icc (-1) 1) := by
    apply Continuous.continuousOn; fun_prop
  obtain ⟨χ, hχ⟩ := exists_polynomial_near_of_continuousOn (-1) 1 F hFc e he
  refine ⟨χ, fun y hy => ?_⟩
  have h1 := abs_lt.1 (hχ y hy)
  have h2 : 0 ≤ F y := le_max_left _ _
  have h3 : F y ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun h => ?_, fun h => ?_⟩
  · have h4 : F y = 0 := by
      refine max_eq_left ((min_le_right _ _).trans ?_)
      rw [sub_nonpos, div_le_one hε]; linarith
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h4 : F y = 1 := by
      have : 1 ≤ 2 * |y| / ε - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ hε]; linarith
      simp only [hF]
      rw [min_eq_left this]; norm_num
    linarith

/-- The separation of the nodes with `|x_i| ≥ ε`. -/
theorem outer_separation {r : ℝ → ℝ} (hr : IsDesign r) (hp : IsPeaked r) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {closed : Bool} {n : ℕ} (hn : 2 ≤ n)
    (hnε : Real.pi / (n * r ε) ≤ ε) {x : Fin n → ℝ} (hx : IsNodes r closed n x) {S : Finset (Fin n)} (hS : ∀ i ∈ S, ε ≤ |x i|) :
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Real.pi / (n * r ε) ≤ |Real.arccos (x i) - Real.arccos (x j)|) ∧
      ∀ i ∈ S, Real.arccos (x i) ≠ 0 → Real.arccos (x i) ≠ Real.pi →
        Real.pi / (n * r ε) ≤ 2 * Real.arccos (x i) ∧ Real.pi / (n * r ε) ≤ 2 * (Real.pi - Real.arccos (x i)) := by
  have hM0 : 0 < r ε := hr.pos ε ⟨by linarith, hε1⟩
  have hmono : StrictMono x := (nodes_spec r hr closed n hn).2 x hx
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hx1 : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1 := fun i => (hx i).1
  have hrle : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ε ≤ |t| → r t ≤ r ε := fun t ht h => by
    have h1 : r |t| = r t := by
      rcases abs_choice t with h | h
      · rw [h]
      · rw [h, hp.even t ht]
    rw [← h1]
    exact hp.antitoneOn ⟨hε.le, hε1.le⟩ ⟨abs_nonneg _, abs_le.2 ht⟩ h
  have key : ∀ i ∈ S, ∀ j ∈ S, i < j → Real.pi / (n * r ε) ≤ |Real.arccos (x i) - Real.arccos (x j)| := by
    intro i hi j hj hij
    have hxij := hmono hij
    by_cases h : ∀ t ∈ Set.Icc (x i) (x j), r t ≤ r ε
    · have h1 := angle_gap hr hn hx hM0 hij h
      have h2 : (1 : ℝ) ≤ (j : ℝ) - i := by
        have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
        linarith
      refine le_trans ?_ (h1.trans (le_abs_self _))
      have := Real.pi_pos
      gcongr
      nlinarith
    · push Not at h
      obtain ⟨t, ht, hrt⟩ := h
      have h1 : |t| < ε := not_le.1 fun h => absurd (hrle t ⟨(hx1 i).1.trans ht.1, ht.2.trans (hx1 j).2⟩ h) (not_le.2 hrt)
      have h2 := abs_lt.1 h1
      have h3 : x i ≤ -ε := by
        rcases le_abs.1 (hS i hi) with h | h
        · linarith [ht.1]
        · linarith
      have h4 : ε ≤ x j := by
        rcases le_abs.1 (hS j hj) with h | h
        · exact h
        · linarith [ht.2]
      have h5 : |x i - x j| ≤ |Real.arccos (x i) - Real.arccos (x j)| := by
        have := Real.abs_cos_sub_cos_le (Real.arccos (x i)) (Real.arccos (x j))
        rwa [Real.cos_arccos (hx1 i).1 (hx1 i).2, Real.cos_arccos (hx1 j).1 (hx1 j).2] at this
      have h6 : 2 * ε ≤ |x i - x j| := by rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
      linarith
  refine ⟨fun i hi j hj hij => ?_, fun i hi h0 hpi => ?_⟩
  · rcases lt_or_gt_of_ne hij with h | h
    · exact key i hi j hj h
    · rw [abs_sub_comm]; exact key j hj i hi h
  · -- near one end the density is small, and the other end is far away
    have hend := angle_end hr hn hx hM0 i
    have h8 := Real.pi_gt_three
    rcases le_abs.1 (hS i hi) with h | h
    · refine ⟨hend.2 (fun t ht => hrle t ⟨by linarith [ht.1], ht.2⟩ ((h.trans ht.1).trans (le_abs_self _))) h0, ?_⟩
      have h7 : Real.arccos (x i) ≤ Real.pi / 2 := by
        rw [← Real.arccos_zero]; exact Real.arccos_le_arccos (by linarith)
      linarith
    · refine ⟨?_, hend.1 (fun t ht => hrle t ⟨ht.1, by linarith [ht.2]⟩ ((by linarith [ht.2] : ε ≤ -t).trans (neg_le_abs _))) hpi⟩
      have h7 : Real.pi / 2 ≤ Real.arccos (x i) := by
        rw [← Real.arccos_zero]; exact Real.arccos_le_arccos (by linarith)
      linarith

theorem outer_solve {c C n e δ S : ℝ} (hc : 0 < c) (hC : 0 < C) (hn : 0 < n) (hδ : 0 < δ) (he0 : 0 < e) (he1 : e ≤ 1 / 2)
    (he : e ≤ δ * c / (32 * (C + c + 1))) (hS : 0 ≤ S) :
    (2 * (C * n) + c * (n / 2)) * e ^ 2 * S ≤ c * (n / 2) * (1 / 4) * (δ * S) := by
  have h3 : 0 < C + c + 1 := by linarith
  rw [le_div_iff₀ (by positivity)] at he
  have h1 : (2 * C + c / 2) * e ^ 2 ≤ c / 8 * δ := by
    have h4 : e ^ 2 ≤ e := by nlinarith
    calc (2 * C + c / 2) * e ^ 2 ≤ (2 * C + c / 2) * e := by gcongr
      _ ≤ (4 * (C + c + 1)) * e := by gcongr; linarith
      _ ≤ _ := by linarith
  calc _ = (2 * C + c / 2) * e ^ 2 * (n * S) := by ring
    _ ≤ c / 8 * δ * (n * S) := by gcongr
    _ = _ := by ring

/-- The bound for the nodes with `|x_i| ≥ ε`. -/
theorem exists_outer_mass {r : ℝ → ℝ} {q κ : ℝ} (hr : IsDesign r) (hp : IsPeaked r) (hκ : 0 < κ) (hk : HasPowerPeak r q κ) (Γ : ℝ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∃ θ : ℝ, 0 < θ ∧ ∃ n₀ : ℕ, ∀ (closed : Bool) (n : ℕ), n₀ ≤ n → ∀ x : Fin n → ℝ, IsNodes r closed n x →
      ∀ p : ℕ, n ≤ p → (p : ℝ) ≤ Γ * n → (r 0 - θ) * n ≤ p → ∀ c : Fin n → ℝ,
        ∑ i ∈ Finset.univ.filter (fun i => ε ≤ |x i|), c i ^ 2 ≤ B / n * qf chebOrth x p c + δ * ∑ i, c i ^ 2 := by
  obtain ⟨C, hC, hupf⟩ := exists_upper_frame hr Γ
  set M := r (ε / 2) with hM
  have hM0 : 0 < M := hr.pos _ ⟨by linarith, by linarith⟩
  have hMr : M < r 0 := peak_strict hp hκ hk (by linarith) (by linarith)
  have hr0 : 0 < r 0 := hM0.trans hMr
  set κ' : ℝ := (M + r 0) / (2 * r 0) with hκ'
  have hκ0 : 0 < κ' := by positivity
  have hκ1 : κ' < 1 := by rw [hκ', div_lt_one (by positivity)]; linarith
  obtain ⟨c, n₁, hc, hfr⟩ := exists_frame hκ0 hκ1 hM0
  -- the cut-off
  set e : ℝ := min (1 / 2) (δ * c / (32 * (C + c + 1))) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 / 2 := min_le_left _ _
  obtain ⟨χ, hχ⟩ := exists_outer_cut hε he0 he1
  set d := χ.natDegree with hd
  set θ : ℝ := (r 0 - M) ^ 2 / (4 * (M + r 0)) with hθ
  have hs : 0 < r 0 - M := by linarith
  have hθ0 : 0 < θ := by positivity
  -- the constant
  refine ⟨64 / c, by positivity, θ, hθ0, max n₁ (max 2 (max (2 * d) ⌈max (Real.pi / (M * (ε / 2))) (d / θ)⌉₊)), fun closed n hn x hx p hnp hpΓ hpθ v => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn' := (le_max_right _ _).trans hn
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn'
  have hn'' := (le_max_right _ _).trans hn'
  have hnd : 2 * d ≤ n := (le_max_left _ _).trans hn''
  have hnr : max (Real.pi / (M * (ε / 2))) (d / θ) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn'')
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnε : Real.pi / (n * M) ≤ ε / 2 := by
    have h1 := (le_max_left _ _).trans hnr
    rw [div_le_iff₀ (by positivity)] at h1 ⊢
    linarith
  have hdθ : (d : ℝ) ≤ θ * n := by
    have h1 := (le_max_right _ _).trans hnr
    rwa [div_le_iff₀' hθ0] at h1
  have hx1 : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1 := fun i => (hx i).1
  have hp' : ((p - d : ℕ) : ℝ) = p - d := by rw [Nat.cast_sub (by omega)]
  have hp2 : (n : ℝ) / 2 ≤ ((p - d : ℕ) : ℝ) := by
    have h1 : (2 * d : ℝ) ≤ n := by exact_mod_cast hnd
    have h2 : (n : ℝ) ≤ p := by exact_mod_cast hnp
    rw [hp']; linarith
  have hMκ : n * M ≤ κ' * ((p - d : ℕ) : ℝ) := by
    rw [hp']
    have h1 : (r 0 - 2 * θ) * n ≤ p - d := by linarith
    have h2 : M ≤ κ' * (r 0 - 2 * θ) := by
      have : κ' * (r 0 - 2 * θ) - M = (r 0 - M) * (r 0 + M) / (4 * r 0) := by
        rw [hκ', hθ]; field_simp; ring
      have : 0 < (r 0 - M) * (r 0 + M) / (4 * r 0) := by positivity
      linarith
    calc (n : ℝ) * M ≤ n * (κ' * (r 0 - 2 * θ)) := by gcongr
      _ = κ' * ((r 0 - 2 * θ) * n) := by ring
      _ ≤ _ := by gcongr
  set Iₛ : Finset (Fin n) := Finset.univ.filter (fun i => ε / 2 ≤ |x i|) with hI
  have hsep := outer_separation hr hp (half_pos hε) (by linarith) hn2 hnε hx (S := Iₛ) fun i hi => (Finset.mem_filter.1 hi).2
  have hlow : ∀ v : Fin n → ℝ, (∀ i ∉ Iₛ, v i = 0) → c * (n / 2) * ∑ i, v i ^ 2 ≤ qf chebOrth x (p - d) v := fun v hv => by
    have h1 := hfr n hn1 hn2 x hx1 M Iₛ le_rfl hsep.1 hsep.2 (p - d) (by omega) hMκ v
    have h2 : ∑ i, v i ^ 2 = ∑ i ∈ Iₛ, v i ^ 2 := (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [hv i hi]; ring).symm
    have h3 : qf chebOrth x (p - d) v = ∑ k : Fin (p - d), (∑ i ∈ Iₛ, v i * (chebOrth k).eval (x i)) ^ 2 := by
      rw [qf]
      exact Finset.sum_congr rfl fun k _ => by
        rw [Finset.sum_subset (Finset.subset_univ Iₛ) fun i _ hi => by rw [hv i hi, zero_mul]]
    rw [h2, h3]
    refine le_trans ?_ h1
    have := Finset.sum_nonneg fun i (_ : i ∈ Iₛ) => sq_nonneg (v i)
    gcongr
  have key := mass_le (Finset.univ : Finset Unit) (fun _ => χ) (fun _ => p - d) (p := p) x (fun _ => Iₛ) (Finset.univ.filter (fun i => ε ≤ |x i|))
    (c₁ := c * (n / 2)) (U := C * n) (C₀ := 4) (c₂ := 1 / 4) (η := e ^ 2) (by positivity) (by positivity) (fun _ _ => hlow)
    (fun _ _ v => ((qf_mono chebOrth x (Nat.sub_le _ _) v).trans (qf_cheb_le hx1 p v)).trans (hupf closed n hn2 x hx p (by omega) hpΓ Finset.univ v))
    (fun v => sum_cut_le isWeight_arcsine isOrthonormal_chebOrth (fun y _ => by rw [arcsine]; have := Real.pi_pos; positivity) Finset.univ (fun _ => χ)
      (fun _ => p - d) (fun _ _ => by omega) (fun y hy => by
        have := (hχ y (Set.Ioo_subset_Icc_self hy)).1
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, ← sq_abs]
        nlinarith [abs_nonneg (χ.eval y)]) x v)
    (fun i hi => by
      have := (hχ (x i) (hx1 i)).2.2 (Finset.mem_filter.1 hi).2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
      nlinarith)
    (fun i => by
      by_cases h : i ∈ Iₛ
      · simp only [h, not_true_eq_false, Finset.filter_false, Finset.sum_empty]; positivity
      · have h1 : |x i| ≤ ε / 2 := by
          by_contra h2
          exact h (Finset.mem_filter.2 ⟨Finset.mem_univ _, (not_le.1 h2).le⟩)
        have := (hχ (x i) (hx1 i)).2.1 h1
        simp only [h, not_false_eq_true, Finset.filter_true, Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2) v
  set S := ∑ i, v i ^ 2 with hSd
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE := outer_solve hc hC hn0 hδ he0 he1 (min_le_right _ _) hS0
  refine le_of_mul_le_mul_left ?_ (show 0 < c * (n / 2) * (1 / 4) by positivity)
  refine (key.trans (add_le_add_right hE _)).trans (le_of_eq ?_)
  field_simp
  ring

end

end ExponentialWindow
