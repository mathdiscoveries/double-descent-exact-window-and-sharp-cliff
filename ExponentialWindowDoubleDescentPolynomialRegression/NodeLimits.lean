/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.NodeAngles
public import ExponentialWindowDoubleDescentPolynomialRegression.ChebKernel
public import ExponentialWindowDoubleDescentPolynomialRegression.Symbol

/-!
# The kernel at neighbouring nodes

Near a point `x₀ ∈ (-1, 1)` the angles of neighbouring nodes have the distance `π/(n r(x₀))` up to
`o(1/n)`. With the limits of the kernel this gives (4.1) of the written proof for the arcsine weight.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

/-- The value at the integer index `k` of a family with indices `0, ..., n-1`, and `0` elsewhere. -/
def atZ {n : ℕ} (x : Fin n → ℝ) (k : ℤ) : ℝ :=
  if h : 0 ≤ k ∧ k < n then x ⟨k.toNat, by omega⟩ else 0

theorem atZ_of {n : ℕ} (x : Fin n → ℝ) {k : ℤ} (h0 : 0 ≤ k) (h1 : k < n) :
    atZ x k = x ⟨k.toNat, by omega⟩ := dite_eq_left ⟨h0, h1⟩

theorem atZ_coe {n : ℕ} (x : Fin n → ℝ) (l : Fin n) : atZ x ((l : ℕ) : ℤ) = x l := by
  rw [atZ_of x (by omega) (by exact_mod_cast l.2)]
  congr 1

section

variable {r : ℝ → ℝ} (hr : IsDesign r)

include hr

theorem tendsto_of_cdf {ι : Type*} {F : Filter ι} {y : ι → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (-1 : ℝ) 1)
    (hy : ∀ᶠ n in F, y n ∈ Set.Icc (-1 : ℝ) 1)
    (h : Tendsto (fun n => cdf r (y n)) F (𝓝 (cdf r x₀))) : Tendsto y F (𝓝 x₀) := by
  have hI : x₀ ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self hx₀
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · set b := max a (-1) with hb
    have hb1 : b < x₀ := max_lt ha hx₀.1
    have hbI : b ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_max_right _ _, hb1.le.trans hI.2⟩
    filter_upwards [hy, h.eventually_const_lt (hr.strictMonoOn_cdf hbI hI hb1)] with n h1 h2
    exact (le_max_left _ _).trans_lt ((hr.strictMonoOn_cdf.lt_iff_lt hbI h1).1 h2)
  · set b := min a 1 with hb
    have hb1 : x₀ < b := lt_min ha hx₀.2
    have hbI : b ∈ Set.Icc (-1 : ℝ) 1 := ⟨hI.1.trans hb1.le, min_le_right _ _⟩
    filter_upwards [hy, h.eventually_lt_const (hr.strictMonoOn_cdf hI hbI hb1)] with n h1 h2
    exact ((hr.strictMonoOn_cdf.lt_iff_lt h1 hbI).1 h2).trans_le (min_le_left _ _)

theorem tendsto_cdf_ratio {ι : Type*} {F : Filter ι} {a b : ι → ℝ} {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo (-1 : ℝ) 1) (hab : ∀ᶠ n in F, a n < b n) (ha : Tendsto a F (𝓝 x₀))
    (hb : Tendsto b F (𝓝 x₀)) :
    Tendsto (fun n => Real.pi * (cdf r (b n) - cdf r (a n)) /
      (Real.arccos (a n) - Real.arccos (b n))) F (𝓝 (r x₀)) := by
  have hpi := Real.pi_pos
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc : ContinuousAt r x₀ := (hr.continuousOn.mono Set.Ioo_subset_Icc_self).continuousAt
    (Ioo_mem_nhds hx₀.1 hx₀.2)
  obtain ⟨δ, hδ, hδr⟩ := Metric.continuousAt_iff.1 hc (ε / 2) (by positivity)
  have hU : Set.Ioo (max (-1) (x₀ - δ)) (min 1 (x₀ + δ)) ∈ 𝓝 x₀ :=
    Ioo_mem_nhds (max_lt hx₀.1 (by linarith)) (lt_min hx₀.2 (by linarith))
  filter_upwards [hab, ha.eventually_mem hU, hb.eventually_mem hU] with n h1 h2 h3
  obtain ⟨a1, a2⟩ := max_lt_iff.1 h2.1
  obtain ⟨b1, b2⟩ := lt_min_iff.1 h3.2
  have hbd : ∀ t ∈ Set.Icc (a n) (b n), |r t - r x₀| < ε / 2 := fun t ht => by
    have := hδr (x := t) (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rwa [Real.dist_eq] at this
  have h4 := cdf_sub_le hr a1.le h1.le b1.le (M := r x₀ + ε / 2) fun t ht => by
    linarith [(abs_lt.1 (hbd t ht)).2]
  have h5 := le_cdf_sub hr a1.le h1.le b1.le (M := r x₀ - ε / 2) fun t ht => by
    linarith [(abs_lt.1 (hbd t ht)).1]
  have h6 : 0 < Real.arccos (a n) - Real.arccos (b n) :=
    sub_pos.2 (Real.strictAntiOn_arccos ⟨a1.le, by linarith⟩ ⟨by linarith, b1.le⟩ h1)
  have h7 : Real.pi * (cdf r (b n) - cdf r (a n)) ≤
      (r x₀ + ε / 2) * (Real.arccos (a n) - Real.arccos (b n)) := by
    calc _ ≤ Real.pi * ((r x₀ + ε / 2) * ((Real.arccos (a n) - Real.arccos (b n)) / Real.pi)) := by
          gcongr
      _ = _ := by field_simp
  have h8 : (r x₀ - ε / 2) * (Real.arccos (a n) - Real.arccos (b n)) ≤
      Real.pi * (cdf r (b n) - cdf r (a n)) := by
    calc _ = Real.pi * ((r x₀ - ε / 2) * ((Real.arccos (a n) - Real.arccos (b n)) / Real.pi)) := by
          field_simp
      _ ≤ _ := by gcongr
  rw [← div_le_iff₀ h6] at h7
  rw [← le_div_iff₀ h6] at h8
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

variable {closed : Bool} {x : ∀ n : ℕ, Fin n → ℝ} (hx : ∀ n, 2 ≤ n → IsNodes r closed n (x n))
  {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (-1 : ℝ) 1) {i : ℕ → ℕ}
  (hi : Tendsto (fun n => level closed n (i n)) atTop (𝓝 (cdf r x₀)))

omit hr in
theorem tendsto_div_levN (closed : Bool) :
    Tendsto (fun n : ℕ => (n : ℝ) / levN closed n) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  unfold levN
  split_ifs
  · have h := (tendsto_const_nhds (x := (1 : ℝ))).div (hinv.const_sub 1) (by norm_num)
    rw [sub_zero, div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have h1 : (1 : ℝ) < n := by exact_mod_cast hn
    change 1 / (1 - 1 / (n : ℝ)) = n / (n - 1)
    have h2 : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h1 : (n : ℝ) ≠ 0 := by positivity
    exact (div_self h1).symm

omit hr in
theorem tendsto_div_levN' (closed : Bool) (c : ℝ) :
    Tendsto (fun n : ℕ => c / levN closed n) atTop (𝓝 0) := by
  have h := (tendsto_div_levN closed).mul
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c)
  rw [mul_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h1 : (n : ℝ) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div]
  congr 1
  field_simp

include hx₀ hi

theorem eventually_index (j : ℤ) : ∀ᶠ n : ℕ in atTop, 0 ≤ (i n : ℤ) + j ∧ (i n : ℤ) + j < n := by
  have h0 : 0 < cdf r x₀ := by
    have := hr.strictMonoOn_cdf (by norm_num) (Set.Ioo_subset_Icc_self hx₀) hx₀.1
    rwa [cdf_neg_one] at this
  have h1 : cdf r x₀ < 1 := by
    have := hr.strictMonoOn_cdf (Set.Ioo_subset_Icc_self hx₀) (by norm_num) hx₀.2
    rwa [hr.cdf_one] at this
  have h2 := hi.add (tendsto_div_levN' closed j)
  rw [add_zero] at h2
  have h3 := hi.add (tendsto_div_levN' closed (j - 1))
  rw [add_zero] at h3
  filter_upwards [h3.eventually_const_lt h0, h2.eventually_lt_const h1, eventually_ge_atTop 2]
    with n a1 a2 hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : 0 < levN closed n := by linarith [(levN_bounds closed n).1]
  have e1 : level closed n (i n) + (j : ℝ) / levN closed n < 1 → ((i n : ℤ) + j : ℤ) < (n : ℤ) := by
    intro h
    unfold level levN at h
    split_ifs at h
    · rw [← add_div, div_lt_one (by linarith)] at h
      have : (((i n : ℤ) + j : ℤ) : ℝ) < ((n : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · rw [← add_div, div_lt_one (by linarith)] at h
      have : (((i n : ℤ) + j : ℤ) : ℝ) < ((n : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  have e2 : 0 < level closed n (i n) + ((j : ℝ) - 1) / levN closed n → 0 ≤ ((i n : ℤ) + j : ℤ) := by
    intro h
    unfold level levN at h
    split_ifs at h
    · rw [← add_div] at h
      have h := (div_pos_iff_of_pos_right (by linarith : (0 : ℝ) < n - 1)).1 h
      have : ((0 : ℤ) : ℝ) < (((i n : ℤ) + j : ℤ) : ℝ) := by push_cast; linarith
      have : (0 : ℤ) < (i n : ℤ) + j := by exact_mod_cast this
      omega
    · rw [← add_div] at h
      have h := (div_pos_iff_of_pos_right (by linarith : (0 : ℝ) < n)).1 h
      have : ((0 : ℤ) : ℝ) < (((i n : ℤ) + j : ℤ) : ℝ) := by push_cast; linarith
      have : (0 : ℤ) < (i n : ℤ) + j := by exact_mod_cast this
      omega
  exact ⟨e2 a1, e1 a2⟩

include hx

theorem cdf_atZ (j : ℤ) : ∀ᶠ n : ℕ in atTop, atZ (x n) (i n + j) ∈ Set.Icc (-1 : ℝ) 1 ∧
    cdf r (atZ (x n) (i n + j)) = level closed n (i n) + j / levN closed n := by
  filter_upwards [eventually_index hr hx₀ hi j, eventually_ge_atTop 2] with n h1 hn
  rw [atZ_of _ h1.1 h1.2]
  refine ⟨(hx n hn _).1, ?_⟩
  rw [(isNodes_iff.1 (hx n hn) _).2]
  have h2 := level_sub (closed := closed) (n := n) (i n) ((i n : ℤ) + j).toNat
  have h3 : (((((i n : ℤ) + j).toNat : ℕ)) : ℝ) = (i n : ℝ) + j := by
    have : ((((i n : ℤ) + j).toNat : ℕ) : ℤ) = (i n : ℤ) + j := Int.toNat_of_nonneg h1.1
    exact_mod_cast this
  rw [h3, add_sub_cancel_left] at h2
  linarith

theorem tendsto_atZ (j : ℤ) : Tendsto (fun n => atZ (x n) (i n + j)) atTop (𝓝 x₀) := by
  have h := cdf_atZ hr hx hx₀ hi j
  refine tendsto_of_cdf hr hx₀ (h.mono fun n hn => hn.1) ?_
  have h2 := hi.add (tendsto_div_levN' closed j)
  rw [add_zero] at h2
  exact h2.congr' (h.mono fun n hn => hn.2.symm)

theorem tendsto_gap_pos {j k : ℤ} (hjk : j < k) :
    Tendsto (fun n : ℕ => n * (Real.arccos (atZ (x n) (i n + j)) - Real.arccos (atZ (x n) (i n + k))))
      atTop (𝓝 (Real.pi * (k - j) / r x₀)) := by
  have hr0 := hr.pos x₀ hx₀
  have hjk' : (0 : ℝ) < (k : ℝ) - j := by
    have : (j : ℝ) < k := by exact_mod_cast hjk
    linarith
  have hcdf : ∀ᶠ n : ℕ in atTop, cdf r (atZ (x n) (i n + k)) - cdf r (atZ (x n) (i n + j)) =
      ((k : ℝ) - j) / levN closed n := by
    filter_upwards [cdf_atZ hr hx hx₀ hi j, cdf_atZ hr hx hx₀ hi k] with n h1 h2
    rw [h1.2, h2.2]
    ring
  have hlt : ∀ᶠ n : ℕ in atTop, atZ (x n) (i n + j) < atZ (x n) (i n + k) := by
    filter_upwards [hcdf, cdf_atZ hr hx hx₀ hi j, cdf_atZ hr hx hx₀ hi k, eventually_ge_atTop 2]
      with n h1 h2 h3 hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hN : 0 < levN closed n := by linarith [(levN_bounds closed n).1]
    refine (hr.strictMonoOn_cdf.lt_iff_lt h2.1 h3.1).1 ?_
    have : 0 < ((k : ℝ) - j) / levN closed n := by positivity
    linarith
  have h1 := tendsto_cdf_ratio hr hx₀ hlt (tendsto_atZ hr hx hx₀ hi j) (tendsto_atZ hr hx hx₀ hi k)
  have h2 := ((tendsto_div_levN closed).const_mul (Real.pi * ((k : ℝ) - j))).div h1 hr0.ne'
  rw [mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [hcdf, h1.eventually_ne hr0.ne', eventually_ge_atTop 2] with n a1 a2 hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : 0 < levN closed n := by linarith [(levN_bounds closed n).1]
  have a3 := (div_ne_zero_iff.1 a2).2
  have hpi := Real.pi_pos
  change Real.pi * ((k : ℝ) - j) * (n / levN closed n) / (Real.pi * (_ - _) / _) = _
  rw [a1]
  field_simp

/-- The limit (4.1) for the arcsine weight. -/
theorem tendsto_gram {p : ℕ → ℕ} {γ : ℝ} (hp : Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 γ))
    (hp1 : ∀ᶠ n in atTop, 1 ≤ p n) (j k : ℤ) :
    Tendsto (fun n : ℕ => (ck (p n) (Real.arccos (atZ (x n) (i n + j)))).eval
      (atZ (x n) (i n + k)) / n) atTop (𝓝 (r x₀ * tz (γ / r x₀) (j - k))) := by
  have hr0 := hr.pos x₀ hx₀
  have hθ₀ : Real.arccos x₀ ∈ Set.Ioo 0 Real.pi := by
    refine ⟨Real.arccos_pos.2 hx₀.2, lt_of_le_of_ne (Real.arccos_le_pi _) fun h => ?_⟩
    rw [Real.arccos_eq_pi] at h
    linarith [hx₀.1]
  have hθ : ∀ j : ℤ, Tendsto (fun n => Real.arccos (atZ (x n) (i n + j))) atTop
      (𝓝 (Real.arccos x₀)) := fun j =>
    (Real.continuous_arccos.tendsto _).comp (tendsto_atZ hr hx hx₀ hi j)
  have hcos : ∀ k : ℤ, ∀ᶠ n in atTop,
      Real.cos (Real.arccos (atZ (x n) (i n + k))) = atZ (x n) (i n + k) := fun k =>
    (cdf_atZ hr hx hx₀ hi k).mono fun n hn => Real.cos_arccos hn.1.1 hn.1.2
  rcases eq_or_ne j k with rfl | hjk
  · rw [sub_self, tz, ite_eq_left rfl, mul_div_cancel₀ _ hr0.ne']
    refine (tendsto_ck_diag hθ₀ (hθ j) hp hp1).congr' ?_
    filter_upwards [hcos j] with n h
    rw [h]
  · have hs : Tendsto (fun n : ℕ => n * (Real.arccos (atZ (x n) (i n + j)) -
        Real.arccos (atZ (x n) (i n + k)))) atTop (𝓝 (Real.pi * (k - j) / r x₀)) := by
      rcases hjk.lt_or_gt with h | h
      · exact tendsto_gap_pos hr hx hx₀ hi h
      · have := (tendsto_gap_pos hr hx hx₀ hi h).neg
        refine (this.congr fun n => by ring).trans (le_of_eq ?_)
        congr 1
        ring
    have hjk' : (k : ℝ) - j ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast hjk.symm
    have hpi := Real.pi_pos
    have h := (tendsto_ck hθ₀ (hθ j) (hθ k) hp hp1 hs (by positivity)).congr' (by
      filter_upwards [hcos k] with n h
      rw [h])
    refine h.trans (le_of_eq ?_)
    congr 1
    rw [tz, ite_eq_right (sub_ne_zero.2 hjk)]
    have e1 : γ * (Real.pi * (k - j) / r x₀) = -(Real.pi * (γ / r x₀) * ((j - k : ℤ) : ℝ)) := by
      push_cast
      ring
    rw [e1, Real.sin_neg]
    have h2 : (j : ℝ) - k ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast hjk
    push_cast
    rw [show Real.pi * ((k : ℝ) - j) / r x₀ = -(Real.pi * ((j : ℝ) - k) / r x₀) by ring]
    field_simp

end

end ExponentialWindow
