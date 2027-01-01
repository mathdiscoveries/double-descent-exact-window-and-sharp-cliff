/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.WindowFrame
public import ExponentialWindowDoubleDescentPolynomialRegression.UpperEnd

/-!
# Windows near the centre

In the setting of `sharp_cliff` `r = γ₊ - κ |x|^q (1 + o(1))` near the centre. In a window about a point at a small distance `u` from the
centre, of a width proportional to `1/(n u^q)`, the angles of the nodes are close to a lattice if `n u^{q+1}` is large, and for
`p ≥ γ₊ n - c' n u^q` the number of columns is still larger than its period. This gives, in the Chebyshev basis, the lower bound of Lemma 12 of the
written proof for the inner shells.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

variable {r : ℝ → ℝ} {q κ : ℝ}

/-- `r` hardly changes on a short interval, compared with its distance to the maximum. -/
theorem osc_near_center (hp : IsPeaked r) (hq : 0 < q) (hκ : 0 < κ) (hk : HasPowerPeak r q κ) {ω : ℝ} (hω : 0 < ω) :
    ∃ ε₁ > 0, ∃ δ > 0, ε₁ ≤ 1 / 4 ∧ δ ≤ 1 / 4 ∧ ∀ u, 0 < u → u ≤ ε₁ → ∀ b, u / 2 ≤ |b| → |b| ≤ u →
      κ / 2 * (u / 2) ^ q ≤ r 0 - r b ∧ ∀ y, |y - b| ≤ δ * u → |r y - r b| ≤ ω * u ^ q := by
  have hB : (0 : ℝ) < (5 / 4 : ℝ) ^ q := by positivity
  set η := min (κ / 2) (ω / (4 * (5 / 4 : ℝ) ^ q)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ₀, hδ₀, hpk⟩ := hk.bounds hη0
  have hcont : ContinuousOn (fun y : ℝ => y ^ q) (Set.Icc (1 / 4) (5 / 4)) := fun y hy =>
    (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [hy.1]))).continuousWithinAt
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hcont)
    (ω / (2 * κ)) (by positivity)
  refine ⟨min (1 / 4) (δ₀ / 2), by positivity, min (1 / 4) (δ / 2), by positivity, min_le_left _ _, min_le_left _ _,
    fun u hu hu1 b hb1 hb2 => ?_⟩
  have hu2 := hu1.trans (min_le_left _ _)
  have hu3 := hu1.trans (min_le_right _ _)
  have key : ∀ y, u / 4 ≤ |y| → |y| ≤ 5 / 4 * u → (κ - η) * |y| ^ q ≤ r 0 - r y ∧ r 0 - r y ≤ (κ + η) * |y| ^ q := by
    intro y h1 h2
    have h3 := hpk |y| (by linarith) (by linarith)
    rwa [hp.abs (abs_le.1 (by linarith : |y| ≤ 1))] at h3
  have hbu := key b (by linarith) (by linarith)
  refine ⟨?_, fun y hy => ?_⟩
  · have h1 : (u / 2) ^ q ≤ |b| ^ q := Real.rpow_le_rpow (by positivity) hb1 hq.le
    calc κ / 2 * (u / 2) ^ q ≤ (κ - η) * |b| ^ q := by
          refine mul_le_mul ?_ h1 (by positivity) ?_ <;> linarith [min_le_left (κ / 2) (ω / (4 * (5 / 4 : ℝ) ^ q))]
      _ ≤ _ := hbu.1
  · have hy1 := hy.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hu.le)
    have h1 : |y| ≤ 5 / 4 * u := by
      have := abs_add_le (y - b) b
      rw [sub_add_cancel] at this
      linarith
    have h2 : u / 4 ≤ |y| := by
      have := abs_add_le (b - y) y
      rw [sub_add_cancel, abs_sub_comm] at this
      linarith
    have hyu := key y h2 h1
    have hyb : |(|y| / u) - |b| / u| < δ := by
      rw [← sub_div, abs_div, abs_of_pos hu, div_lt_iff₀ hu]
      calc |(|y| - |b|)| ≤ |y - b| := abs_abs_sub_abs_le _ _
        _ ≤ min (1 / 4) (δ / 2) * u := hy
        _ ≤ δ / 2 * u := by gcongr; exact min_le_right _ _
        _ < δ * u := by gcongr; linarith
    have h3 := huc (|y| / u) ⟨by rw [le_div_iff₀ hu]; linarith, by rw [div_le_iff₀ hu]; linarith⟩ (|b| / u)
      ⟨by rw [le_div_iff₀ hu]; linarith, by rw [div_le_iff₀ hu]; linarith⟩ (by rw [Real.dist_eq]; exact hyb)
    rw [Real.dist_eq, Real.div_rpow (abs_nonneg _) hu.le, Real.div_rpow (abs_nonneg _) hu.le, ← sub_div, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hu q), div_lt_iff₀ (Real.rpow_pos_of_pos hu q)] at h3
    have h4 : ∀ z, u / 4 ≤ |z| → |z| ≤ 5 / 4 * u → η * |z| ^ q ≤ ω / 4 * u ^ q := by
      intro z hz1 hz2
      have h5 : |z| ^ q ≤ (5 / 4) ^ q * u ^ q := by
        rw [← Real.mul_rpow (by norm_num) hu.le]
        exact Real.rpow_le_rpow (abs_nonneg _) hz2 hq.le
      calc η * |z| ^ q ≤ ω / (4 * (5 / 4 : ℝ) ^ q) * ((5 / 4) ^ q * u ^ q) := by
            gcongr
            exact min_le_right _ _
        _ = _ := by field_simp
    have h5 := h4 y h2 h1
    have h6 := h4 b (by linarith) (by linarith)
    have h7 : κ * (ω / (2 * κ) * u ^ q) = ω / 2 * u ^ q := by field_simp
    have h8 := mul_lt_mul_of_pos_left h3 hκ
    rw [h7] at h8
    have h9 : κ * |(|y| ^ q - |b| ^ q)| = |κ * |y| ^ q - κ * |b| ^ q| := by rw [← mul_sub, abs_mul, abs_of_pos hκ]
    rw [h9] at h8
    obtain ⟨a1, a2⟩ := abs_lt.1 h8
    rw [abs_le]
    constructor <;> linarith [hyu.1, hyu.2, hbu.1, hbu.2]

/-- The angles in a window near the centre are close to a lattice. -/
theorem window_angles (hr : IsDesign r) {closed : Bool} {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : IsNodes r closed n x)
    {b ρ w : ℝ} (hbρ : |b| + ρ ≤ 1 / 2) (hrb : 1 / 2 ≤ r b) (hw : w ≤ 1 / 4) (hosc : ∀ y, |y - b| ≤ ρ → |r y - r b| ≤ w)
    {i j : Fin n} (hi : |x i - b| ≤ ρ) (hj : |x j - b| ≤ ρ) :
    |Real.arccos (x i) - Real.arccos (x j)| ≤ 4 * ρ ∧
      |Real.pi / (levN closed n * r b) * ((j : ℝ) - i) - (Real.arccos (x i) - Real.arccos (x j))| ≤ 8 * w * ρ ∧
      |((j : ℕ) : ℝ) - (i : ℕ)| ≤ 2 * n * r b * ρ := by
  have hpi := Real.pi_pos
  have hN := levN_bounds closed n
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : 0 < levN closed n := by linarith
  have hw0 : 0 ≤ w := (abs_nonneg _).trans (hosc b (by rw [sub_self, abs_zero]; exact (abs_nonneg _).trans hi))
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans hi
  wlog hij : i ≤ j generalizing i j
  · obtain ⟨h1, h2, h3⟩ := this hj hi (le_of_not_ge hij)
    refine ⟨by rw [abs_sub_comm]; exact h1, ?_, by rw [abs_sub_comm]; exact h3⟩
    rw [← abs_neg]
    convert h2 using 2
    ring
  have hmono := (nodes_spec r hr closed n hn).2 x hx
  have hxij : x i ≤ x j := hmono.monotone hij
  have hmem : ∀ {k : Fin n}, |x k - b| ≤ ρ → |x k| ≤ 1 / 2 := fun {k} h => by
    have := abs_add_le (x k - b) b
    rw [sub_add_cancel] at this
    linarith
  have hi2 := abs_le.1 (hmem hi)
  have hj2 := abs_le.1 (hmem hj)
  have hi3 := abs_le.1 hi
  have hj3 := abs_le.1 hj
  set D := Real.arccos (x i) - Real.arccos (x j) with hD
  have hD0 : 0 ≤ D := sub_nonneg.2 (Real.arccos_le_arccos hxij)
  -- the angle against the distance of the nodes
  have hD1 : D ≤ 2 * (x j - x i) := by
    rcases eq_or_lt_of_le hxij with h | h
    · rw [hD, h]; simp
    obtain ⟨c, hc, h1⟩ := exists_hasDerivAt_eq_slope Real.arccos (fun t => -(1 / √(1 - t ^ 2))) h
      Real.continuous_arccos.continuousOn fun t ht => Real.hasDerivAt_arccos (by linarith [ht.1]) (by linarith [ht.2])
    have h2 : 0 < x j - x i := by linarith
    rw [eq_div_iff h2.ne'] at h1
    have h3 : D = 1 / √(1 - c ^ 2) * (x j - x i) := by rw [hD]; linarith
    rw [h3]
    refine mul_le_mul_of_nonneg_right ?_ h2.le
    have h4 : (1 / 2 : ℝ) ≤ √(1 - c ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [hc.1, hc.2]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hD2 : D ≤ 4 * ρ := by linarith [hi3.1, hj3.2]
  have hint : ∀ t ∈ Set.Icc (x i) (x j), |r t - r b| ≤ w := fun t ht => hosc t (by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hi3.1, hj3.2])
  have hlev : cdf r (x j) - cdf r (x i) = ((j : ℝ) - i) / levN closed n := by
    have h1 := (hx i).2
    have h2 := (hx j).2
    rw [cdf, cdf, h1, h2, level_sub]
  have h1 := cdf_sub_le hr (hx i).1.1 hxij (hx j).1.2 (M := r b + w) fun t ht => by linarith [(abs_le.1 (hint t ht)).2]
  have h2 := le_cdf_sub hr (hx i).1.1 hxij (hx j).1.2 (M := r b - w) fun t ht => by linarith [(abs_le.1 (hint t ht)).1]
  rw [hlev] at h1 h2
  rw [← hD] at h1 h2
  have hrb0 : 0 < r b := by linarith
  set d := ((j : ℝ) - i) / levN closed n with hd
  have hd0 : 0 ≤ d := div_nonneg (by have : ((i : ℕ) : ℝ) ≤ (j : ℕ) := by exact_mod_cast hij
                                     linarith) hN0.le
  have hdN : ((j : ℝ) - i) = d * levN closed n := by rw [hd, div_mul_cancel₀ _ hN0.ne']
  refine ⟨by rw [abs_of_nonneg hD0]; exact hD2, ?_, ?_⟩
  · have e1 : Real.pi / (levN closed n * r b) * ((j : ℝ) - i) - D = (Real.pi * d - r b * D) / r b := by
      rw [hdN]; field_simp
    rw [e1, abs_div, abs_of_pos hrb0, div_le_iff₀ hrb0]
    have h3 : Real.pi * d ≤ (r b + w) * D := by
      have := mul_le_mul_of_nonneg_left h1 hpi.le
      calc Real.pi * d ≤ Real.pi * ((r b + w) * (D / Real.pi)) := this
        _ = _ := by field_simp
    have h4 : (r b - w) * D ≤ Real.pi * d := by
      have := mul_le_mul_of_nonneg_left h2 hpi.le
      calc (r b - w) * D = Real.pi * ((r b - w) * (D / Real.pi)) := by field_simp
        _ ≤ _ := this
    have h5 : w * D ≤ w * (4 * ρ) := mul_le_mul_of_nonneg_left hD2 hw0
    have h6 : w * (4 * ρ) ≤ 8 * w * ρ * r b := by nlinarith [mul_nonneg hw0 hρ0]
    rw [add_mul] at h3
    rw [sub_mul] at h4
    rw [abs_le]
    constructor <;> linarith
  · rw [hdN, abs_of_nonneg (mul_nonneg hd0 hN0.le)]
    have h3 : d ≤ (r b + w) * (4 * ρ / Real.pi) := h1.trans (by gcongr)
    have h4 : (r b + w) * (4 * ρ / Real.pi) ≤ 2 * r b * ρ := by
      rw [mul_div_assoc', div_le_iff₀ hpi]
      have h5 : (r b + w) * (4 * ρ) ≤ (3 / 2 * r b) * (4 * ρ) := by
        refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      nlinarith [Real.pi_gt_three, mul_nonneg hrb0.le hρ0]
    calc d * levN closed n ≤ (2 * r b * ρ) * n := mul_le_mul (h3.trans h4) hN.2 hN0.le (by positivity)
      _ = _ := by ring

theorem arccos_mem_quarter {y : ℝ} (hy : |y| ≤ 1 / 2) : Real.arccos y ∈ Set.Icc (Real.pi / 4) (3 * Real.pi / 4) := by
  have hpi := Real.pi_pos
  have h1 : (1 / 2 : ℝ) ≤ √2 / 2 := by
    have : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
    linarith
  have h2 : ∀ {z : ℝ}, z ≤ 1 / 2 → Real.pi / 4 ≤ Real.arccos z := fun {z} hz => by
    have h3 := Real.arccos_le_arccos (hz.trans h1)
    rwa [← Real.cos_pi_div_four, Real.arccos_cos (by positivity) (by linarith)] at h3
  obtain ⟨h4, h5⟩ := abs_le.1 hy
  have h6 := h2 (z := -y) (by linarith)
  rw [Real.arccos_neg] at h6
  exact ⟨h2 h5, by linarith⟩

theorem card_le_of_dist {n : ℕ} {S : Finset (Fin n)} {i₀ : Fin n} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i ∈ S, |((i : ℕ) : ℝ) - (i₀ : ℕ)| ≤ t) : (S.card : ℝ) ≤ 2 * t + 1 := by
  have h2 : S.image (fun i : Fin n => ((i : ℕ) : ℤ)) ⊆ Finset.Icc ⌈((i₀ : ℕ) : ℝ) - t⌉ ⌊((i₀ : ℕ) : ℝ) + t⌋ := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
    have h3 := abs_le.1 (h i hi)
    exact Finset.mem_Icc.2 ⟨Int.ceil_le.2 (by push_cast; linarith [h3.1]), Int.le_floor.2 (by push_cast; linarith [h3.2])⟩
  have h4 := Finset.card_le_card h2
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa [Fin.ext_iff] using h), Int.card_Icc] at h4
  have h6 := Int.floor_le (((i₀ : ℕ) : ℝ) + t)
  have h7 := Int.le_ceil (((i₀ : ℕ) : ℝ) - t)
  set a := ⌊((i₀ : ℕ) : ℝ) + t⌋ with ha
  set b := ⌈((i₀ : ℕ) : ℝ) - t⌉ with hb
  have h5 : ((a + 1 - b).toNat : ℝ) ≤ 2 * t + 1 := by
    rcases le_total 0 (a + 1 - b) with h9 | h9
    · have h10 : ((a + 1 - b).toNat : ℤ) = a + 1 - b := Int.toNat_of_nonneg h9
      have h11 : ((a + 1 - b).toNat : ℝ) = ((a + 1 - b : ℤ) : ℝ) := by exact_mod_cast h10
      rw [h11]
      push_cast
      linarith
    · rw [Int.toNat_of_nonpos h9]
      push_cast
      linarith
  exact le_trans (by exact_mod_cast h4) h5

theorem lattice_error_le {p ε C G n T : ℝ} (hC : 0 < C) (hG : 0 < G) (hn : 0 < n) (hp0 : 0 ≤ p) (hε : 0 ≤ ε)
    (hp : p ≤ G * n) (hT0 : 0 ≤ T) (hεn : ε * n ≤ 8 * T) (hT : T ≤ √(1 / (64 * 64 * G ^ 2 * C))) :
    p ^ 2 * (C * n) * ε ^ 2 ≤ n / 64 := by
  have h2 : p * ε ≤ G * (8 * T) := by
    calc p * ε ≤ G * n * ε := by gcongr
      _ = G * (ε * n) := by ring
      _ ≤ _ := by gcongr
  have h4 : T ^ 2 ≤ 1 / (64 * 64 * G ^ 2 * C) := by
    rw [← Real.sq_sqrt (show 0 ≤ 1 / (64 * 64 * G ^ 2 * C) by positivity)]
    exact pow_le_pow_left₀ hT0 hT 2
  calc p ^ 2 * (C * n) * ε ^ 2 = C * n * (p * ε) ^ 2 := by ring
    _ ≤ C * n * (G * (8 * T)) ^ 2 := by gcongr
    _ = C * n * G ^ 2 * 64 * T ^ 2 := by ring
    _ ≤ C * n * G ^ 2 * 64 * (1 / (64 * 64 * G ^ 2 * C)) := by gcongr
    _ = n / 64 := by field_simp

/-- The lower bound for one window, with the oscillation `w` of `r` in it as a parameter. -/
theorem window_core (hr : IsDesign r) {closed : Bool} {n : ℕ} (hn : 2 ≤ n) (hn100 : (100 : ℝ) ≤ n) {x : Fin n → ℝ}
    (hx : IsNodes r closed n x) {b ρ w G C T : ℝ} (hbρ : |b| + ρ ≤ 1 / 2) (hρ0 : 0 ≤ ρ) (hrb : 3 / 4 ≤ r b) (hrG : r b + 1 ≤ G)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 4) (hosc : ∀ y, |y - b| ≤ ρ → |r y - r b| ≤ w) (hρr : ρ * (1024 * r b) ≤ 1) (hC : 0 < C)
    (hT0 : 0 ≤ T) (hwT : w * ρ * n ≤ T) (hT : T ≤ √(1 / (64 * 64 * G ^ 2 * C)))
    (hup : ∀ p : ℕ, n ≤ 2 * p → (p : ℝ) ≤ G * n → ∀ (S : Finset (Fin n)) (u : Fin n → ℝ),
      ∑ k ∈ Finset.range p, (if k = 0 then 1 else 2) * expSq S u (fun i => Real.arccos (x i)) k ≤ C * n * ∑ i ∈ S, u i ^ 2)
    {p : ℕ} (hp : levN closed n * r b + 1 ≤ p) (v : Fin n → ℝ) :
    (n / 32 : ℝ) * ∑ i ∈ Finset.univ.filter (fun i => |x i - b| ≤ ρ), v i ^ 2 ≤
      ∑ k ∈ Finset.range p, (if k = 0 then 1 else 2) *
        (∑ i ∈ Finset.univ.filter (fun i => |x i - b| ≤ ρ), v i * Real.cos (k * Real.arccos (x i))) ^ 2 := by
  have hpi := Real.pi_pos
  have hn0 : (0 : ℝ) < n := by linarith
  have hang := fun {i j : Fin n} => window_angles hr hn hx (b := b) (ρ := ρ) (w := w) hbρ (by linarith) hw1 hosc (i := i) (j := j)
  set S := Finset.univ.filter (fun i => |x i - b| ≤ ρ) with hS
  have hSm : ∀ i ∈ S, |x i - b| ≤ ρ := fun i hi => (Finset.mem_filter.1 hi).2
  rcases S.eq_empty_or_nonempty with hSe | ⟨i₀, hi₀⟩
  · rw [hSe]; simp
  have hN := levN_bounds closed n
  set N := levN closed n with hNd
  have hN0 : 0 < N := by linarith
  have hrb0 : 0 < r b := by linarith
  set h := Real.pi / (N * r b) with hh
  have hh0 : 0 < h := by positivity
  set p₀ := ⌊N * r b⌋₊ + 1 with hp₀
  have hp01 : N * r b < p₀ := by rw [hp₀]; push_cast; exact Nat.lt_floor_add_one _
  have hp02 : (p₀ : ℝ) ≤ N * r b + 1 := by rw [hp₀]; push_cast; linarith [Nat.floor_le (show 0 ≤ N * r b by positivity)]
  have hNr2 : 3 / 4 * (n - 1) ≤ N * r b := by nlinarith [hN.1]
  have hpp : p₀ ≤ p := by
    have : (p₀ : ℝ) ≤ p := by linarith
    exact_mod_cast this
  have hpΓ : (p₀ : ℝ) ≤ G * n := by
    have h1 : N * r b ≤ n * r b := by gcongr; exact hN.2
    have h2 : (r b + 1) * n ≤ G * n := by gcongr
    linarith
  have hnp0 : n ≤ 2 * p₀ := by
    have : (n : ℝ) ≤ 2 * p₀ := by linarith
    exact_mod_cast this
  -- the error of the lattice
  set ε := 8 * w * ρ with hε
  have hε0 : 0 ≤ ε := by positivity
  have hcardR : (S.card : ℝ) ≤ n / 64 := by
    have h1 : (S.card : ℝ) ≤ 4 * n * r b * ρ + 1 := by
      have h2 := card_le_of_dist (S := S) (i₀ := i₀) (t := 2 * n * r b * ρ) (by positivity)
        fun i hi => (hang (hSm i₀ hi₀) (hSm i hi)).2.2
      linarith
    have h2 : 4 * n * r b * ρ ≤ n / 64 * (1 / 4) := by
      calc 4 * n * r b * ρ = n / 256 * (ρ * (1024 * r b)) := by ring
        _ ≤ n / 256 * 1 := by gcongr
        _ = _ := by ring
    linarith
  have hkey := window_lower S v (fun i => Real.arccos (x i)) (fun i => -((i : ℕ) : ℤ))
    (fun i _ j _ hij => by simpa [Fin.ext_iff] using hij) (ϑ₀ := Real.arccos (x i₀) + h * (i₀ : ℕ)) (h := h) (ε := ε)
    (U := C * n) hh0 ?_ (p₀ := p₀) (p := p) (by omega) hpp ?_ ?_ ?_ (by positivity) ?_
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hkey
    have h1 : (p₀ : ℝ) ^ 2 * (C * n) * ε ^ 2 ≤ n / 64 := by
      refine lattice_error_le hC (by linarith : 0 < G) hn0 (Nat.cast_nonneg _) hε0 hpΓ hT0 ?_ hT
      calc ε * n = 8 * (w * ρ * n) := by rw [hε]; ring
        _ ≤ 8 * T := by gcongr
    linarith
  · intro i hi j hj
    have h1 := hang (hSm i hi) (hSm j hj)
    have h2 : h * |((-((i : ℕ) : ℤ) : ℤ) : ℝ) - ((-((j : ℕ) : ℤ) : ℤ) : ℝ)| = |h * (((j : ℕ) : ℝ) - (i : ℕ))| := by
      rw [abs_mul, abs_of_pos hh0]
      congr 2
      push_cast
      ring
    rw [h2]
    have h3 := abs_sub_abs_le_abs_sub (h * (((j : ℕ) : ℝ) - (i : ℕ))) (Real.arccos (x i) - Real.arccos (x j))
    have h4 : 8 * w * ρ ≤ 2 * ρ := by nlinarith
    have h5 : ρ ≤ 1 / 2 := by linarith [abs_nonneg b]
    linarith [h1.1, h1.2.1, Real.pi_gt_three]
  · have e1 : (2 * p₀ - 1) * h - 2 * Real.pi = (2 * p₀ - 1 - 2 * (N * r b)) * h := by
      rw [hh]; field_simp
    rw [e1, abs_mul, abs_of_pos hh0]
    refine mul_le_of_le_one_left hh0.le ?_
    rw [abs_le]
    constructor <;> linarith
  · intro i hi
    have h1 := (hang (hSm i hi) (hSm i₀ hi₀)).2.1
    refine le_trans (le_of_eq ?_) h1
    congr 1
    push_cast
    ring
  · intro v
    exact hup p₀ hnp0 hpΓ S v
  · intro i hi
    have h1 := hSm i hi
    have h2 : |x i| ≤ 1 / 2 := by
      have := abs_add_le (x i - b) b
      rw [sub_add_cancel] at this
      linarith
    exact arccos_mem_quarter h2


/-- Lemma 12 of the written proof, for windows near the centre: the cosine sums control the data on
the nodes of one window. -/
theorem exists_inner_window (hr : IsDesign r) (hp : IsPeaked r) (hq : 0 < q) (hκ : 0 < κ) (hk : HasPowerPeak r q κ) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ β : ℝ, 0 < β → ∀ R : ℝ, 0 < R → ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ 1 / 4 ∧
      ∃ A : ℝ, 0 < A ∧ ∀ (closed : Bool) (n : ℕ), 2 ≤ n → ∀ x : Fin n → ℝ,
      IsNodes r closed n x → ∀ u, 0 < u → u ≤ ε₁ → A ≤ n * u ^ (q + 1) → ∀ b, u / 2 ≤ |b| → |b| ≤ u → ∀ ρ, 0 ≤ ρ →
        ρ * (β * n * u ^ q) ≤ R → ∀ p : ℕ, r 0 * n - c' * (n * u ^ q) ≤ p → ∀ v : Fin n → ℝ,
          (n / 32 : ℝ) * ∑ i ∈ Finset.univ.filter (fun i => |x i - b| ≤ ρ), v i ^ 2 ≤
            ∑ k ∈ Finset.range p, (if k = 0 then 1 else 2) *
              (∑ i ∈ Finset.univ.filter (fun i => |x i - b| ≤ ρ), v i * Real.cos (k * Real.arccos (x i))) ^ 2 := by
  have hpi := Real.pi_pos
  have h01 : 1 < r 0 := (hp.lt_one_lt hr).2
  obtain ⟨C, hC, hup⟩ := exists_upper_frame hr (r 0 + 1)
  set cg := κ / 2 * (1 / 2) ^ q with hcg
  have hcg0 : 0 < cg := by positivity
  refine ⟨cg / 2, by positivity, fun β hβ R hR => ?_⟩
  -- the admissible oscillation
  set ω := min (1 / 4) (√(1 / (64 * 64 * (r 0 + 1) ^ 2 * C)) * β / R) with hω
  have hω0 : 0 < ω := by positivity
  obtain ⟨ε₁, hε₁, δ, hδ, hε4, hδ4, hosc⟩ := osc_near_center hp hq hκ hk hω0
  obtain ⟨ε₂, hε₂, hε2⟩ : ∃ ε₂ > 0, ∀ y, |y| < ε₂ → 3 / 4 ≤ r y := by
    have h1 : ContinuousAt r 0 := hr.continuousOn.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
    obtain ⟨ε₂, h2, h3⟩ := Metric.eventually_nhds_iff.1 (h1.eventually (lt_mem_nhds (show (3 / 4 : ℝ) < r 0 by linarith)))
    exact ⟨ε₂, h2, fun y hy => (h3 (by rwa [Real.dist_eq, sub_zero])).le⟩
  refine ⟨min ε₁ (ε₂ / 2), by positivity, (min_le_left _ _).trans hε4,
    max (R / (β * δ)) (max (2 / cg) (max 100 (1024 * r 0 * R / β))), by positivity, ?_⟩
  intro closed n hn x hx u hu hu1 hA b hb1 hb2 ρ hρ0 hρ p hp1 v
  have hu2 := hu1.trans (min_le_left _ _)
  have hu3 := hu1.trans (min_le_right _ _)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have huq : 0 < u ^ q := Real.rpow_pos_of_pos hu q
  have hu4 : u ≤ 1 := by linarith
  have huq1 : u ^ (q + 1) = u ^ q * u := Real.rpow_add_one hu.ne' q
  have hA1 := (le_max_left _ _).trans hA
  have hA2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hA
  have hA3 := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hA
  have hA4 := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hA
  have hAq : n * u ^ (q + 1) ≤ n * u ^ q := by
    rw [huq1]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right huq.le hu4) hn0.le
  have huq2 : u ^ q ≤ 1 := Real.rpow_le_one hu.le hu4 hq.le
  have hAn : n * u ^ q ≤ n := mul_le_of_le_one_right hn0.le huq2
  have hnuq : 0 < n * u ^ q := by positivity
  -- the width of the window
  have hρ1 : ρ ≤ δ * u := by
    rw [huq1, div_le_iff₀ (by positivity)] at hA1
    refine le_of_mul_le_mul_right (hρ.trans (hA1.trans (le_of_eq ?_))) (show 0 < β * n * u ^ q by positivity)
    ring
  have hρ2 : ρ ≤ u / 4 := hρ1.trans (by nlinarith)
  obtain ⟨hgap, hosc'⟩ := hosc u hu hu2 b hb1 hb2
  have hgap' : cg * u ^ q ≤ r 0 - r b := by
    refine le_trans (le_of_eq ?_) hgap
    rw [hcg, Real.div_rpow hu.le (by norm_num), Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow]
    ring
  have hrb := hε2 b (by linarith)
  have hrb1 : r b ≤ r 0 := by linarith [mul_nonneg hcg0.le huq.le]
  have hn100 : (100 : ℝ) ≤ n := hA3.trans (hAq.trans hAn)
  have hN := levN_bounds closed n
  have hrb0 : 0 < r b := by linarith
  have hρn : ρ * (n * u ^ q) ≤ R / β := by
    rw [le_div_iff₀ hβ]
    calc ρ * (n * u ^ q) * β = ρ * (β * n * u ^ q) := by ring
      _ ≤ R := hρ
  refine window_core hr hn hn100 hx (b := b) (ρ := ρ) (w := ω * u ^ q) (G := r 0 + 1) (C := C) (T := ω * R / β)
    (by linarith) hρ0 hrb (by linarith) (by positivity) ((mul_le_of_le_one_right hω0.le huq2).trans (min_le_left _ _))
    (fun y hy => hosc' y (hy.trans hρ1)) ?_ hC (by positivity) ?_ ?_ (fun p h1 h2 S u => hup closed n hn x hx p h1 h2 S u) ?_ v
  · have h4 : 1024 * r 0 * R / β ≤ n * u ^ q := hA4.trans hAq
    have h6 : ρ * (1024 * r 0) * (R / β) ≤ 1 * (R / β) := by
      calc ρ * (1024 * r 0) * (R / β) = ρ * (1024 * r 0 * R / β) := by ring
        _ ≤ ρ * (n * u ^ q) := by gcongr
        _ ≤ 1 * (R / β) := by rw [one_mul]; exact hρn
    refine le_trans ?_ (le_of_mul_le_mul_right h6 (by positivity))
    gcongr
  · calc ω * u ^ q * ρ * n = ω * (ρ * (n * u ^ q)) := by ring
      _ ≤ ω * (R / β) := by gcongr
      _ = ω * R / β := by ring
  · rw [div_le_iff₀ hβ, ← le_div_iff₀ hR]
    exact min_le_right _ _
  · have h1 : levN closed n * r b ≤ n * r b := by gcongr; exact hN.2
    have h2 : n * r b ≤ n * (r 0 - cg * u ^ q) := by gcongr; linarith
    have h3 : 2 ≤ cg * (n * u ^ q) := by
      have := hA2.trans hAq
      rwa [div_le_iff₀ hcg0, mul_comm] at this
    have h4 : n * (r 0 - cg * u ^ q) = r 0 * n - cg * (n * u ^ q) := by ring
    linarith

end

end ExponentialWindow
