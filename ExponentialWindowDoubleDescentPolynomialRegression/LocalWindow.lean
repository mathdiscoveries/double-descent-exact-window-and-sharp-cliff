/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.BoxQuadrature
public import ExponentialWindowDoubleDescentPolynomialRegression.TrigBernstein
public import ExponentialWindowDoubleDescentPolynomialRegression.Growth

/-!
# Null polynomials against waves in a short window

Let `g(cos θ)` vanish at every point `θ` near `θ₀` at which the phase `S θ` is an integer, let `S` be close
to its linear part on short intervals, and let `g(cos z)` have bounded growth off the real axis. The file
bounds the integral of `g(cos θ)` against a sum of consecutive waves `e^{2π i (ξ + j) S θ}` and a Gaussian
window centred at a point `x`. This is the local functional in the proof of Lemma 6 of the written proof.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

/-- The sum of the `J₀` consecutive waves with the frequencies `ξ, ..., ξ + J₀ - 1` at the phase `s`. -/
def wsum (ξ : ℝ) (J₀ : ℕ) (s : ℝ) : ℂ := ∑ j ∈ Finset.range J₀, wave (ξ + j) s

theorem continuous_wave (ζ : ℝ) : Continuous (wave ζ) := by
  unfold wave
  fun_prop

theorem continuous_wsum (ξ : ℝ) (J₀ : ℕ) : Continuous (wsum ξ J₀) :=
  continuous_finsetSum _ fun j _ => continuous_wave _

theorem norm_wsum_le (ξ : ℝ) (J₀ : ℕ) (s : ℝ) : ‖wsum ξ J₀ s‖ ≤ J₀ := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_wave]

theorem norm_wave_sub_le (ζ s s' : ℝ) : ‖wave ζ s - wave ζ s'‖ ≤ 2 * Real.pi * |ζ| * |s - s'| := by
  have h : wave ζ s - wave ζ s' =
      wave ζ s' * (Complex.exp (Complex.I * ((2 * Real.pi * ζ * (s - s') : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, wave, wave, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, norm_wave, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]

theorem norm_wsum_sub_le {ξ : ℝ} {J₀ : ℕ} (hξ : ∀ j : ℕ, j ≤ J₀ → |ξ + j| ≤ J₀ + 1) (s s' : ℝ) :
    ‖wsum ξ J₀ s - wsum ξ J₀ s'‖ ≤ J₀ * (2 * Real.pi * (J₀ + 1) * |s - s'|) := by
  unfold wsum
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (2 * Real.pi * (J₀ + 1) * |s - s'|)
    fun j hj => ?_).trans (le_of_eq (by simp)))
  refine (norm_wave_sub_le _ _ _).trans ?_
  have := hξ j (Finset.mem_range.1 hj).le
  gcongr

/-- The data of the local estimate: a polynomial `g`, a phase `S` with the slope `κ`, the interval of
radius `ρ` about `θ₀`, the bounds `κ₀ ≤ κ ≤ κ₁` for the slope, the error `η` of the linear phase at the
distance `W`, the width `τ` of the Gaussian window, and the growth `A e^{G |y|}` of `g(cos z)`. -/
structure Win (g : ℝ[X]) (S κ : ℝ → ℝ) (θ₀ ρ κ₀ κ₁ η τ W A G : ℝ) : Prop where
  rho : 0 < ρ
  k0 : 0 < κ₀
  k01 : κ₀ ≤ κ₁
  tau : 0 < τ
  tauW : 2 * τ ≤ W
  W1 : 8 * W ≤ ρ
  W2 : 8 ≤ κ₀ * W
  tk : 1 ≤ 2 * τ * κ₀
  eta0 : 0 ≤ η
  eta : η ≤ κ₀ / (2 * κ₁)
  A0 : 0 ≤ A
  G0 : 0 ≤ G
  edge0 : 1 / (2 * κ₁) ≤ θ₀ - ρ
  edge1 : θ₀ + ρ + 1 / (2 * κ₁) ≤ Real.pi
  cont : Continuous S
  inc : ∀ x y, |x - θ₀| ≤ ρ → |y - θ₀| ≤ ρ → x ≤ y → κ₀ * (y - x) ≤ S y - S x ∧ S y - S x ≤ κ₁ * (y - x)
  slope : ∀ x, |x - θ₀| ≤ ρ → κ₀ ≤ κ x ∧ κ x ≤ κ₁
  lin : ∀ x t, |x - θ₀| ≤ ρ / 2 → |t| ≤ W → |S (x + t) - S x - κ x * t| ≤ η
  zero : ∀ y, |y - θ₀| ≤ ρ → (∃ j : ℤ, S y = j) → trv g y = 0
  grow : ∀ t y, |t - θ₀| ≤ ρ → |y| ≤ ρ → ‖cval g t y‖ ≤ A * Real.exp (G * |y|)

variable {g : ℝ[X]} {S κ : ℝ → ℝ} {θ₀ ρ κ₀ κ₁ η τ W A G : ℝ} (hw : Win g S κ θ₀ ρ κ₀ κ₁ η τ W A G)

/-- The integers between the values of the phase at the ends of the interval. -/
def phaseInts (S : ℝ → ℝ) (θ₀ ρ : ℝ) : Finset ℤ := Finset.Icc ⌈S (θ₀ - ρ)⌉ ⌊S (θ₀ + ρ)⌋

include hw in
/-- The points with integer phase. -/
theorem Win.exists_points : ∃ Y : ℤ → ℝ, (∀ j ∈ phaseInts S θ₀ ρ, |Y j - θ₀| ≤ ρ ∧ S (Y j) = j) ∧
    ∀ i ∈ phaseInts S θ₀ ρ, ∀ j ∈ phaseInts S θ₀ ρ, i ≠ j → 1 / κ₁ ≤ |Y i - Y j| := by
  have hr := hw.rho
  have hk1 : 0 < κ₁ := hw.k0.trans_le hw.k01
  have h : ∀ j : ℤ, ∃ y, j ∈ phaseInts S θ₀ ρ → |y - θ₀| ≤ ρ ∧ S y = j := fun j => by
    by_cases hj : j ∈ phaseInts S θ₀ ρ
    · obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
      obtain ⟨y, hy, hy2⟩ := intermediate_value_Icc (by linarith : θ₀ - ρ ≤ θ₀ + ρ) hw.cont.continuousOn
        (⟨Int.ceil_le.1 h1, Int.le_floor.1 h2⟩ : (j : ℝ) ∈ Set.Icc (S (θ₀ - ρ)) (S (θ₀ + ρ)))
      exact ⟨y, fun _ => ⟨abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩, hy2⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose Y hY using h
  refine ⟨Y, hY, ?_⟩
  have key : ∀ i ∈ phaseInts S θ₀ ρ, ∀ j ∈ phaseInts S θ₀ ρ, i < j → 1 / κ₁ ≤ |Y i - Y j| := by
    intro i hi j hj hij
    obtain ⟨a1, a2⟩ := hY i hi
    obtain ⟨b1, b2⟩ := hY j hj
    have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    rw [div_le_iff₀ hk1]
    rcases le_total (Y i) (Y j) with h | h
    · have := (hw.inc _ _ a1 b1 h).2
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      nlinarith
    · have := (hw.inc _ _ b1 a1 h).1
      nlinarith [mul_nonneg hw.k0.le (sub_nonneg.2 h)]
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i hi j hj h
  · rw [abs_sub_comm]
    exact key j hj i hi h

/-- The bound for the sum over the points of the window centred at `x`. -/
def nodeBound (g : ℝ[X]) (S : ℝ → ℝ) (θ₀ ρ κ₀ κ₁ η W : ℝ) (Y : ℤ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ phaseInts S θ₀ ρ, Set.indicator (Set.Icc (Y j - 2 * W) (Y j + 2 * W))
    (fun _ => η / κ₀ * trM g (1 / (2 * κ₁)) (Y j)) x

include hw in
/-- The sum over the points at which the linear phase is an integer. -/
theorem Win.node_sum_le {Y : ℤ → ℝ} (hY : ∀ j ∈ phaseInts S θ₀ ρ, |Y j - θ₀| ≤ ρ ∧ S (Y j) = j)
    {x : ℝ} (hx : |x - θ₀| ≤ ρ / 2) {k : ℕ} (hk : (k + 1) / κ x ≤ W) :
    ∑ i ∈ Finset.range (2 * k + 1), |trv g (x + (i - k - Int.fract (S x)) / κ x)| ≤
      nodeBound g S θ₀ ρ κ₀ κ₁ η W Y x := by
  have hr := hw.rho
  have hk0 := hw.k0
  have hk1 : 0 < κ₁ := hk0.trans_le hw.k01
  have hW0 : 0 < W := by linarith [hw.tau, hw.tauW]
  have hW1 := hw.W1
  have hxρ : |x - θ₀| ≤ ρ := by linarith
  have hκ := (hw.slope x hxρ).1
  have hκ0 : 0 < κ x := hk0.trans_le hκ
  have hd0 := Int.fract_nonneg (S x)
  have hd1 := Int.fract_lt_one (S x)
  set d := Int.fract (S x) with hd
  have hη : η / κ₀ ≤ 1 / (2 * κ₁) := by
    rw [div_le_iff₀ hk0]
    refine hw.eta.trans (le_of_eq (by ring))
  have hη2 : 1 / (2 * κ₁) ≤ W := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hw.k01 hW0.le
    linarith [hw.W2]
  set jj : ℕ → ℤ := fun i => ⌊S x⌋ + i - k with hjj
  have hdS : S x = ⌊S x⌋ + d := (Int.floor_add_fract (S x)).symm
  have hF0 : ∀ j, 0 ≤ η / κ₀ * trM g (1 / (2 * κ₁)) (Y j) := fun j =>
    mul_nonneg (div_nonneg hw.eta0 hk0.le) (trM_nonneg g (by positivity) _)
  have key : ∀ i ∈ Finset.range (2 * k + 1), jj i ∈ phaseInts S θ₀ ρ ∧
      |trv g (x + (i - k - d) / κ x)| ≤ Set.indicator (Set.Icc (Y (jj i) - 2 * W) (Y (jj i) + 2 * W))
        (fun _ => η / κ₀ * trM g (1 / (2 * κ₁)) (Y (jj i))) x := by
    intro i hi
    have hi1 : (i : ℝ) ≤ 2 * k := by
      have := Finset.mem_range.1 hi
      exact_mod_cast (by omega : i ≤ 2 * k)
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    set t := (i - k - d) / κ x with ht
    have htW : |t| ≤ W := by
      refine le_trans ?_ hk
      rw [ht, abs_div, abs_of_pos hκ0]
      refine div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hκ0.le
    have h1 := abs_le.1 (hw.lin x t hx htW)
    have h2 : S x + κ x * t = jj i := by
      rw [ht, hjj, mul_div_cancel₀ _ hκ0.ne']
      push_cast
      linarith
    have h3 : |S (x + t) - jj i| ≤ η := by
      rw [← h2, abs_le]
      constructor <;> linarith
    have h3' := abs_le.1 h3
    have hx' := abs_le.1 hx
    have ht' := abs_le.1 htW
    have h4 : |x + t - θ₀| ≤ ρ := abs_le.2 ⟨by linarith, by linarith⟩
    have hηW : η ≤ κ₀ * W := by
      have := (div_le_iff₀ hk0).1 (hη.trans hη2)
      linarith
    have hmem : jj i ∈ phaseInts S θ₀ ρ := by
      refine Finset.mem_Icc.2 ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩
      · have h5 := (hw.inc (θ₀ - ρ) (x + t) (by rw [abs_le]; constructor <;> linarith) h4
          (by linarith)).1
        have h6 : κ₀ * W ≤ κ₀ * (x + t - (θ₀ - ρ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hk0.le
          linarith
        linarith
      · have h5 := (hw.inc (x + t) (θ₀ + ρ) h4 (by rw [abs_le]; constructor <;> linarith)
          (by linarith)).1
        have h6 : κ₀ * W ≤ κ₀ * (θ₀ + ρ - (x + t)) := by
          refine mul_le_mul_of_nonneg_left ?_ hk0.le
          linarith
        linarith
    refine ⟨hmem, ?_⟩
    obtain ⟨b1, b2⟩ := hY _ hmem
    have h7 : |x + t - Y (jj i)| ≤ η / κ₀ := by
      rw [le_div_iff₀ hk0]
      rw [← b2] at h3'
      rcases le_total (x + t) (Y (jj i)) with h | h
      · have := (hw.inc _ _ h4 b1 h).1
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have := (hw.inc _ _ b1 h4 h).1
        rw [abs_of_nonneg (by linarith)]
        linarith
    have h8 := abs_trv_le g (δ := 1 / (2 * κ₁)) (by positivity) (hw.zero _ b1 ⟨_, b2⟩) (h7.trans hη)
    have h9 := abs_le.1 (h7.trans (hη.trans hη2))
    have h10 : x ∈ Set.Icc (Y (jj i) - 2 * W) (Y (jj i) + 2 * W) :=
      ⟨by linarith [ht'.1, ht'.2, h9.1, h9.2], by linarith [ht'.1, ht'.2, h9.1, h9.2]⟩
    rw [Set.indicator_of_mem h10]
    exact h8.trans (mul_le_mul_of_nonneg_right h7 (trM_nonneg g (by positivity) _))
  have hinj : Set.InjOn jj (Finset.range (2 * k + 1)) := by
    intro a _ b _ h
    simp only [hjj] at h
    omega
  calc _ ≤ ∑ i ∈ Finset.range (2 * k + 1), Set.indicator (Set.Icc (Y (jj i) - 2 * W) (Y (jj i) + 2 * W))
        (fun _ => η / κ₀ * trM g (1 / (2 * κ₁)) (Y (jj i))) x := Finset.sum_le_sum fun i hi => (key i hi).2
    _ = ∑ j ∈ (Finset.range (2 * k + 1)).image jj, Set.indicator (Set.Icc (Y j - 2 * W) (Y j + 2 * W))
        (fun _ => η / κ₀ * trM g (1 / (2 * κ₁)) (Y j)) x :=
      (Finset.sum_image (f := fun j => Set.indicator (Set.Icc (Y j - 2 * W) (Y j + 2 * W))
        (fun _ => η / κ₀ * trM g (1 / (2 * κ₁)) (Y j)) x) hinj).symm
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => Set.indicator_nonneg (fun _ _ => hF0 j) _
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      exact (key i hi).1

/-- The Gaussian window of width `τ`. -/
def gwin (τ t : ℝ) : ℝ := Real.exp (-(t ^ 2 / τ ^ 2))

theorem continuous_gwin (τ : ℝ) : Continuous (gwin τ) := by
  unfold gwin
  fun_prop

theorem gwin_pos (τ t : ℝ) : 0 < gwin τ t := Real.exp_pos _

include hw in
/-- The integral over the window centred at `x`, with the true phase. -/
theorem Win.point_le {Y : ℤ → ℝ} (hY : ∀ j ∈ phaseInts S θ₀ ρ, |Y j - θ₀| ≤ ρ ∧ S (Y j) = j)
    {ξ H P : ℝ} {J₀ : ℕ} (hξ1 : ξ - 1 ≤ -H) (hξ2 : H ≤ ξ + J₀) (hξm : ∀ j : ℕ, j ≤ J₀ → |ξ + j| ≤ J₀ + 1)
    {x : ℝ} (hx : |x - θ₀| ≤ ρ / 2)
    (hP1 : A * Real.exp (1 + G * τ - 2 * Real.pi * κ x * H * τ) ≤ P)
    (hP2 : A * Real.exp (1 + G * τ + 2 * Real.pi * κ₁ * (J₀ + 1) * τ - (W / (2 * τ)) ^ 2) ≤ P) :
    ‖∫ t in (-W)..W, (gwin τ t * trv g (x + t) : ℝ) * wsum ξ J₀ (S (x + t))‖ ≤
      J₀ * (2 * Real.pi * (J₀ + 1) * η) * (∫ t in (-W)..W, gwin τ t * |trv g (x + t)|) +
        1 / κ₀ * nodeBound g S θ₀ ρ κ₀ κ₁ η W Y x + W * P * (20 + 6 * J₀) := by
  have hr := hw.rho
  have hk0 := hw.k0
  have hk1 : 0 < κ₁ := hk0.trans_le hw.k01
  have hτ := hw.tau
  have hτW := hw.tauW
  have hW0 : 0 < W := by linarith
  have hW1 := hw.W1
  have hW2 := hw.W2
  have hA := hw.A0
  have hxρ : |x - θ₀| ≤ ρ := by linarith
  have hx' := abs_le.1 hx
  obtain ⟨hκ, hκ1⟩ := hw.slope x hxρ
  have hκ0 : 0 < κ x := hk0.trans_le hκ
  have hd0 := Int.fract_nonneg (S x)
  have hd1 := Int.fract_lt_one (S x)
  set d := Int.fract (S x) with hd
  have hκW : 8 ≤ κ x * W := hW2.trans (mul_le_mul_of_nonneg_right hκ hW0.le)
  -- the number of points
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k + 2 = ⌊κ x * W⌋₊ := ⟨⌊κ x * W⌋₊ - 2, by
    have : 8 ≤ ⌊κ x * W⌋₊ := Nat.le_floor (by exact_mod_cast hκW)
    omega⟩
  have hk2 : (k : ℝ) + 2 ≤ κ x * W := by
    have := Nat.floor_le (by positivity : 0 ≤ κ x * W)
    rw [← hk] at this
    exact_mod_cast this
  have hk3 : κ x * W < k + 3 := by
    have := Nat.lt_floor_add_one (κ x * W)
    rw [← hk] at this
    push_cast at this
    linarith
  have hk5 : 1 ≤ k := by
    have : (5 : ℝ) < k := by linarith
    have : 5 < k := by exact_mod_cast this
    omega
  have hkW : (k + 2) / κ x ≤ W := (div_le_iff₀ hκ0).2 (by linarith)
  have hP0 : 0 ≤ P := le_trans (by positivity) hP1
  have hP3 : ∀ t, |t| ≤ W → (k - 1) / κ x ≤ |t| → ‖((gwin τ t * trv g (x + t) : ℝ) : ℂ)‖ ≤ P := by
    intro t ht ht1
    have ht' := abs_le.1 ht
    refine le_trans ?_ hP2
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (gwin_pos _ _), mul_comm]
    have h1 := hw.grow (x + t) 0 (abs_le.2 ⟨by linarith, by linarith⟩) (by rw [abs_zero]; exact hr.le)
    rw [cval_zero, abs_zero, mul_zero, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs] at h1
    refine mul_le_mul h1 (Real.exp_le_exp.2 ?_) (gwin_pos _ _).le hA
    have h2 : W / (2 * τ) ≤ |t| / τ := by
      rw [div_le_div_iff₀ (by positivity) hτ]
      have : W / 2 ≤ |t| := by
        refine le_trans ?_ ht1
        rw [le_div_iff₀ hκ0]
        linarith
      nlinarith
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    rw [div_pow |t|, sq_abs] at h3
    have h4 : 0 ≤ 1 + G * τ + 2 * Real.pi * κ₁ * (J₀ + 1) * τ := by
      have := hw.G0
      positivity
    linarith
  -- the linear phase
  have hdiff : Differentiable ℂ fun z => (g.map (algebraMap ℝ ℂ)).eval (Complex.cos z) :=
    (g.map (algebraMap ℝ ℂ)).differentiable.comp Complex.differentiable_cos
  have hre : ∀ y : ℝ, (g.map (algebraMap ℝ ℂ)).eval (Complex.cos (y : ℂ)) = (trv g y : ℝ) := fun y => by
    have := cval_zero g y
    rw [cval, zpt] at this
    simpa [trv] using this
  have hbox := box_integral_le hdiff (x := x) (κ := κ x) (σ := S x) (τ := τ) (A := A) (G := G) (ξ := ξ)
    (H := H) (P := P) (k := k) (J₀ := J₀) hκ0 hτ hk5
    (hw.tk.trans (mul_le_mul_of_nonneg_left hκ (by positivity)))
    (by nlinarith [mul_le_mul_of_nonneg_left hτW hκ0.le]) hA hw.G0 hξ1 hξ2 hξm
    (fun t y ht hy => by
      have ht' := abs_le.1 (ht.trans hkW)
      exact hw.grow (x + t) y (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)) hP1
    (by
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA) hP2
      have h1 : W / (2 * τ) ≤ (k - 1) / (κ x * τ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : κ x * W ≤ 2 * (k - 1) := by linarith
        nlinarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : 2 * Real.pi * κ x * (J₀ + 1) * τ ≤ 2 * Real.pi * κ₁ * (J₀ + 1) * τ := by gcongr
      linarith)
  simp only [hre, ← hd, Complex.norm_real, Real.norm_eq_abs] at hbox
  have hnode := hw.node_sum_le hY hx (k := k) (le_trans (by gcongr; norm_num) hkW)
  -- comparison
  set F : ℝ → ℂ := fun t => (gwin τ t * trv g (x + t) : ℝ) * wsum ξ J₀ (S (x + t)) with hF
  set F' : ℝ → ℂ := fun t => (gwin τ t * trv g (x + t) : ℝ) * wsum ξ J₀ (S x + κ x * t) with hF'
  have hgc : Continuous fun t => ((gwin τ t * trv g (x + t) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_gwin τ).mul ((continuous_trv g).comp (by fun_prop)))
  have hFc : Continuous F := hgc.mul ((continuous_wsum ξ J₀).comp (hw.cont.comp (by fun_prop)))
  have hF'c : Continuous F' := hgc.mul ((continuous_wsum ξ J₀).comp (by fun_prop))
  have h1 : ‖∫ t in (-W)..W, (F t - F' t)‖ ≤
      J₀ * (2 * Real.pi * (J₀ + 1) * η) * (∫ t in (-W)..W, gwin τ t * |trv g (x + t)|) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) (Filter.Eventually.of_forall
      fun t ht => ?_) (Continuous.intervalIntegrable ?_ _ _)
    · have ht1 : |t| ≤ W := abs_le.2 ⟨ht.1.le, ht.2⟩
      simp only [hF, hF']
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (gwin_pos _ _), mul_comm]
      refine mul_le_mul_of_nonneg_right ((norm_wsum_sub_le hξm _ _).trans ?_)
        (mul_nonneg (gwin_pos _ _).le (abs_nonneg _))
      have := hw.lin x t hx ht1
      rw [show S (x + t) - (S x + κ x * t) = S (x + t) - S x - κ x * t by ring]
      gcongr
    · exact continuous_const.mul ((continuous_gwin τ).mul ((continuous_trv g).comp (by fun_prop)).abs)
  set a := (-k - d) / κ x with ha
  set b := (k - d) / κ x with hb
  have haW : -W ≤ a := by
    rw [ha, le_div_iff₀ hκ0]
    linarith
  have hbW : b ≤ W := by
    rw [hb, div_le_iff₀ hκ0]
    linarith
  have hk50 : (1 : ℝ) ≤ k := by exact_mod_cast hk5
  have ha0 : a ≤ -((k - 1) / κ x) := by
    rw [ha, ← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) hκ0.le
  have hb0 : (k - 1) / κ x ≤ b := div_le_div_of_nonneg_right (by linarith) hκ0.le
  have hm0 : 0 ≤ (k - 1) / κ x := div_nonneg (by linarith) hκ0.le
  have hF'b : ∀ t, |t| ≤ W → (k - 1) / κ x ≤ |t| → ‖F' t‖ ≤ P * J₀ := fun t h2 h3 => by
    simp only [hF']
    rw [norm_mul]
    exact mul_le_mul (hP3 t h2 h3) (norm_wsum_le _ _ _) (norm_nonneg _) hP0
  have h2 : ‖∫ t in (-W)..a, F' t‖ ≤ P * J₀ * W := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := P * J₀) fun t ht => ?_).trans ?_
    · rw [Set.uIoc_of_le haW] at ht
      have : t ≤ -((k - 1) / κ x) := ht.2.trans ha0
      refine hF'b t (abs_le.2 ⟨ht.1.le, by linarith⟩) ?_
      rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
  have h3 : ‖∫ t in b..W, F' t‖ ≤ P * J₀ * W := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := P * J₀) fun t ht => ?_).trans ?_
    · rw [Set.uIoc_of_le hbW] at ht
      have : (k - 1) / κ x ≤ t := hb0.trans ht.1.le
      refine hF'b t (abs_le.2 ⟨by linarith, ht.2⟩) ?_
      rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
  have h4 : ‖∫ t in a..b, F' t‖ ≤ 1 / κ₀ * nodeBound g S θ₀ ρ κ₀ κ₁ η W Y x + W * (P * (20 + 4 * J₀)) := by
    have e : ∫ t in a..b, F' t = ∫ t in a..b, ((trv g (x + t) : ℝ) : ℂ) * (Real.exp (-(t ^ 2 / τ ^ 2)) : ℝ) *
        ∑ j ∈ Finset.range J₀, wave (ξ + j) (S x + κ x * t) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [hF', gwin, wsum]
      push_cast
      ring
    rw [e]
    refine hbox.trans (add_le_add ?_ ?_)
    · have hn0 : 0 ≤ nodeBound g S θ₀ ρ κ₀ κ₁ η W Y x :=
        (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hnode
      exact mul_le_mul (one_div_le_one_div_of_le hk0 hκ) hnode (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (by positivity)
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ hκ0]
      linarith
  have hsplit : ∫ t in (-W)..W, F t = (∫ t in (-W)..W, (F t - F' t)) + ((∫ t in (-W)..a, F' t) +
      (∫ t in a..b, F' t) + ∫ t in b..W, F' t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hF'c.intervalIntegrable _ _)
      (hF'c.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
      (hF'c.intervalIntegrable _ _) (hF'c.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hFc.intervalIntegrable _ _) (hF'c.intervalIntegrable _ _)]
    ring
  rw [hsplit]
  refine (norm_add_le_of_le h1 (norm_add_le_of_le (norm_add_le_of_le h2 h4) h3)).trans (le_of_eq ?_)
  ring

end

end ExponentialWindow
