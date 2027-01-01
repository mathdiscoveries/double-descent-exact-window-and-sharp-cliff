/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.BulkWeight
public import ExponentialWindowDoubleDescentPolynomialRegression.Extremal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The limit statement for square integrable factors

Lemma 6(i) of the written proof says, for an admissible `ξ`, that certain sums of the weak limits `a_k` of
`u_n e_{-ξ-k}` are `0`. Here this is a statement about the integrals of `û ψ a` themselves, for a fixed
square integrable `ψ` and bounded factors `a = a_n`, uniform over all normalized null polynomials `u`. The class of the
`ψ` with this property is closed under sums, multiples and limits in `L²(0, π)`, so it is enough
to test it on a family of functions with the right orthogonal complement.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

/-- `u` is a null polynomial for the nodes `x`: its degree is less than `p`, where `n ≤ p ≤ γ n`, it
vanishes at all nodes, and its norm in `L²(w)` is at most `1`. -/
structure NullP (r : ℝ → ℝ) (α β γ : ℝ) (closed : Bool) (n : ℕ) (x : Fin n → ℝ) (p : ℕ) (u : ℝ[X]) :
    Prop where
  nodes : IsNodes r closed n x
  le : n ≤ p
  ple : (p : ℝ) ≤ γ * n
  deg : u.degree < p
  zero : ∀ i, u.eval (x i) = 0
  norm : normSq (jacobi α β) u ≤ 1

/-- The integrals `∫ û ψ a_n dθ` over the normalized null polynomials `u` tend to `0`, uniformly in
the nodes, `p` and `u`. -/
def NullSmall (r : ℝ → ℝ) (α β γ : ℝ) (a : Bool → ℕ → ℝ → ℂ) (ψ : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ (closed : Bool) (x : Fin n → ℝ) (p : ℕ) (u : ℝ[X]),
    NullP r α β γ closed n x p u → ‖∫ θ, ((hatf α β u θ * ψ θ : ℝ) : ℂ) * a closed n θ ∂angM‖ ≤ ε

variable {r : ℝ → ℝ} {α β γ : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β)

theorem NullSmall.congr {a : Bool → ℕ → ℝ → ℂ} {ψ ψ' : ℝ → ℝ} (h : NullSmall r α β γ a ψ)
    (he : ∀ᵐ θ ∂angM, ψ θ = ψ' θ) : NullSmall r α β γ a ψ' := by
  intro ε hε
  filter_upwards [h ε hε] with n hn closed x p u hu
  refine (le_of_eq ?_).trans (hn closed x p u hu)
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [he] with θ hθ
  rw [hθ]

include hα hβ in
theorem NullP.norm_le {closed : Bool} {n p : ℕ} {x : Fin n → ℝ} {u : ℝ[X]}
    (hu : NullP r α β γ closed n x p u) : √(∫ θ, hatf α β u θ ^ 2 ∂angM) ≤ 1 := by
  rw [← normSq_eq_integral hα hβ]
  exact Real.sqrt_le_one.2 hu.norm

variable {a : Bool → ℕ → ℝ → ℂ} {C : ℝ} (hC0 : 0 ≤ C)
  (ha : ∀ closed n, AEStronglyMeasurable (a closed n) angM) (hC : ∀ closed n θ, ‖a closed n θ‖ ≤ C)

include hα hβ ha hC

theorem nullSmall_integrable (u : ℝ[X]) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 angM) (closed : Bool) (n : ℕ) :
    Integrable (fun θ => ((hatf α β u θ * ψ θ : ℝ) : ℂ) * a closed n θ) angM :=
  integrable_mul_bdd (memLp_hatf hα hβ u) hψ (ha closed n) (Eventually.of_forall (hC closed n))

theorem NullSmall.add {f g : ℝ → ℝ} (hf : MemLp f 2 angM) (hg : MemLp g 2 angM)
    (h1 : NullSmall r α β γ a f) (h2 : NullSmall r α β γ a g) :
    NullSmall r α β γ a fun θ => f θ + g θ := by
  intro ε hε
  filter_upwards [h1 (ε / 2) (by positivity), h2 (ε / 2) (by positivity)] with n e1 e2 closed x p u hu
  have h3 : ∫ θ, ((hatf α β u θ * (f θ + g θ) : ℝ) : ℂ) * a closed n θ ∂angM =
      ∫ θ, ((hatf α β u θ * f θ : ℝ) : ℂ) * a closed n θ ∂angM +
        ∫ θ, ((hatf α β u θ * g θ : ℝ) : ℂ) * a closed n θ ∂angM := by
    rw [← integral_add (nullSmall_integrable hα hβ ha hC u hf closed n)
      (nullSmall_integrable hα hβ ha hC u hg closed n)]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    push_cast
    ring
  rw [h3]
  exact (norm_add_le _ _).trans (by linarith [e1 closed x p u hu, e2 closed x p u hu])

omit hα hβ ha hC in
theorem NullSmall.const_mul {f : ℝ → ℝ} (c : ℝ) (h : NullSmall r α β γ a f) :
    NullSmall r α β γ a fun θ => c * f θ := by
  intro ε hε
  filter_upwards [h (ε / (|c| + 1)) (by positivity)] with n e closed x p u hu
  have h3 : ∫ θ, ((hatf α β u θ * (c * f θ) : ℝ) : ℂ) * a closed n θ ∂angM =
      (c : ℂ) * ∫ θ, ((hatf α β u θ * f θ : ℝ) : ℂ) * a closed n θ ∂angM := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    push_cast
    ring
  rw [h3, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |c| * _ ≤ |c| * (ε / (|c| + 1)) := mul_le_mul_of_nonneg_left (e closed x p u hu) (abs_nonneg _)
    _ ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg c]

include hC0

theorem NullP.integral_le {closed : Bool} {n p : ℕ} {x : Fin n → ℝ} {u : ℝ[X]}
    (hu : NullP r α β γ closed n x p u) {f : ℝ → ℝ} (hf : MemLp f 2 angM) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∫ θ, f θ ^ 2 ∂angM ≤ ε ^ 2) :
    ‖∫ θ, ((hatf α β u θ * f θ : ℝ) : ℂ) * a closed n θ ∂angM‖ ≤ C * ε := by
  refine (norm_integral_mul_le (memLp_hatf hα hβ u) hf (Eventually.of_forall (hC closed n)) hC0).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hC0
  have h1 := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq hε] at h1
  calc _ ≤ 1 * ε := mul_le_mul (hu.norm_le hα hβ) h1 (Real.sqrt_nonneg _) zero_le_one
    _ = ε := one_mul _

theorem NullSmall.closed {f : ℝ → ℝ} (hf : MemLp f 2 angM)
    (h : ∀ ε > 0, ∃ g, MemLp g 2 angM ∧ NullSmall r α β γ a g ∧ ∫ θ, (f θ - g θ) ^ 2 ∂angM ≤ ε) :
    NullSmall r α β γ a f := by
  intro ε hε
  set δ := ε / (2 * (C + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨g, hg, h1, h2⟩ := h (δ ^ 2) (by positivity)
  filter_upwards [h1 (ε / 2) (by positivity)] with n e closed x p u hu
  have h3 : ∫ θ, ((hatf α β u θ * f θ : ℝ) : ℂ) * a closed n θ ∂angM =
      ∫ θ, ((hatf α β u θ * (f θ - g θ) : ℝ) : ℂ) * a closed n θ ∂angM +
        ∫ θ, ((hatf α β u θ * g θ : ℝ) : ℂ) * a closed n θ ∂angM := by
    have hfg : MemLp (fun θ => f θ - g θ) 2 angM := hf.sub hg
    rw [← integral_add (nullSmall_integrable hα hβ ha hC u hfg closed n)
      (nullSmall_integrable hα hβ ha hC u hg closed n)]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    push_cast
    ring
  have h4 := hu.integral_le hα hβ hC0 ha hC (hf.sub hg) hδ0.le h2
  have h5 : C * δ ≤ ε / 2 := by
    rw [hδ, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  have h6 := e closed x p u hu
  simp only [Pi.sub_apply] at h4
  linarith

/-- The density principle for `NullSmall`. -/
theorem nullSmall_of_orth {ψ₀ : ℝ → ℝ} (hψ₀ : MemLp ψ₀ 2 angM)
    (H : ∀ g, MemLp g 2 angM →
      (∀ ψ, MemLp ψ 2 angM → NullSmall r α β γ a ψ → ∫ θ, g θ * ψ θ ∂angM = 0) →
        ∫ θ, g θ * ψ₀ θ ∂angM = 0) : NullSmall r α β γ a ψ₀ := by
  refine mem_of_orth (P := NullSmall r α β γ a) ?_ (fun f g hf hg => NullSmall.add hα hβ ha hC hf hg)
    (fun c f _ => NullSmall.const_mul c) (fun f hf => NullSmall.closed hα hβ hC0 ha hC hf) hψ₀ H
  intro ε hε
  exact Eventually.of_forall fun n closed x p u _ => by simp [hε.le]

end

section

variable {r : ℝ → ℝ} (hr : IsDesign r) (hs : IsLocallyHolder r) {α β γ : ℝ} (hα : -1 / 2 ≤ α)
  (hβ : -1 / 2 ≤ β) (hγ : 1 ≤ γ)

/-- The ratio `m(θ) = h_γ/ρ` at `cos θ`. -/
def mrat (r : ℝ → ℝ) (γ θ : ℝ) : ℝ := dens r γ θ / r (Real.cos θ)

/-- An integrable function on `(0, π)` whose integrals over all short intervals about almost every point
of a set are `0` vanishes almost everywhere on this set. -/
theorem ae_zero_of_intervals {f : ℝ → ℝ} {O : Set ℝ}
    (h : ∀ᵐ θ₀ ∂angM, θ₀ ∈ O → ∃ ρ > 0, IntervalIntegrable f volume (θ₀ - ρ) (θ₀ + ρ) ∧
      ∀ a b, a ≤ b → θ₀ - ρ ≤ a → b ≤ θ₀ + ρ → ∫ θ in a..b, f θ = 0) :
    ∀ᵐ θ ∂angM, θ ∈ O → f θ = 0 := by
  set S := {θ | θ ∈ Set.Ioo 0 Real.pi ∧ θ ∈ O ∧ ∃ ρ > 0, IntervalIntegrable f volume (θ - ρ) (θ + ρ) ∧
      ∀ a b, a ≤ b → θ - ρ ≤ a → b ≤ θ + ρ → ∫ θ in a..b, f θ = 0} with hS
  have h1 : volume {θ | θ ∈ S ∧ f θ ≠ 0} = 0 := by
    refine measure_null_of_locally_null _ fun θ₀ hθ₀ => ?_
    obtain ⟨-, -, ρ, hρ, hi, h0⟩ := hθ₀.1
    refine ⟨{θ | θ ∈ S ∧ f θ ≠ 0} ∩ Set.Ioo (θ₀ - ρ) (θ₀ + ρ),
      inter_mem_nhdsWithin _ (Ioo_mem_nhds (by linarith) (by linarith)), ?_⟩
    have h2 := IntervalIntegrable.ae_hasDerivAt_integral hi
    refine measure_mono_null (t := {θ | ¬(θ ∈ Set.uIcc (θ₀ - ρ) (θ₀ + ρ) → ∀ c ∈ Set.uIcc (θ₀ - ρ) (θ₀ + ρ),
      HasDerivAt (fun x => ∫ t in c..x, f t) (f θ) θ)}) ?_ h2
    rintro θ ⟨⟨-, h3⟩, h4⟩ h5
    apply h3
    have h6 : θ₀ - ρ ≤ θ₀ + ρ := by linarith
    have h7 := h5 (by rw [Set.uIcc_of_le h6]; exact ⟨h4.1.le, h4.2.le⟩) (θ₀ - ρ) Set.left_mem_uIcc
    have h8 : HasDerivAt (fun x => ∫ t in (θ₀ - ρ)..x, f t) 0 θ := by
      refine (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds h4.1 h4.2] with y hy
      exact h0 _ _ hy.1.le le_rfl hy.2.le
    exact h7.unique h8
  have h2 : ∀ᵐ θ : ℝ, ¬(θ ∈ S ∧ f θ ≠ 0) := by
    rw [ae_iff]
    simpa using h1
  rw [ae_angM] at h ⊢
  filter_upwards [h, h2] with θ e1 e2 hθ hO
  by_contra h3
  exact e2 ⟨⟨hθ, hO, e1 hθ hO⟩, h3⟩

include hr hs hα hβ hγ

/-- Lemma 6(i) of the written proof: the integrals of `û ψ ∑_j e_{ξ+j}` tend to `0` if `ψ` vanishes
where the sum of the waves does not cover the range `(-m/2, m/2)` of frequencies. -/
theorem nullSmall_wsum (ξ : ℝ) (J₀ : ℕ) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 angM)
    (h0 : ∀ᵐ θ ∂angM, ¬(ξ - 1 < -(mrat r γ θ / 2) ∧ mrat r γ θ / 2 < ξ + J₀) → ψ θ = 0) :
    NullSmall r α β γ (fun closed n θ => wsum ξ J₀ (phs r closed n θ)) ψ := by
  have ha : ∀ (closed : Bool) (n : ℕ),
      AEStronglyMeasurable (fun θ => wsum ξ J₀ (phs r closed n θ)) angM := fun closed n =>
    ((continuous_wsum ξ J₀).comp (continuous_phs hr closed n)).aestronglyMeasurable
  have hC : ∀ (closed : Bool) (n : ℕ) (θ : ℝ), ‖wsum ξ J₀ (phs r closed n θ)‖ ≤ J₀ :=
    fun closed n θ => norm_wsum_le _ _ _
  refine nullSmall_of_orth hα hβ (Nat.cast_nonneg J₀) ha hC hψ fun g hg H => ?_
  obtain ⟨k, c, hc, hk⟩ := exists_reg hα hβ
  have hB := isCirc_dens hr (zero_lt_one.trans_le hγ)
  set O := {θ | ξ - 1 < -(mrat r γ θ / 2) ∧ mrat r γ θ / 2 < ξ + J₀} with hO
  have key : ∀ᵐ θ ∂angM, θ ∈ O → g θ * (Real.sin θ ^ (2 * k) / omg α β θ) = 0 := by
    refine ae_zero_of_intervals ?_
    rw [ae_angM]
    filter_upwards [ae_lebPt hB, dens_nonneg_le hr (zero_lt_one.trans_le hγ)] with θ₀ hL hd hθ hθO
    have hr0 : 0 < r (Real.cos θ₀) := hr.pos _ (cos_mem_Ioo hθ)
    have hθO' : mrat r γ θ₀ / 2 < min (1 - ξ) (ξ + J₀) := lt_min (by linarith [hθO.1]) hθO.2
    have hH : dens r γ θ₀ < 2 * r (Real.cos θ₀) * min (1 - ξ) (ξ + J₀) := by
      rw [mrat, div_div, div_lt_iff₀ (by positivity)] at hθO'
      linarith
    obtain ⟨ρ', hρ', h1, h2, h3⟩ := exists_null_orth hr hs hα hβ hγ hc hk hθ hL hB hd.1 hH J₀
    set ρ := ρ' / 2 with hρ
    have hρ0 : 0 < ρ := by positivity
    have hsub : Set.Icc (θ₀ - ρ) (θ₀ + ρ) ⊆ Set.Ioo 0 Real.pi := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hcont : ContinuousOn (fun θ => Real.sin θ ^ (2 * k) / omg α β θ) (Set.Icc (θ₀ - ρ) (θ₀ + ρ)) :=
      ((Real.continuous_sin.pow _).continuousOn).div ((continuousOn_omg hα hβ).mono hsub)
        fun θ hθ' => (omg_pos hα hβ (hsub hθ')).ne'
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hgi : IntegrableOn g (Set.Icc (θ₀ - ρ) (θ₀ + ρ)) volume := by
      have h4 : Integrable g angM := hg.integrable one_le_two
      exact IntegrableOn.mono_set (s := Set.Icc (θ₀ - ρ) (θ₀ + ρ)) h4 hsub
    refine ⟨ρ, hρ0, ?_, fun a b hab hsa hsb => ?_⟩
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
      exact hgi.mul_continuousOn hcont isCompact_Icc
    · have hIab : Set.Ioc a b ⊆ Set.Icc (θ₀ - ρ) (θ₀ + ρ) := fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      set ψ₁ : ℝ → ℝ := (Set.Ioc a b).indicator fun θ => Real.sin θ ^ (2 * k) / omg α β θ with hψ₁
      have hψm : MemLp ψ₁ 2 angM := by
        refine MemLp.of_bound (C := M) ?_ ?_
        · refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioc
          exact ((Real.continuous_sin.pow _).aestronglyMeasurable).div₀ (aesm_omg hα hβ)
        · refine Eventually.of_forall fun θ => ?_
          by_cases hθ' : θ ∈ Set.Ioc a b
          · rw [hψ₁, Set.indicator_of_mem hθ']
            exact hM θ (hIab hθ')
          · rw [hψ₁, Set.indicator_of_notMem hθ', norm_zero]
            exact (norm_nonneg _).trans (hM θ₀ ⟨by linarith, by linarith⟩)
      have hN : NullSmall r α β γ (fun closed n θ => wsum ξ J₀ (phs r closed n θ)) ψ₁ := by
        intro ε hε
        filter_upwards [h3 ε hε] with n hn closed x p u hu
        have h5 := hn closed x hu.nodes p hu.le hu.ple u hu.deg hu.zero hu.norm ξ
          (by linarith [min_le_left (1 - ξ) (ξ + J₀)]) (min_le_right _ _) a b hab
          (by linarith) (by linarith)
        refine (le_of_eq ?_).trans h5
        congr 1
        rw [intervalIntegral.integral_of_le hab]
        have e1 : (fun θ => ((hatf α β u θ * ψ₁ θ : ℝ) : ℂ) * wsum ξ J₀ (phs r closed n θ)) =
            (Set.Ioc a b).indicator fun θ => ((hatf α β u θ * (Real.sin θ ^ (2 * k) / omg α β θ) : ℝ) : ℂ) *
              wsum ξ J₀ (phs r closed n θ) := by
          ext θ
          by_cases hθ' : θ ∈ Set.Ioc a b
          · simp only [hψ₁, Set.indicator_of_mem hθ']
          · simp only [hψ₁, Set.indicator_of_notMem hθ', mul_zero, Complex.ofReal_zero, zero_mul]
        rw [e1, integral_indicator measurableSet_Ioc, angM, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.2 (hIab.trans hsub)]
        refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ' => ?_
        have h6 := (omg_pos hα hβ (hsub (hIab hθ'))).ne'
        rw [trv_reg, hatf]
        congr 2
        field_simp
      have h6 := H ψ₁ hψm hN
      rw [intervalIntegral.integral_of_le hab]
      have e2 : (fun θ => g θ * ψ₁ θ) = (Set.Ioc a b).indicator fun θ =>
          g θ * (Real.sin θ ^ (2 * k) / omg α β θ) := by
        ext θ
        by_cases hθ' : θ ∈ Set.Ioc a b
        · simp only [hψ₁, Set.indicator_of_mem hθ']
        · simp only [hψ₁, Set.indicator_of_notMem hθ', mul_zero]
      rwa [e2, integral_indicator measurableSet_Ioc, angM, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.2 (hIab.trans hsub)] at h6
  rw [ae_angM] at key h0
  refine integral_eq_zero_of_ae (ae_angM.2 ?_)
  filter_upwards [key, h0] with θ e1 e2 hθ
  by_cases hO' : θ ∈ O
  · have h7 := e1 hθ hO'
    have h8 : Real.sin θ ^ (2 * k) / omg α β θ ≠ 0 :=
      div_ne_zero (pow_ne_zero _ (Real.sin_pos_of_mem_Ioo hθ).ne') (omg_pos hα hβ hθ).ne'
    rw [(mul_eq_zero.1 h7).resolve_right h8]
    simp
  · rw [e2 hθ hO']
    simp

end

end ExponentialWindow
