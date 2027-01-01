/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.BiasTest

/-!
# The limit of the bias

The lower bound that matches `bias_upper`, and with it part (5) of the written theorem for the bias,
for locally Hölder continuous `r` and ratios of at least `1`:
the limit of the bias outside the exceptional ratios, its monotonicity and continuity in the ratio, and
the ratios above `γ₊`, outside the exceptional ones, at which it vanishes for every polynomial.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

variable {r : ℝ → ℝ} {α β : ℝ}

theorem dist_to_cut (hr : IsDesign r) (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) (f : ℝ[X]) {q : ℝ[X]} {Q : ℝ}
    (hQ : ∀ θ, |trv q θ| ≤ Q) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 angM) :
    ∫ θ, (hatf α β f θ - trv q θ * ψ θ) ^ 2 ∂angM ≤ 2 * ∫ θ, (hatf α β f θ - trv q θ * √(adens r θ)) ^ 2 ∂angM +
      2 * Q ^ 2 * ∫ θ, (√(adens r θ) - ψ θ) ^ 2 ∂angM := by
  have hsqA : ∀ᵐ θ ∂angM, √(adens r θ) ^ 2 = adens r θ :=
    ae_angM.2 (Eventually.of_forall fun θ hθ => Real.sq_sqrt (adens_pos hr hθ).le)
  have hsA : MemLp (fun θ => √(adens r θ)) 2 angM := by
    refine (memLp_two_iff_integrable_sq (continuous_adens hr).sqrt.aestronglyMeasurable).2 ?_
    exact (adens_integrable hr).congr (hsqA.mono fun θ h => h.symm)
  have hcq : Continuous (trv q) := q.continuous.comp Real.continuous_cos
  have i1 : Integrable (fun θ => (hatf α β f θ - trv q θ * √(adens r θ)) ^ 2) angM := by
    refine ((memLp_hatf hα hβ f).sub ?_).integrable_sq
    exact hsA.of_le_mul (c := Q) (hcq.aestronglyMeasurable.mul hsA.aestronglyMeasurable) (Eventually.of_forall fun θ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hQ θ) (norm_nonneg _))
  have i2 : Integrable (fun θ => (√(adens r θ) - ψ θ) ^ 2) angM := (hsA.sub hψ).integrable_sq
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2) (i2.const_mul _)]
  refine integral_mono_of_nonneg (Eventually.of_forall fun θ => sq_nonneg _)
    ((i1.const_mul 2).add (i2.const_mul _)) (Eventually.of_forall fun θ => ?_)
  have h1 : trv q θ ^ 2 ≤ Q ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hQ θ) 2
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (√(adens r θ) - ψ θ))
  have h3 : hatf α β f θ - trv q θ * ψ θ = (hatf α β f θ - trv q θ * √(adens r θ)) +
    trv q θ * (√(adens r θ) - ψ θ) := by ring
  change (hatf α β f θ - trv q θ * ψ θ) ^ 2 ≤ _
  rw [h3]
  nlinarith [sq_nonneg ((hatf α β f θ - trv q θ * √(adens r θ)) - trv q θ * (√(adens r θ) - ψ θ))]

/-- The lower bound of the bias by the test polynomial, for one large `n`. -/
theorem bias_ge_large (hr : IsDesign r) (_hs : IsLocallyHolder r) (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) {γ s : ℝ}
    (hγ : 1 < γ) (hγ' : 1 ≤ γ - s) (hs0 : 0 < s) {φ : ℕ → ℝ[X]} (hφ : IsOrthonormal (jacobi α β) φ)
    {closed : Bool} {n : ℕ} (hn2 : 2 ≤ n) {x : Fin n → ℝ} (hx : IsNodes r closed n x) {f q : ℝ[X]}
    (hnl : max (8 / s) (max (2 * ((q.natDegree : ℝ) + 1) / s) ((f.natDegree : ℝ) + 1)) ≤ n) {G Q ξ ε' R : ℝ}
    (hG0 : 0 < G) (hG : ∀ θ, adens r θ ≤ G) (hQ : ∀ θ, |trv q θ| ≤ Q) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 angM)
    (hψ1 : ∫ θ, ψ θ ^ 2 ∂angM ≤ 1) (hξ : |ξ| ≤ s ^ 2) (he1 : 64 * Real.pi ^ 6 * G * s ≤ 1) {j : ℕ} {u : Fin j → ℝ[X]}
    (hp : ∀ u : Fin j → ℝ[X], IsNullSys α β x ⌊(γ - s) * n⌋₊ u → n ≤ ⌊(γ - s) * n⌋₊ →
      ((⌊(γ - s) * n⌋₊ : ℕ) : ℝ) ≤ (γ - s) * n → ∃ a b : ℝ[X], IsNull x ⌊(γ - s) * n⌋₊ a ∧ IsNull x ⌊(γ - s) * n⌋₊ b ∧
        normSq (jacobi α β) a + normSq (jacobi α β) b = ∑ i, ‖pcoef r α β closed n ψ ξ (u i)‖ ^ 2 ∧
        ∫ θ, ((ψ θ * (vmul ξ (mrat r (γ - s) θ) (phs r closed n θ)).re - hatf α β a θ) ^ 2 +
          (ψ θ * (vmul ξ (mrat r (γ - s) θ) (phs r closed n θ)).im - hatf α β b θ) ^ 2) ∂angM ≤
          ∫ θ, ψ θ ^ 2 * dfac ξ (mrat r (γ - s) θ) ∂angM - ∑ i, ‖pcoef r α β closed n ψ ξ (u i)‖ ^ 2 + ε')
    (hu : IsNullSys α β x ⌊(γ - s) * n⌋₊ u) (hR : ∫ θ, ψ θ ^ 2 * dfac ξ (mrat r (γ - s) θ) ∂angM -
      ∑ i, ‖pcoef r α β closed n ψ ξ (u i)‖ ^ 2 + ε' ≤ R) {δ : ℝ} (hδ : 0 < δ) :
    ∫ θ, hatf α β f θ ^ 2 ∂angM - (1 + δ) * ∫ θ, (hatf α β f θ - trv q θ * ψ θ *
        (wave (-ξ) (phs r closed n θ) * vmul ξ (mrat r (γ - s) θ) (phs r closed n θ)).re) ^ 2 ∂angM -
      (1 + 1 / δ) * (16 * Q ^ 2 * (R + 8 * (64 * Real.pi ^ 6 * G * s) ^ 2)) ≤
      bias (jacobi α β) φ x ⌊γ * n⌋₊ f := by
  have hpi := Real.pi_pos
  have hn8 := (le_max_left _ _).trans hnl
  have hnq := ((le_max_left _ _).trans (le_max_right _ _)).trans hnl
  have hnf := ((le_max_right _ _).trans (le_max_right _ _)).trans hnl
  rw [div_le_iff₀ hs0] at hn8 hnq
  have hn0 : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hnp := le_floor_ratio hγ.le n
  have hnp' := le_floor_ratio hγ' n
  have hp1 : γ * n - 1 < (⌊γ * n⌋₊ : ℕ) := by linarith [Nat.lt_floor_add_one (γ * n)]
  have hp2 : ((⌊(γ - s) * n⌋₊ : ℕ) : ℝ) ≤ (γ - s) * n := Nat.floor_le (by positivity)
  set m := ⌊s * n / 4⌋₊ with hm
  have hm1 : (m : ℝ) ≤ s * n / 4 := Nat.floor_le (by positivity)
  have hm2 : s * n / 4 < m + 1 := Nat.lt_floor_add_one _
  have hm3 : s * n / 8 ≤ m := by linarith
  have hm0' : (0 : ℝ) < m := by nlinarith
  have hm0 : 1 ≤ m := by exact_mod_cast hm0'
  have hdeg : q.natDegree + ⌊(γ - s) * n⌋₊ + 2 * m ≤ ⌊γ * n⌋₊ := by
    have : (q.natDegree : ℝ) + (⌊(γ - s) * n⌋₊ : ℕ) + 2 * m ≤ (⌊γ * n⌋₊ : ℕ) := by linarith
    exact_mod_cast this
  have hf : f.degree < ((⌊γ * n⌋₊ : ℕ) : WithBot ℕ) := by
    refine degree_le_natDegree.trans_lt ?_
    have : f.natDegree + 1 ≤ n := by exact_mod_cast hnf
    exact_mod_cast (by omega : f.natDegree < ⌊γ * n⌋₊)
  obtain ⟨a, b, ha, hb, -, hab⟩ := hp u hu hnp' hp2
  obtain ⟨E1, E2, hE1, hE2, hE⟩ := exists_trig_approx hr hG0 hG closed hn2 ξ hm0
  have hee : 4 * Real.pi ^ 5 * (2 * Real.pi * |ξ| * n * G) / m ≤ 64 * Real.pi ^ 6 * G * s := by
    rw [div_le_iff₀ hm0']
    calc 4 * Real.pi ^ 5 * (2 * Real.pi * |ξ| * n * G) ≤ 4 * Real.pi ^ 5 * (2 * Real.pi * s ^ 2 * n * G) := by gcongr
      _ = 64 * Real.pi ^ 6 * G * s * (s * n / 8) := by ring
      _ ≤ 64 * Real.pi ^ 6 * G * s * m := by gcongr
  have hcph : Continuous fun θ => phs r closed n θ := by
    simp only [phs_eq]
    exact ((continuous_tph hr).const_mul _).sub continuous_const
  exact bias_ge_test hr hα hβ hφ hn2 hx hnp hf hdeg hE1 hE2 ha hb he1
    (fun θ hθ => ⟨(hE θ hθ).1.trans hee, (hE θ hθ).2.trans hee⟩) hQ hψ hψ1
    (aesm_vmul ξ (mrat_facts hr hγ').1 hcph) (fun θ => norm_vmul_le _ _ _) (hab.trans hR) hδ

/-- Section 5.4 of the written proof: the lower bound for the bias. It uses `exists_frequency` at a
ratio slightly below `γ`. -/
theorem bias_lower_small (hr : IsDesign r) (hs : IsLocallyHolder r) (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) {γ : ℝ}
    (hγ : 1 < γ) (hE : γ ∉ exceptional r (density r)) {φ : ℕ → ℝ[X]} (hφ : IsOrthonormal (jacobi α β) φ)
    {closed : Bool} {x : ∀ n : ℕ, Fin n → ℝ} (hx : ∀ n, 2 ≤ n → IsNodes r closed n (x n)) (f : ℝ[X]) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) : ∀ᶠ n : ℕ in atTop,
      biasLimit r (jacobi α β) (density r γ) f - ε ≤ bias (jacobi α β) φ (x n) ⌊γ * n⌋₊ f := by
  by_contra hno
  rw [not_eventually] at hno
  simp only [not_le] at hno
  obtain ⟨G, hG0, hG⟩ := exists_adens_le hα hβ hr
  set Φ := ∫ θ, hatf α β f θ ^ 2 ∂angM with hΦ
  have hΦ0 : 0 ≤ Φ := integral_nonneg fun θ => sq_nonneg _
  set δ := ε / (8 * (Φ + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨q, hq⟩ := exists_poly_density hr hα hβ f (show 0 < ε / 32 by positivity)
  obtain ⟨Q, hQ⟩ : ∃ Q, ∀ θ, |trv q θ| ≤ Q := by
    obtain ⟨Q, hQ⟩ := isCompact_Icc.exists_bound_of_continuousOn (q.continuous.continuousOn (s := Set.Icc (-1 : ℝ) 1))
    exact ⟨Q, fun θ => hQ _ (cos_mem_Icc θ)⟩
  set M := (1 + 1 / δ) * (16 * Q ^ 2) + 1 with hM
  have hM1 : 16 * Q ^ 2 + 1 ≤ M := by
    have : 0 ≤ 1 / δ * (16 * Q ^ 2) := by positivity
    rw [hM]; linarith
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM1
  set C := 64 * Real.pi ^ 6 * G with hC
  have hC0 : 0 < C := by positivity
  obtain ⟨s₀, hs₀, hnear⟩ := dfac_near hr hα hβ f hγ hE (show 0 < ε / 8 by positivity)
  obtain ⟨s, hs0, hsm⟩ := exists_between (show 0 < min (min s₀ 1) (min (γ - 1) (√(ε / (128 * M)) / C)) by
    refine lt_min (lt_min hs₀ one_pos) (lt_min (by linarith) (by positivity)))
  have hs1 : s < s₀ := hsm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hs2 : s < 1 := hsm.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hs3 : s < γ - 1 := hsm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hs4 : s < √(ε / (128 * M)) / C := hsm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set e := C * s with he
  have he0 : 0 < e := by positivity
  have he2 : e ^ 2 ≤ ε / (128 * M) := by
    rw [lt_div_iff₀ hC0, mul_comm] at hs4
    have := pow_le_pow_left₀ he0.le hs4.le 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have he2' : M * (8 * e ^ 2) ≤ ε / 16 := by
    calc M * (8 * e ^ 2) ≤ M * (8 * (ε / (128 * M))) := by gcongr
      _ = ε / 16 := by field_simp; norm_num
  have he1 : e ≤ 1 := by
    have h1 : e ^ 2 ≤ 1 := by
      have : 8 * e ^ 2 ≤ M * (8 * e ^ 2) := le_mul_of_one_le_left (by positivity) (by nlinarith [sq_nonneg Q])
      linarith
    nlinarith
  set ε' := ε / (32 * M) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hε'M : M * (2 * ε') = ε / 16 := by rw [hε']; field_simp; norm_num
  have hγ' : 1 < γ - s := by linarith
  obtain ⟨ψ, hψ, hψA, hψ2, ξ, hξ, hadm, hfreq⟩ :=
    exists_frequency hα hβ hr hs hγ' hφ hx hno (show 0 < s ^ 2 by positivity) hε'0
  have hξs : |ξ| < s := hξ.trans (by nlinarith)
  have hψ1 : ∫ θ, ψ θ ^ 2 ∂angM ≤ 1 := by
    rw [← integral_adens hr]
    exact integral_mono_ae hψ.integrable_sq (adens_integrable hr) (hψA.mono fun θ h => h.2)
  have hB := hnear s hs0 hs1 hγ'.le ξ hξs
  set D := ∫ θ, hatf α β f θ ^ 2 * dfac ξ (mrat r (γ - s) θ) ∂angM with hD
  have hD0 : 0 ≤ D := ((phiLim_facts hr hγ'.le (memLp_hatf hα hβ f)).2 ξ).1
  have hdist : ∫ θ, (hatf α β f θ - trv q θ * ψ θ) ^ 2 ∂angM ≤ ε / 8 := by
    have h1 := dist_to_cut hr hα hβ f hQ hψ
    have h2 : 2 * Q ^ 2 * ε' ≤ M * (2 * ε') := by nlinarith [mul_nonneg (sq_nonneg Q) hε'0.le]
    have h3 := mul_le_mul_of_nonneg_left hψ2 (show 0 ≤ 2 * Q ^ 2 by positivity)
    linarith
  -- one large `n`
  have hlarge : ∀ᶠ n : ℕ in atTop, max (8 / s) (max (2 * ((q.natDegree : ℝ) + 1) / s) ((f.natDegree : ℝ) + 1)) ≤ n :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨n, ⟨hPn, j, u, hu, hphi⟩, hp, hdt, hnl, hn2⟩ := (hfreq.and_eventually
    ((projection_bound hα hβ hr hs hγ'.le hadm hψ hε'0).and
      ((dist_test_eventually hr hα hβ hγ'.le hadm f q hQ hψ closed (show 0 < ε / 8 by positivity)).and
        (hlarge.and (eventually_ge_atTop 2))))).exists
  rw [phiLim, phiN] at hphi
  have key := bias_ge_large (R := 2 * ε') hr hs hα hβ hγ hγ'.le hs0 hφ hn2 (hx n hn2) hnl hG0 hG hQ hψ hψ1 hξ.le he1
    (fun u hu' hnp' hp2 => hp closed (x n) _ j u (hx n hn2) hnp' hp2 hu') hu (by linarith) hδ0
  set A := ∫ θ, (hatf α β f θ - trv q θ * ψ θ *
        (wave (-ξ) (phs r closed n θ) * vmul ξ (mrat r (γ - s) θ) (phs r closed n θ)).re) ^ 2 ∂angM with hA
  have hA1 : A ≤ Φ + 1 := by linarith
  have hA2 : δ * A ≤ ε / 8 := by
    calc δ * A ≤ δ * (Φ + 1) := by gcongr
      _ = ε / 8 := by rw [hδ]; field_simp
  have hM2 : (1 + 1 / δ) * (16 * Q ^ 2 * (2 * ε' + 8 * e ^ 2)) ≤ ε / 8 := by
    calc (1 + 1 / δ) * (16 * Q ^ 2 * (2 * ε' + 8 * e ^ 2)) = (M - 1) * (2 * ε' + 8 * e ^ 2) := by rw [hM]; ring
      _ ≤ M * (2 * ε' + 8 * e ^ 2) := by
          refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ ε / 8 := by rw [mul_add, hε'M]; linarith
  linarith

theorem bias_nonneg (hr : IsDesign r) (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) {φ : ℕ → ℝ[X]}
    (hφ : IsOrthonormal (jacobi α β) φ) {closed : Bool} {n p : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : IsNodes r closed n x) (hnp : n ≤ p) {f : ℝ[X]} (hf : f.degree < p) : 0 ≤ bias (jacobi α β) φ x p f := by
  obtain ⟨q, -, h, -⟩ := residual_props hr hα hβ hφ hn hx hnp hf
  rw [h, normSq_eq_integral hα hβ]
  exact integral_nonneg fun θ => sq_nonneg _

/-- **Part (5), the bias.** Let `ρ = r η` be a design density with `r` locally Hölder continuous on
`(-1, 1)` and with nodes `x` under one of the two rules, let `φ` be orthonormal for a Jacobi weight
`w` with exponents at least `-1/2`, and let `𝓔` be the set of exceptional ratios. Put `B_γ(f) =
∫_{-1}^{1} f² (1 - 1/(1 + 2 ⌊h_γ/(2ρ)⌋)) w dx`.

* For every fixed `γ ≥ 1` outside `𝓔` and every real polynomial `f`, `B(n, ⌊γ n⌋; f) → B_γ(f)`.
* For every `f`, `B_γ(f)` is nondecreasing in `γ` on `[1, ∞)` and continuous on `[1, ∞)` at every
  `γ ≥ 1` outside `𝓔`, and `B_1(f) = 0`.
* If `γ > γ₊` is not in `𝓔`, then `B_γ(f) = 0` for every real polynomial `f` if and only if
  `γ ≤ 2 γ₋`. -/
theorem bias_limit (r : ℝ → ℝ) (hr : IsDesign r) (hs : IsLocallyHolder r) (α β : ℝ)
    (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) (φ : ℕ → ℝ[X]) (hφ : IsOrthonormal (jacobi α β) φ)
    (closed : Bool) (x : ∀ n : ℕ, Fin n → ℝ) (hx : ∀ n, 2 ≤ n → IsNodes r closed n (x n)) :
    (∀ γ : ℝ, 1 ≤ γ → γ ∉ exceptional r (density r) → ∀ f : ℝ[X],
        Tendsto (fun n : ℕ => bias (jacobi α β) φ (x n) ⌊γ * n⌋₊ f) atTop
          (𝓝 (biasLimit r (jacobi α β) (density r γ) f))) ∧
      (∀ f : ℝ[X],
        MonotoneOn (fun γ => biasLimit r (jacobi α β) (density r γ) f) (Set.Ici 1) ∧
          (∀ γ : ℝ, 1 ≤ γ → γ ∉ exceptional r (density r) →
            ContinuousWithinAt (fun γ => biasLimit r (jacobi α β) (density r γ) f)
              (Set.Ici 1) γ) ∧
          biasLimit r (jacobi α β) (density r 1) f = 0) ∧
      ∀ γ : ℝ, ratioMax r < γ → γ ∉ exceptional r (density r) →
        ((∀ f : ℝ[X], biasLimit r (jacobi α β) (density r γ) f = 0) ↔ γ ≤ 2 * ratioMin r) := by
  refine ⟨fun γ hγ hE f => ?_, fun f => ⟨biasLimit_mono hr hα hβ f, fun γ hγ hE =>
    biasLimit_continuousWithinAt hr hα hβ f hγ hE, biasLimit_one hr hα hβ f⟩, fun γ hγ hE =>
    biasLimit_zero_iff hr hα hβ hγ hE⟩
  have hdeg : ∀ᶠ n : ℕ in atTop, f.degree < ((⌊γ * n⌋₊ : ℕ) : WithBot ℕ) := by
    filter_upwards [eventually_ge_atTop (f.natDegree + 1)] with n hn
    have h1 := le_floor_ratio hγ n
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : f.natDegree < ⌊γ * n⌋₊))
  have hup : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, bias (jacobi α β) φ (x n) ⌊γ * n⌋₊ f ≤
      biasLimit r (jacobi α β) (density r γ) f + ε := fun ε hε => by
    filter_upwards [bias_upper hr hs hα hβ hγ hE hφ f hε, hdeg, eventually_ge_atTop 2] with n h1 h2 h3
    exact h1 closed (x n) _ (hx n h3) (le_floor_ratio hγ n) (Nat.floor_le (by positivity)) h2
  have hlow : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, biasLimit r (jacobi α β) (density r γ) f - ε ≤
      bias (jacobi α β) φ (x n) ⌊γ * n⌋₊ f := fun ε hε => by
    rcases eq_or_lt_of_le hγ with h | h
    · rw [← h, biasLimit_one hr hα hβ f]
      filter_upwards [hdeg, eventually_ge_atTop 2] with n h2 h3
      rw [← h] at h2
      linarith [bias_nonneg hr hα hβ hφ h3 (hx n h3) (le_floor_ratio le_rfl n) h2]
    · filter_upwards [bias_lower_small hr hs hα hβ h hE hφ hx f (lt_min hε one_pos) (min_le_right _ _)] with n hn
      linarith [min_le_left ε 1]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [hlow _ (half_pos (sub_pos.2 ha))] with n hn
    linarith
  · filter_upwards [hup _ (half_pos (sub_pos.2 ha))] with n hn
    linarith

end

end ExponentialWindow
