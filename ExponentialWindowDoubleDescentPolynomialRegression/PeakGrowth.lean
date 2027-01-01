/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.NodeFacts
public import ExponentialWindowDoubleDescentPolynomialRegression.Growth

/-!
# Lemma 3 of the written proof, and the lower bound for the variance above the peak

Let `n ≤ p ≤ Γ n` and `γ = p/n`. A polynomial of degree at most `p` that vanishes at the nodes is at most
its maximum times `e^{n (U(x) - max U)}` up to a power of `n`, with `U` the potential of `h_γ`. All
constants are uniform in `p`. This gives the lower bound for the norm of the interpolant that is `1` at one
node and `0` at the others.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

section

variable {r : ℝ → ℝ} (hr : IsDesign r)

/-- The part of the extremal density above the node density. -/
def excess (r : ℝ → ℝ) (γ x : ℝ) : ℝ := density r γ x - rho r x

theorem ang_excess (r : ℝ → ℝ) (γ θ : ℝ) : ang (excess r γ) θ = dens r γ θ - ang (rho r) θ := by
  simp only [ang, excess, dens]
  ring

include hr in
theorem isCirc_ang_rho : IsCirc (ang (rho r)) (ratioMax r) :=
  isCirc_ang hr.intervalIntegrable_rho hr.rho_bound

include hr in
theorem isCirc_excess {γ : ℝ} (hγ : 0 < γ) :
    IsCirc (ang (excess r γ)) (max (ratioMax r) γ + ratioMax r) := by
  have h := (isCirc_dens hr hγ).sub (isCirc_ang_rho hr)
  have e : ang (excess r γ) = fun θ => dens r γ θ - ang (rho r) θ := funext (ang_excess r γ)
  rw [e]
  exact h

include hr in
theorem excess_integrable {γ : ℝ} (hγ : 0 < γ) : IntervalIntegrable (excess r γ) volume (-1) 1 :=
  (density_isExtremal hr hγ).integrable.sub hr.intervalIntegrable_rho

include hr in
theorem integral_excess {γ : ℝ} (hγ : 0 < γ) : ∫ x in (-1 : ℝ)..1, excess r γ x = γ - 1 := by
  have h := intervalIntegral.integral_sub (density_isExtremal hr hγ).integrable
    hr.intervalIntegrable_rho
  rw [(density_isExtremal hr hγ).mass, hr.mass] at h
  exact h

include hr in
theorem excess_nonneg {γ : ℝ} (hγ : 1 ≤ γ) :
    ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), 0 ≤ excess r γ x := by
  have h : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), rho r x ≤ density r γ x := by
    rcases hγ.eq_or_lt with rfl | h1
    · exact ((density_isExtremal hr one_pos).at_one rfl).mono fun x h => h.ge
    · exact ((density_isExtremal hr (by linarith)).above h1).1
  exact h.mono fun x hx => sub_nonneg.2 hx

include hr in
theorem cpot_excess {γ : ℝ} (hγ : 0 < γ) (φ : ℝ) : cpot 0 (ang (excess r γ)) φ =
    cpot 0 (dens r γ) φ - cpot 0 (ang (rho r)) φ := by
  have e : ang (excess r γ) = fun θ => dens r γ θ - ang (rho r) θ := funext (ang_excess r γ)
  rw [e]
  exact cpot_sub (isCirc_dens hr hγ) (isCirc_ang_rho hr) 0 φ

include hr in
theorem potential_rho_cos (φ : ℝ) :
    potential (rho r) (Real.cos φ) = 2 * cpot 0 (ang (rho r)) φ - Real.log 2 := by
  rw [potential_cos (isCirc_ang_rho hr), hr.mass, mul_one]

include hr in
theorem potential_excess_cos {γ : ℝ} (hγ : 0 < γ) (φ : ℝ) : potential (excess r γ) (Real.cos φ) =
    2 * (cpot 0 (dens r γ) φ - cpot 0 (ang (rho r)) φ) - Real.log 2 * (γ - 1) := by
  rw [potential_cos (isCirc_excess hr hγ), integral_excess hr hγ, cpot_excess hr hγ]

/-! ## The products over the nodes -/

include hr in
theorem exists_node_prod : ∃ C : ℝ, 0 ≤ C ∧ ∀ (closed : Bool) (n : ℕ), 2 ≤ n → ∀ x : Fin n → ℝ,
    IsNodes r closed n x → ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      (∏ i, |y - x i| ≤ Real.exp (n * potential (rho r) y + C * Real.log n)) ∧
      (∀ i, ∏ j ∈ Finset.univ.erase i, |y - x j| ≤
        Real.exp (n * potential (rho r) y + C * Real.log n)) ∧
      (∃ i, Real.exp (n * potential (rho r) y - C * Real.log n) ≤
        ∏ j ∈ Finset.univ.erase i, |y - x j|) ∧
      ∀ i, y = x i → Real.exp (n * potential (rho r) y - C * Real.log n) ≤
        ∏ j ∈ Finset.univ.erase i, |y - x j| := by
  obtain ⟨k, hk⟩ := exists_node_sep hr
  have hr1 := hr.one_le_ratioMax
  obtain ⟨C, hC, H⟩ := exists_prod_bounds (ratioMax r) 3 1 k
  refine ⟨C, hC, fun closed n hn x hx y hy => ?_⟩
  have hd := hx.disc hr hn
  have hsep := hk closed n hn x hx
  have hsep' : ∀ i j, i ≠ j → 2 * (1 / (n : ℝ) ^ k) ≤ |x i - x j| := fun i j hij => by
    rw [mul_one_div]
    exact hsep i j hij
  have hmass : |∫ y in (-1 : ℝ)..1, rho r y| ≤ ratioMax r := by rwa [hr.mass, abs_one]
  have h3 : Disc Finset.univ x n (rho r) 3 := fun z hz =>
    ⟨(hd z hz).1.trans (by norm_num), (hd z hz).2.trans (by norm_num)⟩
  have h4 : ∀ i, Disc (Finset.univ.erase i) x n (rho r) 3 := fun i z hz =>
    ⟨((hd.erase i) z hz).1.trans (by norm_num), ((hd.erase i) z hz).2.trans (by norm_num)⟩
  have K := H n hn (Fin n) Finset.univ x n (rho r) (Nat.cast_nonneg _) (by linarith)
    hr.intervalIntegrable_rho (isCirc_ang_rho hr) hmass (fun i _ => (hx i).1) h3 y hy
  have K' := fun i => H n hn (Fin n) (Finset.univ.erase i) x n (rho r) (Nat.cast_nonneg _)
    (by linarith) hr.intervalIntegrable_rho (isCirc_ang_rho hr) hmass (fun i _ => (hx i).1) (h4 i) y hy
  refine ⟨K.1, fun i => (K' i).1, ?_, fun i hi => (K' i).2 fun j hj => ?_⟩
  · obtain ⟨i, hi⟩ := exists_nearest hn hsep' y
    exact ⟨i, (K' i).2 fun j hj => hi j (Finset.ne_of_mem_erase hj)⟩
  · rw [hi]
    have h5 := hsep' i j (Finset.ne_of_mem_erase hj).symm
    have h6 : 0 ≤ 1 / (n : ℝ) ^ k := by positivity
    linarith

/-! ## Lemma 3 -/

include hr in
/-- Where the extremal potential is not maximal, the excess vanishes. -/
theorem eq_pmax_of_not_nearZero {γ : ℝ} (hγ : 1 ≤ γ) (a : ℝ) {φ : ℝ}
    (h : ¬NearZero (fun θ => a * ang (excess r γ) θ) φ) :
    cpot 0 (dens r γ) φ = pmax (dens r γ) := by
  rcases Upper.eq_or_near (isCirc_dens hr (by linarith)) (dens_upper hr hγ) φ with h1 | ⟨δ, hδ, h1⟩
  · exact h1
  · refine absurd ⟨δ, hδ, ?_⟩ h
    filter_upwards [h1, ae_shift (ang_rho r) φ] with t h2 h3 h4
    rw [ang_excess, h2 h4, h3, circRatio, sub_self, mul_zero]

include hr in
/-- Lemma 3 of the written proof: a polynomial of degree at most `p` that vanishes at all nodes
grows at most like `exp(n (L - l))` away from its maximum, up to a power of `n`, uniformly in `n ≤ p
≤ Γ n`. -/
theorem exists_growth (Γ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (closed : Bool) (n : ℕ), 2 ≤ n →
    ∀ x : Fin n → ℝ, IsNodes r closed n x → ∀ p : ℕ, n ≤ p → (p : ℝ) ≤ Γ * n →
      ∀ u : ℝ[X], u.natDegree ≤ p → (∀ i, u.eval (x i) = 0) → ∀ M : ℝ,
        (∀ y ∈ Set.Icc (-1 : ℝ) 1, |u.eval y| ≤ M) → ∀ φ : ℝ,
          |u.eval (Real.cos φ)| ≤ M * Real.exp (2 * n *
            (cpot 0 (dens r ((p : ℝ) / n)) φ - pmax (dens r ((p : ℝ) / n))) + C * Real.log n) := by
  obtain ⟨C, hC, H⟩ := exists_node_prod hr
  set G := max Γ 1 with hG
  have hG1 : 1 ≤ G := le_max_right _ _
  set C1 := |Real.log (2 * G ^ 2)| / Real.log 2 + 2 with hC1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * C + C1, by positivity, ?_⟩
  intro closed n hn x hx p hnp hpΓ u hu hu0 M hM φ
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨by norm_num, zero_le_one⟩)
  have hinj := (hx.strictMono hr hn).injective
  set γ := (p : ℝ) / n with hγ
  have hγ1 : 1 ≤ γ := (one_le_div hn0).2 (by exact_mod_cast hnp)
  have hγ0 : 0 < γ := by linarith
  have hmc := isCirc_dens hr hγ0
  have hec := isCirc_excess hr hγ0
  have hnγ : (n : ℝ) * γ = p := by rw [hγ]; field_simp
  -- divide by the nodes
  obtain ⟨Q, hQ⟩ : ∏ i, (X - Polynomial.C (x i)) ∣ u :=
    Finset.prod_dvd_of_coprime (fun i _ j _ hij => pairwise_coprime_X_sub_C hinj hij) fun i _ =>
      dvd_iff_isRoot.2 (hu0 i)
  rcases eq_or_ne u 0 with hu00 | hu00
  · rw [hu00, eval_zero, abs_zero]
    positivity
  have hQ0 : Q ≠ 0 := fun h => hu00 (by rw [hQ, h, mul_zero])
  have hmon : (∏ i, (X - Polynomial.C (x i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hQd : Q.natDegree ≤ p - n := by
    have h1 : u.natDegree = n + Q.natDegree := by
      rw [hQ, hmon.natDegree_mul' hQ0, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
      simp
    omega
  have hom : ∀ y, |u.eval y| = (∏ i, |y - x i|) * |Q.eval y| := fun y => by
    rw [hQ, eval_mul, abs_mul, eval_prod, Finset.abs_prod]
    simp
  -- (3.3)
  have h33 : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |Q.eval y| ≤
      M * Real.exp ((C + C1) * Real.log n - n * potential (rho r) y) := fun y hy => by
    obtain ⟨-, -, ⟨i, hi⟩, -⟩ := H closed n hn x hx y hy
    have h1 : u = (X - Polynomial.C (x i)) * ((∏ j ∈ Finset.univ.erase i, (X - Polynomial.C (x j))) * Q) := by
      rw [hQ, ← mul_assoc, Finset.mul_prod_erase Finset.univ (fun j => X - Polynomial.C (x j))
        (Finset.mem_univ i)]
    have h2 := abs_div_le (K := 4 * (p : ℝ) ^ 2 * M / (1 - -1)) h1 (convex_Icc (-1 : ℝ) 1) (hx i).1
      (fun z hz => abs_deriv_le hu (by norm_num) hM hz) hy
    have h3 : |((∏ j ∈ Finset.univ.erase i, (X - Polynomial.C (x j))) * Q).eval y| =
        (∏ j ∈ Finset.univ.erase i, |y - x j|) * |Q.eval y| := by
      rw [eval_mul, abs_mul, eval_prod, Finset.abs_prod]
      simp
    rw [h3] at h2
    have h4 : 4 * (p : ℝ) ^ 2 * M / (1 - -1) ≤ M * Real.exp (C1 * Real.log n) := by
      have h5 : (p : ℝ) ≤ G * n := hpΓ.trans (by gcongr; exact le_max_left _ _)
      have h6 := mul_rpow_le (c := 2 * G ^ 2) (by positivity) 2 hn
      rw [Real.rpow_two] at h6
      calc 4 * (p : ℝ) ^ 2 * M / (1 - -1) = 2 * (p : ℝ) ^ 2 * M := by ring
        _ ≤ 2 * (G * n) ^ 2 * M := by gcongr
        _ = M * (2 * G ^ 2 * (n : ℝ) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h6 hM0
    have h5 : Real.exp (n * potential (rho r) y - C * Real.log n) * |Q.eval y| ≤
        M * Real.exp (C1 * Real.log n) :=
      (mul_le_mul_of_nonneg_right hi (abs_nonneg _)).trans (h2.trans h4)
    rw [mul_comm, ← le_div_iff₀ (Real.exp_pos _), mul_div_assoc, ← Real.exp_sub] at h5
    refine h5.trans (le_of_eq ?_)
    congr 2
    ring
  set A := M * Real.exp ((C + C1) * Real.log n - 2 * n * pmax (dens r γ) + n * Real.log 2) with hA
  have hA0 : 0 ≤ A := by positivity
  have hle : ∀ ψ, cpot 0 (dens r γ) ψ = pmax (dens r γ) → |Q.eval (Real.cos ψ)| ≤
      A * Real.exp (2 * n * (cpot 0 (dens r γ) ψ - cpot 0 (ang (rho r)) ψ)) := fun ψ hψ => by
    refine (h33 _ (cos_mem_Icc ψ)).trans (le_of_eq ?_)
    rw [potential_rho_cos hr, hA, mul_assoc, ← Real.exp_add, hψ]
    congr 2
    ring
  -- the bound for the quotient everywhere
  have hQall : |Q.eval (Real.cos φ)| ≤
      A * Real.exp (2 * n * (cpot 0 (dens r γ) φ - cpot 0 (ang (rho r)) φ)) := by
    have hce : ∀ ψ, cpot 0 (fun θ => 2 * (n : ℝ) * ang (excess r γ) θ) ψ =
        2 * n * (cpot 0 (dens r γ) ψ - cpot 0 (ang (rho r)) ψ) := fun ψ => by
      rw [cpot_const_mul, cpot_excess hr hγ0]
    have hav : cavg (fun θ => 2 * (n : ℝ) * ang (excess r γ) θ) = 2 * (p - n) := by
      rw [cavg_const_mul, ← integral_eq_cavg, integral_excess hr hγ0]
      linarith
    rcases hnp.eq_or_lt with h0 | h0
    · -- the constant quotient
      obtain ⟨ψ, hψ⟩ := (isGreatest_pmax hmc).1
      have hγe : γ = 1 := by
        rw [hγ, ← h0]
        exact div_self hn0.ne'
      have hconst : ∀ y z, Q.eval y = Q.eval z := fun y z => by
        rw [eq_C_of_natDegree_le_zero (hQd.trans (by omega)), eval_C, eval_C]
      have hsame : ∀ ψ, cpot 0 (dens r γ) ψ = cpot 0 (ang (rho r)) ψ := fun ψ => by
        refine cpot_congr_ae ?_ 0 ψ
        rw [hγe]
        filter_upwards [dens_one hr, ang_rho r] with θ h1 h2
        rw [h1, h2, circRatio]
      have h1 := hle ψ hψ
      rw [hsame, sub_self] at h1 ⊢
      rwa [hconst _ (Real.cos ψ)]
    · have h1 := bw_bound (hec.const_mul (2 * (n : ℝ))) hQd (by
        rw [hav, Nat.cast_sub hnp]
        linarith) (by
        rw [hav]
        have : (n : ℝ) < p := by exact_mod_cast h0
        linarith) hA0 (fun ψ hψ => by
        rw [hce]
        exact hle ψ (eq_pmax_of_not_nearZero hr hγ1 _ hψ)) φ
      rwa [hce] at h1
  rw [hom]
  have h5 := (H closed n hn x hx _ (cos_mem_Icc φ)).1
  calc (∏ i, |Real.cos φ - x i|) * |Q.eval (Real.cos φ)| ≤
        Real.exp (n * potential (rho r) (Real.cos φ) + C * Real.log n) *
          (A * Real.exp (2 * n * (cpot 0 (dens r γ) φ - cpot 0 (ang (rho r)) φ))) :=
        mul_le_mul h5 hQall (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := by
        rw [potential_rho_cos hr, hA, mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
        congr 2
        ring

/-! ## The lower bound -/

include hr in
/-- The norm of the interpolant that is `1` at the node `x_i` and `0` at the other nodes. -/
theorem exists_normSq_lower {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) (Γ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (closed : Bool) (n : ℕ), 2 ≤ n → ∀ x : Fin n → ℝ, IsNodes r closed n x →
      ∀ p : ℕ, n ≤ p → (p : ℝ) ≤ Γ * n → ∀ (i : Fin n) (q : ℝ[X]), q.degree < p →
        (∀ j, q.eval (x j) = if j = i then 1 else 0) →
          Real.exp (4 * n * (pmax (dens r ((p : ℝ) / n)) -
            cpot 0 (dens r ((p : ℝ) / n)) (Real.arccos (x i))) - C * Real.log n) ≤
              normSq (jacobi α β) q := by
  obtain ⟨C, hC, H⟩ := exists_growth hr Γ
  obtain ⟨C', hC', H'⟩ := exists_sq_sup_le hα hβ Γ
  set G := max Γ (ratioMax r) with hG
  have hr1 := hr.one_le_ratioMax
  have hG1 : 1 ≤ G := hr1.trans (le_max_right _ _)
  set C1 := |Real.log (8 * G ^ 2 * Real.exp (8 * G))| / Real.log 2 + 6 with hC1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * (C + C1) + C', by positivity, ?_⟩
  intro closed n hn x hx p hnp hpΓ i q hq hqx
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set γ := (p : ℝ) / n with hγ
  have hγ1 : 1 ≤ γ := (one_le_div hn0).2 (by exact_mod_cast hnp)
  have hγ0 : 0 < γ := by linarith
  have hγΓ : γ ≤ Γ := (div_le_iff₀ hn0).2 hpΓ
  have hmc : IsCirc (dens r γ) G := (isCirc_dens hr hγ0).mono
    (max_le (le_max_right _ _) (hγΓ.trans (le_max_left _ _)))
  have hqd : q.natDegree < p := by
    rcases eq_or_ne q 0 with h | h
    · rw [h, natDegree_zero]
      omega
    · exact (natDegree_lt_iff_degree_lt h).2 hq
  -- the maximum
  obtain ⟨y₀, hy₀, hmax⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, by norm_num⟩ (q.continuous.abs.continuousOn)
  set S := |q.eval y₀| with hS
  have hS0 : 0 ≤ S := abs_nonneg _
  have hSle : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |q.eval y| ≤ S := fun y hy => hmax hy
  have hS2 : S ^ 2 ≤ Real.exp (C' * Real.log n) * normSq (jacobi α β) q := by
    rw [hS, sq_abs]
    refine H' n hn q (le_trans ?_ hpΓ) y₀ hy₀
    exact_mod_cast hqd.le
  set u := (X - Polynomial.C (x i)) * q with hu
  have hud : u.natDegree ≤ p := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_sub_C]
    omega
  have hu0 : ∀ j, u.eval (x j) = 0 := fun j => by
    rw [hu, eval_mul, hqx]
    split_ifs with h
    · rw [h]
      simp
    · rw [mul_zero]
  have huS : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |u.eval y| ≤ 2 * S := fun y hy => by
    rw [hu, eval_mul, abs_mul]
    refine mul_le_mul ?_ (hSle y hy) (abs_nonneg _) (by norm_num)
    simp only [eval_sub, eval_X, eval_C]
    exact abs_le.2 ⟨by linarith [hy.1, (hx i).1.2], by linarith [hy.2, (hx i).1.1]⟩
  have hgr := H closed n hn x hx p hnp hpΓ u hud hu0 (2 * S) huS
  rw [← hγ] at hgr
  set θ := Real.arccos (x i) with hθ
  set E := 2 * n * (cpot 0 (dens r γ) θ - pmax (dens r γ)) with hE
  -- a short interval at the node
  set ℓ := 1 / (n : ℝ) ^ 4 with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  have hℓ1 : ℓ ≤ 1 := by
    rw [hℓ, div_le_one (by positivity)]
    exact one_le_pow₀ (by linarith)
  obtain ⟨a, ha1, ha2, ha3⟩ : ∃ a, -1 ≤ a ∧ a + ℓ ≤ 1 ∧ x i ∈ Set.Icc a (a + ℓ) := by
    rcases le_total (x i) 0 with h | h
    · exact ⟨x i, (hx i).1.1, by linarith, ⟨le_rfl, by linarith⟩⟩
    · exact ⟨x i - ℓ, by linarith, by linarith [(hx i).1.2], ⟨by linarith, by linarith⟩⟩
  have hloc : ∀ y ∈ Set.Icc a (a + ℓ), |u.eval y| ≤
      2 * S * Real.exp (E + 8 * G + C * Real.log n) := fun y hy => by
    have hy1 : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨ha1.trans hy.1, hy.2.trans ha2⟩
    have h1 := hgr (Real.arccos y)
    rw [Real.cos_arccos hy1.1 hy1.2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
    have h2 := abs_cpot_zero_sub_le hmc (Real.arccos y) θ
    have h3 := abs_arccos_sub_le hy1 (hx i).1
    have h4 : √|y - x i| ≤ 1 / (n : ℝ) ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      calc |y - x i| ≤ ℓ := abs_le.2 ⟨by linarith [hy.1, ha3.2], by linarith [hy.2, ha3.1]⟩
        _ = _ := by rw [hℓ]; ring
    have h5 : √|Real.arccos y - θ| ≤ 2 / n := by
      rw [Real.sqrt_le_left (by positivity)]
      calc |Real.arccos y - θ| ≤ Real.pi * √|y - x i| := h3
        _ ≤ 4 * (1 / (n : ℝ) ^ 2) := by
            have := Real.pi_le_four
            gcongr
        _ = _ := by ring
    have h6 : cpot 0 (dens r γ) (Real.arccos y) - cpot 0 (dens r γ) θ ≤ 2 * G * (2 / n) :=
      (le_abs_self _).trans (h2.trans (by gcongr))
    have h7 : 2 * (n : ℝ) * (2 * G * (2 / n)) = 8 * G := by
      field_simp
      norm_num
    have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 * (n : ℝ) by positivity)
    rw [h7] at h8
    rw [hE]
    linarith
  have hder : u.derivative.eval (x i) = 1 := by
    rw [hu, derivative_mul]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul,
      eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, hqx, ite_true]
  have h1 := abs_deriv_le hud (show a < a + ℓ by linarith) hloc ha3
  rw [hder, abs_one] at h1
  have h2 : 1 ≤ S * Real.exp (E + (C + C1) * Real.log n) := by
    refine h1.trans ?_
    have h3 : (p : ℝ) ≤ G * n := hpΓ.trans (by gcongr; exact le_max_left _ _)
    have h4 := mul_rpow_le (c := 8 * G ^ 2 * Real.exp (8 * G)) (by positivity) 6 hn
    have h5 : (n : ℝ) ^ (6 : ℝ) = (n : ℝ) ^ 6 := by exact_mod_cast Real.rpow_natCast (n : ℝ) 6
    rw [h5] at h4
    calc 4 * (p : ℝ) ^ 2 * (2 * S * Real.exp (E + 8 * G + C * Real.log n)) / (a + ℓ - a) =
          8 * (p : ℝ) ^ 2 * (n : ℝ) ^ 4 * S * Real.exp (E + 8 * G + C * Real.log n) := by
          rw [add_sub_cancel_left, hℓ]
          field_simp
          ring
      _ ≤ 8 * (G * n) ^ 2 * (n : ℝ) ^ 4 * S * Real.exp (E + 8 * G + C * Real.log n) := by gcongr
      _ = S * (8 * G ^ 2 * Real.exp (8 * G) * (n : ℝ) ^ 6) * Real.exp (E + C * Real.log n) := by
          rw [show E + 8 * G + C * Real.log n = 8 * G + (E + C * Real.log n) by ring, Real.exp_add]
          ring
      _ ≤ S * Real.exp (C1 * Real.log n) * Real.exp (E + C * Real.log n) := by gcongr
      _ = _ := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have h3 : Real.exp (-(E + (C + C1) * Real.log n)) ≤ S := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    exact h2
  have h4 : Real.exp (-(E + (C + C1) * Real.log n)) ^ 2 ≤ S ^ 2 := by gcongr
  rw [← Real.exp_nat_mul] at h4
  have h5 := h4.trans hS2
  rw [mul_comm (Real.exp (C' * _)), ← div_le_iff₀ (Real.exp_pos _), ← Real.exp_sub] at h5
  refine le_trans (Real.exp_le_exp.2 (le_of_eq ?_)) h5
  rw [hE]
  push_cast
  ring

end

end ExponentialWindow
