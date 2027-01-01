/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Design

/-!
# The fit, the variance and the mean squared error

The variance is the sum of the squared norms of the fits to the unit vectors. At distinct nodes the fit is a
projection for `p ≤ n` and the interpolant of least norm for `p ≥ n`. These are the variational forms
(3.2) of the written proof. Adapted from the Lean package of our earlier result on equispaced nodes.
-/

@[expose] public section

noncomputable section

namespace ExponentialWindow

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Matrix

theorem fit_eq_comb (φ : ℕ → ℝ[X]) {n : ℕ} (x : Fin n → ℝ) (p : ℕ) (y : Fin n → ℝ) :
    fit φ x p y = comb φ p (pinv (design φ x p) *ᵥ y) := rfl

/-- The fit as a linear function of the data. -/
def fitLin (φ : ℕ → ℝ[X]) {n : ℕ} (x : Fin n → ℝ) (p : ℕ) : (Fin n → ℝ) →ₗ[ℝ] ℝ[X] :=
  comb φ p ∘ₗ (pinv (design φ x p)).mulVecLin

theorem fitLin_apply (φ : ℕ → ℝ[X]) {n : ℕ} (x : Fin n → ℝ) (p : ℕ) (y : Fin n → ℝ) :
    fitLin φ x p y = fit φ x p y := rfl

theorem fit_eq_sum (φ : ℕ → ℝ[X]) {n : ℕ} (x : Fin n → ℝ) (p : ℕ) (y : Fin n → ℝ) :
    fit φ x p y = ∑ i, y i • fit φ x p (Pi.single i 1) := by
  simp only [← fitLin_apply, ← map_smul, ← map_sum]
  congr 1
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem variance_nonneg (φ : ℕ → ℝ[X]) {n : ℕ} (x : Fin n → ℝ) (p : ℕ) : 0 ≤ variance φ x p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

section
variable {w : ℝ → ℝ} (hw : IsWeight w) {φ : ℕ → ℝ[X]} (hφ : IsOrthonormal w φ)
include hw hφ

omit hw in
theorem degree_fit_lt {n : ℕ} (x : Fin n → ℝ) (p : ℕ) (y : Fin n → ℝ) : (fit φ x p y).degree < p :=
  degree_comb_lt hφ _

/-- The variance as a sum of squared norms of polynomials. -/
theorem variance_eq_sum {n : ℕ} (x : Fin n → ℝ) (p : ℕ) :
    variance φ x p = ∑ i, normSq w (fit φ x p (Pi.single i 1)) := by
  rw [variance, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fit_eq_comb, normSq_comb hw hφ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mulVec_single_one]
  rfl

/-- For `p ≤ n` a polynomial of degree less than `p` is its own fit. -/
theorem fit_eval_of_le {n p : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (hpn : p ≤ n) {q : ℝ[X]} (hq : q.degree < p) :
    fit φ x p (fun i => q.eval (x i)) = q := by
  obtain ⟨c, rfl⟩ := exists_comb hw hφ hq
  rw [fit_eq_comb]
  congr 1
  have : (fun i => (comb φ p c).eval (x i)) = design φ x p *ᵥ c := by
    ext i
    exact eval_comb φ x p c i
  rw [this, mulVec_mulVec, pinv_mul_design hw hφ hx hpn, one_mulVec]

/-- For `p ≥ n` the fit interpolates. -/
theorem eval_fit {n p : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (hnp : n ≤ p) (y : Fin n → ℝ) (i : Fin n) :
    (fit φ x p y).eval (x i) = y i := by
  rw [fit_eq_comb, eval_comb, mulVec_mulVec, design_mul_pinv hw hφ hx hnp, one_mulVec]

/-- The fit is orthogonal to the polynomials that vanish at all nodes. -/
theorem form_fit_eq_zero {n p : ℕ} {x : Fin n → ℝ} (y : Fin n → ℝ) {q : ℝ[X]}
    (hx : Function.Injective x) (hq : q.degree < p) (h : ∀ i, q.eval (x i) = 0) :
    form w hw (fit φ x p y) q = 0 := by
  rcases le_total p n with hpn | hnp
  · rw [eq_zero_of_nodes hx hpn hq h, map_zero]
  obtain ⟨c, rfl⟩ := exists_comb hw hφ hq
  have hc : design φ x p *ᵥ c = 0 := by
    ext i
    rw [← eval_comb, h i]
    rfl
  set A := design φ x p with hA
  have h1 : pinv A = pinv A * A * pinv A := by
    rw [Matrix.mul_assoc, design_mul_pinv hw hφ hx hnp, Matrix.mul_one]
  rw [fit_eq_comb, form_comb hw hφ, ← hA]
  change (pinv A *ᵥ y) ⬝ᵥ c = 0
  rw [h1, ← mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
    isSymm_pinv_mul, ← mulVec_mulVec, hc, mulVec_zero, zero_dotProduct]

/-- The interpolant has the least norm. -/
theorem normSq_eq_add_of_interp {n p : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (hnp : n ≤ p) (y : Fin n → ℝ) {q : ℝ[X]}
    (hq : q.degree < p) (h : ∀ i, q.eval (x i) = y i) :
    normSq w q = normSq w (fit φ x p y) + normSq w (q - fit φ x p y) := by
  have h0 := form_fit_eq_zero hw hφ y (q := q - fit φ x p y) hx
    ((degree_sub_le _ _).trans_lt (max_lt hq (degree_fit_lt hφ x p y))) fun i => by
      rw [eval_sub, h, eval_fit hw hφ hx hnp, sub_self]
  have h1 : q = fit φ x p y + (q - fit φ x p y) := by ring
  nth_rw 1 [h1]
  rw [normSq_eq_form hw, normSq_eq_form hw, normSq_eq_form hw]
  simp only [map_add, LinearMap.add_apply, h0, form_comm hw (q - fit φ x p y) (fit φ x p y)]
  ring

omit hφ in
theorem normSq_nonneg_of_comb {p : ℕ} (hφ : IsOrthonormal w φ) {q : ℝ[X]} (hq : q.degree < p) :
    0 ≤ normSq w q := by
  obtain ⟨c, rfl⟩ := exists_comb hw hφ hq
  rw [normSq_comb hw hφ]
  positivity

theorem normSq_pos_of_ne {p : ℕ} {q : ℝ[X]} (hq : q.degree < p) (h : q ≠ 0) :
    0 < normSq w q := by
  obtain ⟨c, rfl⟩ := exists_comb hw hφ hq
  refine lt_of_le_of_ne (normSq_nonneg_of_comb hw hφ hq) fun h0 => h ?_
  rw [normSq_comb hw hφ, eq_comm, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h0
  have : c = 0 := by
    ext k
    simpa using h0 k (Finset.mem_univ k)
  rw [this, map_zero]

theorem normSq_fit_le {n p : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (hnp : n ≤ p) (y : Fin n → ℝ) {q : ℝ[X]}
    (hq : q.degree < p) (h : ∀ i, q.eval (x i) = y i) :
    normSq w (fit φ x p y) ≤ normSq w q := by
  rw [normSq_eq_add_of_interp hw hφ hx hnp y hq h]
  exact le_add_of_nonneg_right (normSq_nonneg_of_comb hw hφ
    ((degree_sub_le _ _).trans_lt (max_lt hq (degree_fit_lt hφ x p y))))

/-- Upper bound of the variance for `p ≥ n` by interpolating polynomials. -/
theorem variance_le_of_interp {n p : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (hnp : n ≤ p) (q : Fin n → ℝ[X])
    (hq : ∀ i, (q i).degree < p) (h : ∀ i j, (q i).eval (x j) = if j = i then 1 else 0) :
    variance φ x p ≤ ∑ i, normSq w (q i) := by
  rw [variance_eq_sum hw hφ]
  refine Finset.sum_le_sum fun i _ => normSq_fit_le hw hφ hx hnp _ (hq i) fun j => ?_
  rw [h, Pi.single_apply]

/-- Lower bound of the variance for `p ≤ n` by one polynomial. -/
theorem normSq_le_variance {n p : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (hpn : p ≤ n) {q : ℝ[X]} (hq : q.degree < p) :
    normSq w q ≤ (∑ i, q.eval (x i) ^ 2) * variance φ x p := by
  have h := fit_eval_of_le hw hφ hx hpn hq
  nth_rw 1 [← h]
  rw [fit_eq_comb, normSq_comb hw hφ, variance, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => pinv (design φ x p) k i) fun i => q.eval (x i)
  rw [mul_comm]
  exact this

/-- For `p ≤ n` the fit to `y` is the orthogonal projection at the nodes. -/
theorem sum_eval_fit_mul {n p : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (hpn : p ≤ n) (y : Fin n → ℝ) {q : ℝ[X]}
    (hq : q.degree < p) :
    ∑ i, (fit φ x p y).eval (x i) * q.eval (x i) = ∑ i, y i * q.eval (x i) := by
  obtain ⟨c, rfl⟩ := exists_comb hw hφ hq
  simp only [fit_eq_comb, eval_comb]
  set A := design φ x p
  change (A *ᵥ (pinv A *ᵥ y)) ⬝ᵥ (A *ᵥ c) = y ⬝ᵥ (A *ᵥ c)
  rw [mulVec_mulVec, ← isSymm_mul_pinv, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec,
    Matrix.mul_assoc, pinv_mul_design hw hφ hx hpn, Matrix.mul_one]

/-- Pythagoras at the nodes for `p ≤ n`. -/
theorem sum_residual {n p : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (hpn : p ≤ n) (y : Fin n → ℝ) {q : ℝ[X]}
    (hq : q.degree < p) :
    ∑ i, (q.eval (x i) - y i) ^ 2 =
      ∑ i, ((fit φ x p y).eval (x i) - y i) ^ 2 +
        ∑ i, ((q - fit φ x p y).eval (x i)) ^ 2 := by
  have h := sum_eval_fit_mul hw hφ hx hpn y (q := q - fit φ x p y)
    ((degree_sub_le _ _).trans_lt (max_lt hq (degree_fit_lt hφ x p y)))
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
  rw [← sub_eq_zero, ← mul_zero (2 : ℝ), ← h, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_sub]
  ring

/-- Upper bound of the variance for `p ≤ n` by a norm comparison. -/
theorem variance_le_of_norm {n p : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (hpn : p ≤ n) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ q : ℝ[X], q.degree < p → normSq w q ≤ K * ∑ i, q.eval (x i) ^ 2) :
    variance φ x p ≤ n * K := by
  rw [variance_eq_sum hw hφ]
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      normSq w (fit φ x p (Pi.single i 1)) ≤ K := fun i _ => by
    refine (h _ (degree_fit_lt hφ x p _)).trans ?_
    have h2 := sum_residual hw hφ hx hpn (Pi.single i 1) (q := 0) (by simp)
    have h3 : ∑ j, ((0 : ℝ[X]).eval (x j) - (Pi.single i 1 : Fin n → ℝ) j) ^ 2 = 1 := by
      simp [Pi.single_apply]
    rw [h3] at h2
    simp only [zero_sub, eval_neg, neg_sq] at h2
    have h4 : 0 ≤ ∑ j, ((fit φ x p (Pi.single i 1)).eval (x j) -
      (Pi.single i 1 : Fin n → ℝ) j) ^ 2 := by positivity
    nlinarith
  refine (Finset.sum_le_sum h1).trans ?_
  simp

theorem fit_properties (n p : ℕ) (x : Fin n → ℝ) (hx : Function.Injective x) (y : Fin n → ℝ) :
    (∀ c : Fin p → ℝ,
        ∫ x in (-1 : ℝ)..1, (∑ k : Fin p, C (c k) * φ k).eval x ^ 2 * w x = ∑ k, c k ^ 2) ∧
      (fit φ x p y).degree < p ∧
      (p ≤ n → ∀ q : ℝ[X], q.degree < p → q ≠ fit φ x p y →
        ∑ i, ((fit φ x p y).eval (x i) - y i) ^ 2 < ∑ i, (q.eval (x i) - y i) ^ 2) ∧
      (n ≤ p → (∀ i, (fit φ x p y).eval (x i) = y i) ∧
        ∀ q : ℝ[X], q.degree < p → (∀ i, q.eval (x i) = y i) → q ≠ fit φ x p y →
          ∫ t in (-1 : ℝ)..1, (fit φ x p y).eval t ^ 2 * w t <
            ∫ t in (-1 : ℝ)..1, q.eval t ^ 2 * w t) := by
  have hd : ∀ q : ℝ[X], q.degree < p → (q - fit φ x p y).degree < p := fun q hq =>
    (degree_sub_le _ _).trans_lt (max_lt hq (degree_fit_lt hφ x p y))
  refine ⟨fun c => normSq_comb hw hφ c, degree_fit_lt hφ x p y, fun hpn q hq hne => ?_,
    fun hnp => ⟨eval_fit hw hφ hx hnp y, fun q hq h hne => ?_⟩⟩
  · rw [sum_residual hw hφ hx hpn y hq]
    refine lt_add_of_pos_right _ (lt_of_le_of_ne (by positivity) fun h0 => hne ?_)
    rw [eq_comm, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h0
    exact sub_eq_zero.1 (eq_zero_of_nodes hx hpn (hd q hq) fun i => by
      simpa using h0 i (Finset.mem_univ i))
  · have h1 := normSq_eq_add_of_interp hw hφ hx hnp y hq h
    have h2 := normSq_pos_of_ne hw hφ (hd q hq) (sub_ne_zero.2 hne)
    simp only [normSq] at h1 h2
    linarith

theorem variance_pos {n p : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (hn : 1 ≤ n)
    (hp : 1 ≤ p) : 0 < variance φ x p := by
  refine lt_of_le_of_ne (variance_nonneg φ x p) fun h0 => ?_
  rw [variance_eq_sum hw hφ, eq_comm, Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    normSq_nonneg_of_comb hw hφ (degree_fit_lt hφ x p _)] at h0
  have h1 : ∀ i, fit φ x p (Pi.single i 1) = 0 := fun i => by
    by_contra hne
    exact (normSq_pos_of_ne hw hφ (degree_fit_lt hφ x p _) hne).ne' (h0 i (Finset.mem_univ i))
  have h2 : ∀ y, fit φ x p y = 0 := fun y => by
    rw [fit_eq_sum]
    simp [h1]
  rcases le_total p n with hpn | hnp
  · have h3 := fit_eval_of_le hw hφ hx hpn (q := (1 : ℝ[X]))
      (by rw [degree_one]; exact_mod_cast hp)
    rw [h2] at h3
    exact zero_ne_one h3
  · have h3 := eval_fit hw hφ hx hnp (fun _ => 1) ⟨0, by omega⟩
    rw [h2] at h3
    simp at h3

/-! ## The mean squared error -/

omit hφ in
theorem normSq_sub (p q : ℝ[X]) :
    normSq w (p - q) = normSq w p - 2 * form w hw p q + normSq w q := by
  simp only [normSq_eq_form hw, map_sub, LinearMap.sub_apply, form_comm hw q p]
  ring

omit hw hφ in
theorem squaredError_eq (w : ℝ → ℝ) (φ : ℕ → ℝ[X]) {n : ℕ} (x : Fin n → ℝ) (p : ℕ) (f : ℝ[X]) (e : Fin n → ℝ) :
    squaredError w φ x p f e =
      normSq w (f - fit φ x p (fun i => f.eval (x i)) - fit φ x p e) := by
  have : (fit φ x p fun i => f.eval (x i) + e i) =
      fit φ x p (fun i => f.eval (x i)) + fit φ x p e := by
    simp only [← fitLin_apply, ← map_add]
    rfl
  simp only [squaredError, normSq, this, eval_sub, eval_add, sub_sub]

omit hw hφ in
theorem bias_eq (w : ℝ → ℝ) (φ : ℕ → ℝ[X]) {n : ℕ} (x : Fin n → ℝ) (p : ℕ) (f : ℝ[X]) :
    bias w φ x p f = normSq w (f - fit φ x p (fun i => f.eval (x i))) := by
  rw [bias, squaredError_eq, ← fitLin_apply, ← fitLin_apply, map_zero, sub_zero]

end

theorem risk_decomposition_of.{u} (w : ℝ → ℝ) (hw : IsWeight w) (φ : ℕ → ℝ[X])
    (hφ : IsOrthonormal w φ) (n p : ℕ) (x : Fin n → ℝ) (_hx : Function.Injective x) (f : ℝ[X])
    (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (hP : IsProbabilityMeasure P) (σ : ℝ)
    (ε : Fin n → Ω → ℝ) (hε : IsNoise P σ ε) :
    (∀ t : ℝ, ∫ ω, (fit φ x p fun i => f.eval (x i) + ε i ω).eval t ∂P =
        (fit φ x p fun i => f.eval (x i)).eval t) ∧
      Integrable (fun ω => squaredError w φ x p f fun i => ε i ω) P ∧
      ∫ ω, squaredError w φ x p f (fun i => ε i ω) ∂P =
        bias w φ x p f + σ ^ 2 * variance φ x p := by
  have hint : ∀ i, Integrable (ε i) P := fun i => (hε.memLp i).integrable one_le_two
  have hint2 : ∀ i j, Integrable (fun ω => ε i ω * ε j ω) P := fun i j =>
    (hε.memLp i).integrable_mul (hε.memLp j)
  have hcov : ∀ i j, ∫ ω, ε i ω * ε j ω ∂P = if i = j then σ ^ 2 else 0 := fun i j => by
    rw [← hε.covariance_eq i j, covariance_eq_sub (hε.memLp i) (hε.memLp j), hε.mean_zero i,
      zero_mul, sub_zero]
    rfl
  set g := fun i => fit φ x p (Pi.single i 1) with hg
  set r := f - fit φ x p (fun i => f.eval (x i)) with hr
  have hsum : ∀ ω, fit φ x p (fun i => ε i ω) = ∑ i, ε i ω • g i := fun ω => fit_eq_sum φ x p _
  have hsq : ∀ ω, squaredError w φ x p f (fun i => ε i ω) =
      normSq w r - 2 * ∑ i, ε i ω * form w hw r (g i) +
        ∑ i, ∑ j, ε i ω * ε j ω * form w hw (g i) (g j) := fun ω => by
    rw [squaredError_eq, normSq_sub hw, hsum]
    congr 1
    · simp only [map_sum, map_smul, smul_eq_mul]
      rfl
    · rw [normSq_eq_form hw]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
  have i1 : Integrable (fun ω => 2 * ∑ i, ε i ω * form w hw r (g i)) P :=
    (integrable_finsetSum _ fun i _ => (hint i).mul_const _).const_mul 2
  have i2 : Integrable (fun ω => ∑ i, ∑ j, ε i ω * ε j ω * form w hw (g i) (g j)) P :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint2 i j).mul_const _
  refine ⟨fun t => ?_, ?_, ?_⟩
  · have h : ∀ ω, (fit φ x p fun i => f.eval (x i) + ε i ω).eval t =
        (fit φ x p fun i => f.eval (x i)).eval t + ∑ i, ε i ω * (g i).eval t := fun ω => by
      have : (fit φ x p fun i => f.eval (x i) + ε i ω) =
          fit φ x p (fun i => f.eval (x i)) + fit φ x p (fun i => ε i ω) := by
        simp only [← fitLin_apply, ← map_add]
        rfl
      rw [this, eval_add, hsum, eval_finsetSum]
      simp only [eval_smul, smul_eq_mul]
    simp only [h]
    rw [integral_add (integrable_const _)
      (integrable_finsetSum _ fun i _ => (hint i).mul_const _), integral_const,
      integral_finsetSum _ fun i _ => (hint i).mul_const _]
    simp [integral_mul_const, hε.mean_zero]
  · simp only [hsq]
    exact ((integrable_const _).sub i1).add i2
  · simp only [hsq]
    have i0 : Integrable (fun _ : Ω => normSq w r) P := integrable_const _
    have i01 : Integrable (fun ω => normSq w r - 2 * ∑ i, ε i ω * form w hw r (g i)) P := i0.sub i1
    rw [integral_add i01 i2, integral_sub i0 i1,
      integral_const_mul, integral_finsetSum _ fun i _ => (hint i).mul_const _,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint2 i j).mul_const _,
      bias_eq, variance_eq_sum hw hφ, Finset.mul_sum]
    simp only [integral_finsetSum _ fun j _ => (hint2 _ j).mul_const _, integral_mul_const,
      hε.mean_zero, hcov, normSq_eq_form hw]
    simp [← hr, hg, Finset.mul_sum]

end ExponentialWindow
