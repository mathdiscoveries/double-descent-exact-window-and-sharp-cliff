# Double descent: exact window and sharp cliff (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Fit a polynomial with `p` coefficients to `n` values with uncorrelated noise of mean `0`. For `p > n` take the
interpolating polynomial with the smallest coefficients. The noise contribution can peak near `p = n` and fall again
as `p` grows, which is called double descent. This package proves in Lean 4 for which fixed `γ > 0` the noise part of the error at `p = ⌊γ n⌋` grows
exponentially in `n`, for a fixed noise variance `σ² > 0`, when the nodes are the exact quantiles of a density on
`(-1, 1)`, at the levels `i/(n-1)` or at the levels `(i + 1/2)/n`, `0 ≤ i < n`, by one rule for all `n`. The ratio of this
density to the arcsine density `1/(π √(1 - x²))` must be continuous on `[-1, 1]` and positive inside. The squared error is
integrated against a normalized Jacobi weight `c (1-x)^α (1+x)^β` with `α, β ≥ -1/2`, and the coefficients refer to the
orthonormal polynomials of this weight.

- Let `r` be the density of the nodes divided by the arcsine density `1/(π √(1 - x²))`. For either
  fixed quantile rule and `p = ⌊γ n⌋` with fixed `γ > 0`, the variance grows exponentially exactly for
  `min r < γ < max r`.
- For equispaced nodes this window is `0 < γ < π/2`. The variance falls back to a bounded value near
  `p = π n/2 - C n^{1/3} (log n)^{2/3}`. Along `p = ⌊π n/2 - C n^{1/3} (log n)^{2/3}⌋` it has a limit below `1` if
  `C < (9π/128)^{1/3}`, and it tends to infinity if `C > (9π/128)^{1/3}`. For a fixed `C` of the
  second kind it also tends to infinity along all integers `p_n` with `n ≤ p_n ≤ π n/2 - C n^{1/3} (log n)^{2/3}` for all
  large `n`.
- For fixed `γ > max r` the variance has an explicit limit below `1`. For `γ ≥ 1` the bias has an explicit limit if
  `r` is locally Hölder continuous, outside an at most countable set of ratios.

The archive page of the result is
[here](https://mathdiscoveries.org/results/double-descent-exact-window-and-sharp-cliff).

## Setting

A design density is `ρ = r η` on `(-1, 1)`, where `η(x) = 1/(π √(1 - x²))`, the ratio `r` is continuous on `[-1, 1]`
and positive on `(-1, 1)`, and `∫ ρ = 1`. Put `γ₋ = min r` and `γ₊ = max r`. The nodes `x_0 < ... < x_{n-1}`, `n ≥ 2`,
are exact quantiles of `ρ`: the integral of `ρ` from `-1` to `x_i` is `i/(n-1)` (closed rule) or `(i + 1/2)/n` (open
rule). Equispaced nodes are the case `ρ = 1/2` of the closed rule, with `r(x) = (π/2) √(1 - x²)`.

The weight `w` is a constant times `(1-x)^α (1+x)^β` with `α, β ≥ -1/2` and has integral `1`. Let `φ_0, φ_1, ...` be
its orthonormal polynomials and `A` the `n × p` matrix with the entries `φ_k(x_i)`. The data are
`y_i = f(x_i) + ε_i` for a real polynomial `f` and noise with mean `0` and covariance `σ² I`. The fit has the
coefficient vector `A⁺ y`, where `A⁺` is the Moore-Penrose pseudoinverse. The variance `V(n,p)` is the sum of the
squares of the entries of `A⁺`. The bias `B(n,p;f)` is the squared `L²(w)` distance from `f` to the mean of the
fit. The mean squared error is `B + σ² V`.

For `γ > 0` the extremal density `h_γ` is an integrable function on `(-1, 1)` that is at most a constant times `η` in
absolute value and has mass `γ`.

- For `γ > 1` it is at least `ρ`, and its logarithmic potential `U` has its maximum over `[-1, 1]` almost everywhere
  where `h_γ > ρ`.
- For `γ < 1` it lies between `0` and `ρ`, and `U` has its minimum almost everywhere where `h_γ < ρ`.
- For `γ = 1` it is `ρ`.

The rate is `Λ(γ) = 2 (max U - min U)` over `[-1, 1]`. The function `v` is `1/m` at the integers `m ≥ 1` and linear
between them.

## What is proved

The library proves all 26 theorems listed in `comparator.json`. It uses no `sorry`, no `native_decide` and no
unproved hypothesis from the literature, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`. The
names are in the namespace `ExponentialWindow`. "Peaked" means that `r` is even, nonincreasing on `[0, 1]` and not
constant. Limits are for `n → ∞`.

1. `exponential_window_and_cliff`, the main theorem, has the decomposition `B + σ² V`, the window for every design
   density and for equispaced nodes, and the place of the cliff for equispaced nodes for sequences `p_n ≥ n`.
2. `extremal_densities`: `h_γ` exists, is unique up to null sets, is nondecreasing in `γ`, and is `γ η` for
   `0 < γ ≤ γ₋` and for `γ ≥ γ₊`.
3. `variance_rate`: `(1/n) log V(n, ⌊γ n⌋) → Λ(γ)` for every `γ > 0`, for every such weight and both rules.
4. `rate_shape`: `Λ` is continuous on `(0, ∞)`, positive exactly for `γ₋ < γ < γ₊`, strictly increasing up to `γ = 1`
   inside the window and strictly decreasing from there to `γ₊`.
5. `rate_duality`: for `c₀ > γ₊` the density `(c₀ η - ρ)/(c₀ - 1)` is a design density, and its rate gives `Λ` with the
   two sides of the peak exchanged.
6. `explicit_rate` and `rate_at_upper_end`: for peaked `r`, `Λ` is an integral of explicit functions, and it has a
   power law as `γ ↑ γ₊` if `r(0) - r(x)` behaves like `κ x^q` as `x ↓ 0`, with `q, κ > 0`.
7. `semicircle_rate` and `equispaced_rate`: two cases. For equispaced nodes `Λ(1) = 2 log 2`.
8. `variance_above_window`: for `γ > γ₊`, `V(n, ⌊γ n⌋) → ∫ v(γ/r) w dx < 1`.
9. `bias_limit`: for locally Hölder continuous `r` and `γ ≥ 1` outside the set `𝓔` of exceptional ratios,
   `B(n, ⌊γ n⌋; f) → ∫ f² (1 - 1/(1 + 2 ⌊h_γ/(2ρ)⌋)) w dx`.
10. `exceptional_ratios` and `exceptional_example`: `𝓔` is at most countable, it is empty for analytic `ρ` with
    peaked `r`, and it cannot be left out in general.
11. `variance_near_upper_end`: for peaked `r`, `|log V(n,p) - n Λ(p/n)| ≤ C log n` for all `n ≥ 2` and
    `n ≤ p ≤ γ₊ n`.
12. `sharp_cliff`: for peaked `r` with `(r(0) - r(x))/x^q → κ > 0` as `x ↓ 0` and `q > 0`, the behaviour of the variance
    if `p_n ≥ n` eventually, `p_n/n → γ₊` and `(γ₊ n - p_n)/W_n` has an extended real limit, where
    `W_n = n^{1/(q+1)} (log n)^{q/(q+1)}`.
13. `equispaced_cliff`: the case of equispaced nodes, with `q = 2`.
14. The other nine say that the definitions describe the intended objects: `ratio_bounds`, `nodes_spec`, `jacobi_spec`,
    `orthonormal_polynomials`, `pinv_spec`, `fit_spec`, `risk_decomposition`, `potential_spec` and `invInterp_spec`.
    A tenth, `integrals_converge`, says that the integrals of the two limits converge.

No sharp place of the lower end of the window is given. For a general density only the exponential rate is
determined inside the window. The general theorem on the bias, `bias_limit`, leaves out `γ < 1` and the exceptional
ratios. For a fixed `γ` with `0 < γ < 1` the bias is `0` for all large `n`, because least squares reproduces the polynomial
`f` as soon as `p` is greater than its degree; this is not one of the 26 theorems. At the exceptional ratio `γ = 2`,
`exceptional_example` gives two limits for Chebyshev nodes, the Chebyshev weight and `f = 1`: `2/3` under the closed rule and
`0` under the open rule. The cliff statement
says nothing about the variance itself at the critical constant, only that its exponent is `0` there.

## Layout

- `Challenge.lean`: the definitions and the 26 statements, with placeholders for the proofs.
- `Solution.lean`: imports the library, which has the same statements with proofs.
- `ExponentialWindowDoubleDescentPolynomialRegression/`: the library. `Defs.lean` has the definitions,
  `WindowAndCliff.lean` the main theorem, `Sanity.lean` the witnesses and tests, and `Verify.lean` prints the axioms
  of the declarations listed in it.
- `sources/`: the written statement (`target.md`), the written proof (`proof.md`), a comparison of the Lean proof
  with the written one (`lean-proof.md`), and notes on earlier work.
- `BARRIERS.md`: the file of each theorem, and the results that Mathlib does not have.

To build with Lean and Mathlib `v4.35.0`:

    lake exe cache get
    lake build Solution ExponentialWindowDoubleDescentPolynomialRegression.Verify

## Earlier work

**Our own.** Three earlier studies of ours, not published yet, contain special cases: the rate and the limits of variance
and bias at equispaced nodes, the example of `exceptional_example` with the zero bias below the ratio `2` at Chebyshev
nodes, and the limits at equispaced nodes with the Chebyshev weight. Nothing here rests on them, since this package proves
all its statements. Some Lean modules were first written for the first of these studies and are adapted here.

**The rate for `p < n`.** Equilibrium problems with an upper constraint are due to E. A. Rakhmanov (1996) and to
P. D. Dragnev and E. B. Saff (1997). Neither paper was read; Rakhmanov quotes both in *Bounds for polynomials with a unit
discrete norm* (Annals of Mathematics 165, 2007). That paper bounds the maximum of polynomials that are bounded at
equidistant points, with this method. For equispaced nodes R. B. Platte, L. N. Trefethen and A. B. J. Kuijlaars (SIAM
Review 53, 2011) announce the exact limit, and A. B. J. Kuijlaars, *Extremal polynomials on the n-grid*
(arXiv:2301.01591, Theorem 1.1), proves it. It is half of `Λ(γ)`. For general node densities
B. Beckermann and E. B. Saff, *The Sensitivity of Least Squares Polynomial Approximation* (1999),
have the exponential rate of the condition number for `p < n`. It gives the rate of the variance and the lower end of the
window. For the open rule one hypothesis of their theorem was not checked. So for `p < n` the rate is largely known, and Lean
proves it for both rules by its own argument. For p = n on the closed equispaced grid the rate
2 log 2 follows from the Lebesgue bounds quoted by L. Demanet and A. Townsend before Theorem 2.2
(arXiv:1605.09601v1). For the square Chebyshev matrix the weaker lower bound L ≤ √n κ₂ suffices.

**The ends of the window.** As criteria for boundedness they have further antecedents. For the upper end this is the density
condition of P. Erdős, A. Kroó and J. Szabados, *On convergent interpolatory polynomials* (1989), read only in a review
and in a survey. Their criterion also asks for gaps of order at least `1/n` between the angles of the nodes. For the lower end it is the condition of J. Ortega-Cerdà and J. Saludes, *Marcinkiewicz-Zygmund
inequalities* (arXiv:math/0507533, Theorem 5). The ratio `π/2` for equispaced nodes and one data vector is in
X. Gutiérrez, L. Urquijo and M. Sanz (arXiv:2612.46795, Proposition 6.12), and S. Chandrasekaran and H. N. Mhaskar
(arXiv:1011.5448, Theorem 1.1) have a sufficient condition of this kind. None of these four works has a formula for the rate
inside the window. Lean proves the ends of the window by its own argument.

**Method.** The explicit rate writes the extremal density as an integral of equilibrium measures, as V. S. Buyarov and
E. A. Rakhmanov (1999) do for external fields, as quoted in A. Martínez-Finkelshtein,
R. Orive and E. A. Rakhmanov (arXiv:1302.3647, Theorem 3). The mass derivative formula there holds for t > 0 outside an at most countable set N.
The bound for the interpolants above the window uses the method
of A. E. Ingham (1936), in the discrete form of M. Negreanu and E. Zuazua (2004, Theorem 2.1). Ingham's
theorem is used as quoted in E. Zuazua (arXiv:2308.04906, Theorem 1.1).

**Neighbouring work.** In what we read of the works below we found neither the rate of the variance for `1 < γ < max r`, nor
the upper end of the window as the end of the exponential growth, nor the limits of variance and bias for general densities,
nor the sharp cliff. For equispaced nodes the extremal density for `1 < γ < π/2` is in J. Kessinger and
A. Martínez-Finkelshtein (arXiv:2603.17913, Theorem 4.1), and the rate there can be computed from it. Lean proves both by
its own argument. V. Muthukumar, K. Vodrahalli, V. Subramanian and A. Sahai
(arXiv:1903.09139, Section 4) compute by aliasing the effect of the least-norm interpolant on noise and on a constant signal for
Fourier features at regular points. `exceptional_example` makes a computation of this kind for a constant signal at Chebyshev
nodes with the Chebyshev weight and `p = 2n`; the paper does not state this case, and the proof in Lean is our own. P.-Y. Wu (arXiv:2610.13222,
Theorem 2.12) has exponential rates for a square problem as differences of a potential, for one family of densities.
J. Wein and S. Wojtowytsch (arXiv:2609.37657) study the least-norm fit for a fixed data set as the degree tends to
infinity. T. Hastie, A. Montanari, S. Rosset and R. J. Tibshirani (arXiv:1903.08560) prove that for features with
i.i.d. entries of mean `0` and variance `1` that have a finite moment of order above `4`, the variance of the prediction has a
finite limit at every fixed ratio other than `1`. The name double descent is from M. Belkin, D. Hsu,
S. Ma and S. Mandal (arXiv:1812.11118).

**Classical tools of the written proof.** The written proof uses Selberg's minorant and majorant (H. L. Montgomery 1978 and
J. D. Vaaler 1985), as quoted in E. Carneiro, V. Chandee and M. B. Milinovich (arXiv:1503.00955, Lemma 2), and the Hilbert
inequality of H. L. Montgomery and R. C. Vaughan (1974), as quoted in W. Yangjit (arXiv:2203.14950, Equation 1.2). It uses
the uniform bound for orthonormal Jacobi polynomials with exponents at least `-1/2` of P. Nevai, T. Erdélyi and
A. P. Magnus (1994, Theorem 1 of the preprint), and the growth and the asymptotics of Jacobi polynomials in G. Szegő's book
(1975), as quoted in M. Alfaro, F. Marcellán and M. L. Rezola (arXiv:math/9601216, Equations 20 and 22). The preprint of
Nevai, Erdélyi and Magnus was read. The works of Montgomery, of Vaaler, of Montgomery and Vaughan, and of Szegő were not.
The Lean proof takes other routes at these places, see `BARRIERS.md`.

**Correction to `sources/litsearch.md`.** In the sealed search log `sources/litsearch.md` (under "Known pieces", item
"The rate for p < n.", line 7), the sentence "For equidistant points and p = n the rate 2 log 2 follows from Demanet and
Townsend, *Stable extrapolation of analytic functions*, arXiv:1605.09601, Theorem 2.2." is inaccurate because the printed
lower bound in Theorem 2.2 of L. Demanet and A. Townsend (arXiv:1605.09601v1) fails in general. What holds instead is that
for `p = n` on the closed equispaced grid, the rate `2 log 2` follows from the Lebesgue bounds quoted before Theorem 2.2 of
L. Demanet and A. Townsend (arXiv:1605.09601v1) together with the weakened lower bound `L ≤ √n κ₂` for the square Chebyshev
matrix. Lean proves the rate by its own argument in `variance_rate` and `equispaced_rate`.

Works read only in a review or an abstract are marked in `formalization.yaml`.

Released under the Apache License 2.0.

## Prior Work and Antecedents

- E. A. Rakhmanov, "Bounds for polynomials with a unit discrete norm" ([doi:10.4007/annals.2007.165.55](https://doi.org/10.4007/annals.2007.165.55)).
- E. A. Rakhmanov, "Equilibrium measure and the distribution of zeros of the extremal polynomials of a discrete variable" ([doi:10.1070/sm1996v187n08abeh000153](https://doi.org/10.1070/sm1996v187n08abeh000153)). Not read; quoted by Rakhmanov (2007).
- P. D. Dragnev, E. B. Saff, "Constrained energy problems with applications to orthogonal polynomials of a discrete variable" ([doi:10.1007/bf02843160](https://doi.org/10.1007/bf02843160)). Not read; quoted by Rakhmanov (2007).
- V. S. Buyarov, E. A. Rakhmanov, "Families of equilibrium measures in an external field on the real axis" ([doi:10.1070/sm1999v190n06abeh000407](https://doi.org/10.1070/sm1999v190n06abeh000407)). Not read; quoted by Martínez-Finkelshtein, Orive and Rakhmanov (2014).
- A. Martínez-Finkelshtein, R. Orive, E. A. Rakhmanov, "Phase transitions and equilibrium measures in random matrix models" ([arXiv:1302.3647](https://arxiv.org/abs/1302.3647)).
- Arno B. J. Kuijlaars, "Extremal polynomials on the n-grid" ([arXiv:2301.01591](https://arxiv.org/abs/2301.01591)).
- Rodrigo B. Platte, Lloyd N. Trefethen, Arno B. J. Kuijlaars, "Impossibility of fast stable approximation of analytic functions from equispaced samples" ([doi:10.1137/090774707](https://doi.org/10.1137/090774707)).
- Bernhard Beckermann, Edward B. Saff, "The Sensitivity of Least Squares Polynomial Approximation" ([doi:10.1007/978-3-0348-8685-7_1](https://doi.org/10.1007/978-3-0348-8685-7_1)).
- Laurent Demanet, Alex Townsend, "Stable extrapolation of analytic functions" ([arXiv:1605.09601](https://arxiv.org/abs/1605.09601)).
- A. E. Ingham (1936), "Some trigonometrical inequalities with applications to the theory of series" ([doi:10.1007/BF01180426](https://doi.org/10.1007/BF01180426)). Not read; quoted by Zuazua (arXiv:2308.04906).
- Mihaela Negreanu, Enrique Zuazua, "Discrete Ingham inequalities and applications" ([doi:10.1016/j.crma.2003.11.033](https://doi.org/10.1016/j.crma.2003.11.033)).
- Enrique Zuazua, "Fourier series and sidewise profile control of 1-d waves" ([arXiv:2308.04906](https://arxiv.org/abs/2308.04906)).
- James Kessinger, Andrei Martínez-Finkelshtein, "Weighted equilibrium in a field of a uniform charge of an interval" ([arXiv:2603.17913](https://arxiv.org/abs/2603.17913)).
- Vidya Muthukumar, Kailas Vodrahalli, Vignesh Subramanian, Anant Sahai, "Harmless interpolation of noisy data in regression" ([arXiv:1903.09139](https://arxiv.org/abs/1903.09139)).
- S. Chandrasekaran, H. N. Mhaskar, "A construction of linear bounded interpolatory operators on the torus" ([arXiv:1011.5448](https://arxiv.org/abs/1011.5448)).
- Paul Erdős, András Kroó, József Szabados, "On convergent interpolatory polynomials" ([doi:10.1016/0021-9045(89)90022-1](https://doi.org/10.1016/0021-9045(89)90022-1)).
- J. Szabados, "Discrete Linear Interpolatory Operators" ([arXiv:math/0602458](https://arxiv.org/abs/math/0602458)).
- Joaquim Ortega-Cerdà, Jordi Saludes, "Marcinkiewicz-Zygmund inequalities" ([arXiv:math/0507533](https://arxiv.org/abs/math/0507533)).
- Xabier Gutiérrez, Lier Urquijo, Mikel Sanz, "Eigenphase geometry and the query cost of block-encoded matrix functions" ([arXiv:2612.46795](https://arxiv.org/abs/2612.46795)).
- Po-Yi Wu, "Numerical Stability of Extended-Domain Spectral Collocation: Floating-Point Regularization and an Equilibrium Law for the Frame Constants" ([arXiv:2610.13222](https://arxiv.org/abs/2610.13222)).
- John P. Boyd, Alan M. Sousa, "An SVD analysis of equispaced polynomial interpolation" ([doi:10.1016/j.apnum.2009.05.012](https://doi.org/10.1016/j.apnum.2009.05.012)).
- Don Coppersmith, Theodore J. Rivlin, "The growth of polynomials bounded at equally spaced points" ([doi:10.1137/0523054](https://doi.org/10.1137/0523054)).
- Bernhard Beckermann, "On a conjecture of E. A. Rakhmanov" ([doi:10.1007/s003659910018](https://doi.org/10.1007/s003659910018)).
- Jason Wein, Stephan Wojtowytsch, "The double descent and Runge phenomena in overparametrized polynomial interpolation" ([arXiv:2609.37657](https://arxiv.org/abs/2609.37657)).
- Jia-Qi Yang, "Erdős's Robust Polynomial Interpolation Problem: the Optimal Exponential Scale" ([arXiv:2609.14769](https://arxiv.org/abs/2609.14769)).
- Lloyd N. Trefethen, "Notes of a Numerical Analyst: Double Descent" ([https://people.maths.ox.ac.uk/trefethen/double.pdf](https://people.maths.ox.ac.uk/trefethen/double.pdf)).
- Mikhail Belkin, Daniel Hsu, Siyuan Ma, Soumik Mandal, Journal title, "Reconciling modern machine-learning practice and the classical bias–variance trade-off", PNAS 116 (2019), 15849-15854, doi:10.1073/pnas.1903070116. Preprint title, "Reconciling modern machine learning practice and the bias-variance trade-off", arXiv:1812.11118v2 (https://arxiv.org/abs/1812.11118).
- Trevor Hastie, Andrea Montanari, Saharon Rosset, Ryan J. Tibshirani, "Surprises in high-dimensional ridgeless least squares interpolation" ([arXiv:1903.08560](https://arxiv.org/abs/1903.08560)).
- Mark K. Transtrum, Gus L. W. Hart, Tyler J. Jarvis, Jared P. Whitehead, "Generalized aliasing explains double descent and informs model design" ([doi:10.1103/qy5r-p5b7](https://doi.org/10.1103/qy5r-p5b7)). Read in the abstract only.
- Andrei A. Klishin, Jose Nathan Kutz, Krithika Manohar, "Origins and mitigation of double descent in reduced order modeling" ([arXiv:2607.26414](https://arxiv.org/abs/2607.26414)). Read in the abstract only.
- S. I. Kalmykov, "Comparison of the discrete and uniform norms of polynomials on an interval and a circular arc" ([doi:10.1007/s10958-013-1437-z](https://doi.org/10.1007/s10958-013-1437-z)). Not read; known by its title.
- John P. Boyd, Fei Xu, "Divergence (Runge Phenomenon) for least-squares polynomial approximation on an equispaced grid and Mock-Chebyshev subset interpolation" ([doi:10.1016/j.amc.2008.12.087](https://doi.org/10.1016/j.amc.2008.12.087)). Not read; known by its title.
- Hugh L. Montgomery, Robert C. Vaughan (1974), "Hilbert's inequality" ([doi:10.1112/jlms/s2-8.1.73](https://doi.org/10.1112/jlms/s2-8.1.73)). Not read; quoted by Yangjit (arXiv:2203.14950).
- Hugh L. Montgomery (1978), "The analytic principle of the large sieve" ([doi:10.1090/S0002-9904-1978-14497-8](https://doi.org/10.1090/S0002-9904-1978-14497-8)). Not read; its account of Selberg's functions is quoted by Carneiro, Chandee and Milinovich (arXiv:1503.00955).
- Jeffrey D. Vaaler (1985), "Some extremal functions in Fourier analysis" ([doi:10.1090/S0273-0979-1985-15349-2](https://doi.org/10.1090/S0273-0979-1985-15349-2)). Not read; its account of Selberg's functions is quoted by Carneiro, Chandee and Milinovich (arXiv:1503.00955).
- Paul Nevai, Tamás Erdélyi, Alphonse P. Magnus (1994), "Generalized Jacobi weights, Christoffel functions, and Jacobi polynomials" ([doi:10.1137/S0036141092236863](https://doi.org/10.1137/S0036141092236863)). Read in the [preprint](https://perso.uclouvain.be/alphonse.magnus/ErdMagNev94.pdf).
- Gábor Szegő (1975), "Orthogonal polynomials", 4th edition ([publisher's page](https://bookstore.ams.org/coll-23)). Not read; quoted by Alfaro, Marcellán and Rezola (arXiv:math/9601216).
- Emanuel Carneiro, Vorrapan Chandee, Micah B. Milinovich, "A note on the zeros of zeta and L-functions" ([arXiv:1503.00955](https://arxiv.org/abs/1503.00955)). Lemma 2 only.
- Wijit Yangjit, "On the Montgomery–Vaughan weighted generalization of Hilbert's inequality" ([arXiv:2203.14950](https://arxiv.org/abs/2203.14950)). Section 1.1 only.
- M. Alfaro, F. Marcellán, M. L. Rezola, "Estimates for Jacobi-Sobolev type orthogonal polynomials" ([arXiv:math/9601216](https://arxiv.org/abs/math/9601216)). Equations 20 and 22 only.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
