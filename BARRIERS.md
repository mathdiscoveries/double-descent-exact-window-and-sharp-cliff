# Status

All 26 theorems listed in `comparator.json` are proved in the library, without an unproved hypothesis from the
literature. The library has no `sorry` and no `native_decide`, and the only axioms are `propext`,
`Classical.choice` and `Quot.sound`. No barrier remains.

| Theorem | File |
|---|---|
| `exponential_window_and_cliff` | `WindowAndCliff.lean` |
| `extremal_densities`, `rate_shape`, `rate_duality` | `Extremal.lean`, from `CircleCompare.lean` and `CircleExistence.lean` |
| `variance_rate` | `VarianceRate.lean`, from `VarianceAbove.lean` and `VarianceBelow.lean` |
| `explicit_rate` | `OuterRate.lean`, from `ExplicitRate.lean` |
| `rate_at_upper_end` | `UpperEnd.lean` |
| `semicircle_rate`, `equispaced_rate` | `RateCases.lean` |
| `variance_above_window` | `VarianceAboveWindow.lean`, from `VarianceLimits.lean` and `LocalInterp.lean` |
| `bias_limit` | `BiasLimit.lean`, from `BiasUpper.lean`, `GoodFreq.lean` and `BiasProps.lean` |
| `exceptional_ratios` | `Analytic.lean` |
| `exceptional_example` | `ExceptionalCase.lean` |
| `variance_near_upper_end` | `VarianceUpperEnd.lean`, from `CenterMinimum.lean` |
| `sharp_cliff` | `SharpCliff.lean`, from `CliffUpper.lean`, `LowerSeq.lean` and `CliffRate.lean` |
| `equispaced_cliff` | `EquiCliff.lean` |
| `ratio_bounds`, `nodes_spec` | `Nodes.lean` |
| `jacobi_spec`, `orthonormal_polynomials`, `pinv_spec`, `fit_spec`, `risk_decomposition` | `JacobiSpec.lean` |
| `potential_spec` | `Transfer.lean` |
| `invInterp_spec` | `Weights.lean` |
| `integrals_converge` | `Converge.lean` |

Results that Mathlib does not have, and how the library proves or avoids them:

- **Equilibrium measures and their potentials.** The densities are functions on the circle, and existence comes from a
  maximizer of a quadratic functional on a bounded set of functions (`CircleExistence.lean`). The equilibrium
  densities of `a ≤ |x| ≤ 1` are explicit (`GapIntegrals.lean`).
- **Bernstein-Walsh inequality and the Koksma inequality.** Proved in the forms that are used (`Growth.lean`,
  `MaxPrinciple.lean`, `Koksma.lean`, `KoksmaVar.lean`).
- **Ingham's inequality.** A finite form is proved (`InghamSet.lean`, `InghamHalf.lean`).
- **Asymptotics of Jacobi polynomials.** Avoided. The kernel of the arcsine weight is explicit (`ChebKernel.lean`), and
  other Jacobi weights are compared with it.
- **Contour integrals for the nodes.** Proved for rectangles (`Contour.lean`, `Quadrature.lean`,
  `QuadratureSides.lean`, `BoxQuadrature.lean`).
- **Weak limits of null polynomials.** Replaced by a density principle for square integrable functions
  (`SquareTools.lean`).
- **Bernstein's and Jackson's inequalities.** Proved in the forms that are used (`TrigBernstein.lean`,
  `Jackson.lean`).
- **Selberg's minorant and majorant, and the inequality of Montgomery and Vaughan.** Avoided, by Ingham's method, by the
  Fejér kernel (`UpperFrame.lean`) and by interpolants for one node at a time (`CentralFinal.lean`).
- **Harmonic measure and Jensen's inequality for the lower bound at the cliff.** Avoided, by interpolation at the nodes
  and further points together (`LowerInterp.lean`, `LowerNode.lean`).

Where the results and methods come from. None of these works is a hypothesis of a theorem. `README.md` says what each has
and how much of it was read.

- **Known results that the library proves by its own argument.** The rate for `p < n` and the lower end of the window in
  `variance_rate` and `rate_shape`: B. Beckermann and E. B. Saff (1999, Theorems 2.1 and 2.2) for general node densities, where
  one hypothesis was not checked for the open rule, and for equispaced nodes A. B. J. Kuijlaars (arXiv:2301.01591, Theorem 1.1),
  announced by R. B. Platte, L. N. Trefethen and A. B. J. Kuijlaars (2011). The rate `2 log 2` at `p = n` in `equispaced_rate`:
  follows from the Lebesgue bounds quoted before Theorem 2.2 of L. Demanet and A. Townsend (arXiv:1605.09601v1) (whose printed
  lower bound in Theorem 2.2 fails in general, though the weakened bound `L ≤ √n κ₂` suffices). The extremal density for
  equispaced nodes and `1 < γ < π/2`: J. Kessinger and A. Martínez-Finkelshtein (arXiv:2603.17913, Theorem 4.1).
- **Related results on the ends of the window.** They are about boundedness, and no proof here uses them. For the upper end:
  the criterion of P. Erdős, A. Kroó and J. Szabados (1989) for bounded interpolation, as quoted by J. Szabados
  (arXiv:math/0602458, pages 57 and 58), the sufficient condition for bounded interpolation of S. Chandrasekaran and
  H. N. Mhaskar (arXiv:1011.5448, Theorem 1.1), and the ratio `π/2` at equispaced nodes for one data vector of X. Gutiérrez,
  L. Urquijo and M. Sanz (arXiv:2612.46795, Proposition 6.12). For the lower end: the density condition for sampling on the
  circle of J. Ortega-Cerdà and J. Saludes (arXiv:math/0507533, Theorem 5). For the variance, Lean
  proves by its own argument that the rate is `0` at every fixed `γ > 0` outside the window (`rate_shape`), and that at every
  fixed `γ > max r` the variance has a limit below `1` (`variance_above_window`).
- **Methods adapted.** Equilibrium problems with a constraint: E. A. Rakhmanov (1996, and 2007, Section 4.2) and P. D. Dragnev
  and E. B. Saff (1997). Extremal densities as integrals of equilibrium measures in `explicit_rate`: V. S. Buyarov and
  E. A. Rakhmanov (1999), as quoted in arXiv:1302.3647, Theorem 3. Ingham's inequality: A. E. Ingham (1936), in the discrete
  form of M. Negreanu and E. Zuazua (2004, Theorem 2.1). Aliasing: V. Muthukumar, K. Vodrahalli, V. Subramanian and A. Sahai
  (arXiv:1903.09139, Section 4) compute with it for Fourier features at regular points. `exceptional_example` makes a
  computation of this kind for a case that their paper does not state, and the proof in Lean is our own.
- **Classical results that the written proof uses and the library replaces.** Selberg's minorant and majorant (H. L. Montgomery
  1978, J. D. Vaaler 1985), as quoted in arXiv:1503.00955, Lemma 2; the inequality of H. L. Montgomery and R. C. Vaughan (1974),
  as quoted in arXiv:2203.14950, Equation 1.2; the uniform bound for orthonormal Jacobi polynomials of P. Nevai, T. Erdélyi and
  A. P. Magnus (1994, Theorem 1 of the preprint); and the growth and the asymptotics of Jacobi polynomials in G. Szegő's book
  (1975), as quoted in arXiv:math/9601216, Equations 20 and 22.
- **Our earlier work, not published yet.** The rate and the limits of variance and bias at equispaced nodes, and `exceptional_example`. Some
  modules are adapted from it. All statements are proved here.

Not claimed: a sharp place of the lower end of the window, a general theorem on the bias for `γ < 1` or at exceptional ratios
(see `exceptional_example` for `γ = 2`), and the behaviour of the variance at the critical constant beyond its exponent `0`.
