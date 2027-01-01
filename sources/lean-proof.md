# The Lean proof beside the written proof

The section, lemma and display numbers are those of `proof.md`. All Lean names are in the namespace
`ExponentialWindow`, and the files are in the folder `ExponentialWindowDoubleDescentPolynomialRegression`. The library
proves every statement without an unproved hypothesis. It also proves the classical facts that `proof.md` uses without
proof and that Mathlib does not have, or it avoids them.

## Notation

| Written proof | Lean |
|---|---|
| a density `h = m eta` | often the function `m(cos θ)` on the circle; `dens r γ` is this function for `h_gamma` |
| `U^h` | `potential h` on `[-1,1]`; `cpot s m φ` is the potential on the circle, with the height `s` off the interval |
| `max U`, `min U`, their difference | `pmax`, `pmin`, `osc` |
| `h_gamma - rho` | `excess r γ` |
| `om_{Sigma_a} / eta`, `g_{Sigma_a}` | `gapRatio`, `gapGreen` |
| `d_xi`, the admissible `xi` | `dfac`, `AdmF` |
| an orthonormal basis `u_j` of the null polynomials `N_n` | an orthonormal system with `IsNullSys` |
| `\|A_p^T c\|^2` | `qf φ x p c` |
| `Q_i` | `fit φ x p (Pi.single i 1)`, with `normSq w` for its squared norm |

## Main differences

1. **Circle in place of the interval.** Densities are bounded functions of the angle, and potentials are potentials on
   the circle. Existence comes from a maximizer of a quadratic functional, and uniqueness from monotonicity in `gamma`.
2. **The side `gamma < 1` of the explicit rate** is derived from the side `gamma > 1`, by the duality and a quarter turn
   of the circle, in place of the second computation with (2.3).
3. **No asymptotics of Jacobi polynomials.** The kernel of the arcsine weight is explicit. Other weights are compared
   with it through the quotient `w/eta`.
4. **A finite Ingham inequality**, with a weighted sum computed in closed form, takes the place of Selberg's minorant and
   Poisson summation in Lemma 4.
5. **Section 5 in the angle.** The null polynomials are studied on fixed squares near Lebesgue points, without Egorov's
   theorem and harmonic measure. Weakly convergent subsequences are replaced by a density principle for square
   integrable functions. The lower bound uses one good frequency for infinitely many `n`, found by contradiction, in
   place of convergence in `L^1` of the frequencies.
6. **Section 6 with small powers of `n`.** The factors `n^{o(1)}` are factors `n^{C zeta}` with any small `zeta > 0`,
   and the two scales near the centre are `n^{-1/(q+1) ± C zeta}` in place of logarithmic factors.
7. **One node at a time in Section 6.4.** Lean bounds the interpolant of each node near the centre. Small eigenvalues
   are treated by an inequality for the trace, without the dimension of their eigenspace and without a lower bound for
   the smallest eigenvalue. So Proposition 9 (i) and (ii) are not stated.
8. **Interpolation in Section 6.5.** The lower bound for the norm of a central interpolant comes from the Lagrange
   formula at the nodes and at further points, in place of harmonic measure and Jensen's inequality.

## Section 0

| Written proof | Lean |
|---|---|
| (0.1) | `abs_cpot_zero_sub_le` in `Kernel.lean`, with the exponent `1/2` in the angle. `exists_log_modulus` in `LogModulus.lean` is the sharper form for distances of order `1/n`. |
| (0.2) | `vertical_growth` in `Lebesgue.lean`, uniformly in a square near a Lebesgue point. |
| (0.3) | `ratio_bounds` in `Nodes.lean` and `risk_decomposition` in `JacobiSpec.lean`. |

## Section 1

| Written proof | Lean |
|---|---|
| 1.1, existence | `exists_isExtremal` in `Extremal.lean`, from `exists_upper` in `CircleExistence.lean`. The maximizer comes from `Adm.exists_limit`, and its properties from `Adm.energy_sub_le` and `Adm.not_both`. |
| 1.1, uniqueness | Replaced: `Upper.unique` and `IsExtremal.ae_eq` derive it from the comparison of two extremal functions. |
| (1.1), `h_gamma = gamma eta` outside the window | `dens_eq_of_ratioMax_le` and `dens_eq_of_le_ratioMin` in `Extremal.lean`, both from `Upper.of_const` in `CircleCompare.lean`; the side `gamma <= gamma_-` with the opposite sign. |
| Lemma 1 (a) | The inequality `V >= (gamma_2-gamma_1) g` on C is replaced. `Upper.cpot_sub_le` in `CircleCompare.lean` proves only `V >= 0` on `[-1,1]`; no theorem states an inequality for `V` off the interval or the one with the Green function `g`. Both statements on the densities are proved, from `V >= 0` on `[-1,1]` at Lebesgue points: `h_{gamma_1} <= h_{gamma_2}` is `dens_mono` in `Extremal.lean`, and the increment on `{h_{gamma_1} > rho}` is `Upper.add_le` in `CircleCompare.lean` and `density_add_le` in `Converge.lean`. |
| Lemma 1 (c) | `Upper.le_max`, `dens_bounds_of_one_le` and `dens_bounds_of_le_one`. |
| Lemma 1 (b) | The inequality `V >= (gamma_2-gamma_1) g` on C is replaced here too: `Upper.cpot_sub_le`, for the functions with the opposite sign, gives only `V >= 0` on `[-1,1]`, and nothing is stated off the interval. `h_{gamma_1} <= h_{gamma_2}` is `dens_mono` in `Extremal.lean`, from `Upper.mono` for the functions with the opposite sign. |
| Continuity in `gamma`, (1.2) | `exists_cpot_dens_bound` in `Extremal.lean` for the potentials. (1.2) is replaced by `exists_dens_subseq` in `BiasProps.lean`: for ratios `>= 1`, the densities converge almost everywhere along a subsequence. |
| Positivity | `eq_cavg_of_osc` in `CircleCompare.lean`. |
| Strict monotonicity | `Upper.osc_lt` in `CircleCompare.lean`. The analytic continuation and the Green function are replaced by a comparison of averages (`le_cavg_of_near`) at a point where the potential is minimal. |
| 1.3, duality | `dens_dual` and `rate_duality` in `Extremal.lean`. |

## Section 2

| Written proof | Lean |
|---|---|
| `G` and `H`: monotone, each value once | `innerMean_lt` in `PeakMeasure.lean` for `G`. `H` is the `G` of the dual and turned ratio `turnRatio`, in `OuterRate.lean`. The solutions `a(s)` and `b(s)` are any functions with `IsInnerInv` and `IsOuterInv`. |
| Equilibrium measures of `Sigma_a` and their potentials | `integral_gapRatio` and `integral_log_gapRatio` in `GapIntegrals.lean`, with `gapGreen`. |
| (2.1) | `lintegral_gapRatio` in `PeakMeasure.lean`, from `map_eq` for the measure `dG^-` and `lintegral_gapRatio_sin` for the inner integral. |
| (2.2) and the first formula | `innerDensity`, `exists_potential_innerDensity` and `rate_inner` in `ExplicitRate.lean`. |
| (2.3) and the second formula | Replaced: `rate_outer` in `OuterRate.lean`, from `rate_eq_of_turn` and the duality. |
| Closing exponent | `rate_at_upper_end` in `UpperEnd.lean`, from `innerMean_bounds`, `IsInnerInv.small`, `artanh_bounds` and `integral_root`. |
| Cases | `semicircle_rate` and `equispaced_rate` in `RateCases.lean`. The value at `1` is the limit from the left, `rate_one_of_tendsto`. The closed form of `Lambda` for equispaced nodes and `0 < gamma < 1` is `rate_equi_below` in the same file. |

## Section 3

| Written proof | Lean |
|---|---|
| (3.1) | `sq_sup_le` and `exists_sq_sup_le` in `PolyBounds.lean`. Szegő's bound is replaced by Markov's inequality `abs_deriv_le`, with the factor `4` in place of `2`. |
| (3.2) and the variational forms | `variance_eq_sum`, `variance_le_of_interp`, `normSq_le_variance` and `variance_le_of_norm` in `Fit.lean`. The last one has the factor `n` and not `p`. |
| Nodes | The count of the nodes is `IsNodes.disc` in `NodeFacts.lean`. The distance `c n^{-2}` of neighbouring nodes is replaced by some fixed negative power of `n`, in `exists_node_sep` in the same file; `exists_nearest` there is a consequence of such a distance. That neighbouring nodes come close is `exists_gap` in `VarianceBelow.lean`. |
| Lemma 2 | `exists_prod_bounds` in `Koksma.lean`, for real points. `disc_of_cells` in `NodeFacts.lean` checks its hypothesis for points in consecutive cells. |
| Lemma 3 | `exists_growth` in `PeakGrowth.lean`, with the maximum principle `bw_bound` in `Growth.lean`. Off the axis it is `exists_growth_height` in `LocalGrowth.lean`, from `norm_eval_dpt_le` in `MaxPrinciple.lean`. |
| 3.2, upper bound | `exists_excess_zeros` and `exists_variance_upper` in `VarianceAbove.lean`, uniformly for `n <= p <= Γ n`. |
| 3.2, lower bound | `exists_normSq_lower` in `PeakGrowth.lean` and `exists_variance_bounds` in `VarianceAbove.lean`. |
| 3.3, selection of nodes, (3.4) | `exists_selection` in `Selection.lean` and `exists_selection_prod` in `VarianceBelow.lean`. In place of (3.4), each node that is not selected has a point next to it at which the potential is minimal. |
| 3.3, both bounds | `variance_below_upper` and `variance_below_lower` in `VarianceBelow.lean`, with the rate at a nearby ratio; the continuity of the rate finishes the argument. |
| Part (1) | `variance_rate` in `VarianceRate.lean`. |

## Section 4

| Written proof | Lean |
|---|---|
| Lemma 4 | `ingham` in `InghamSet.lean`, `ingham_cos` and `exists_ingC_ge` in `InghamHalf.lean`, and `exists_frame`, `exists_frame_nodes` and `exists_fit_le` in `Stability.lean`. |
| (J1) to (J3) | Replaced by the explicit kernel `ck` of the arcsine weight in `ChebKernel.lean`: `form_ck` and `abs_eval_ck_le`. In place of (J3), the second bounds the absolute value of the kernel by `π/\|θ - θ'\|`, for `p ≥ 1` and two distinct angles in `[0, π]`. |
| (4.1) | `tendsto_ck` and `tendsto_ck_diag` in `ChebKernel.lean`, and `tendsto_gram` in `NodeLimits.lean`, for the arcsine weight. |
| The inverse of the limit matrix `T` | Replaced by the approximate solutions of `exists_symbol` in `Symbol.lean`. |
| Lemma 5 (i) | `local_lower` in `LocalInterp.lean`, with the weight of `exists_dual_weight`. |
| Lemma 5 (ii) | `exists_local_interp` in `LocalInterp.lean`, and `form_le_limit` in `VarianceLimits.lean`. A quadratic form that is at most the squared norm of the fit takes the place of the spectral projection. |
| Proof of (4) | `sum_lower`, `sum_upper` and `variance_ge_limit` in `VarianceLimits.lean`, and `variance_above_window` in `VarianceAboveWindow.lean`. |

## Section 5

| Written proof | Lean |
|---|---|
| (5.1), the set of exceptional ratios is countable | `exceptional_ratios` in `Analytic.lean`, from `density_add_le`. |
| (5.2) | `residual_props` in `BiasUpper.lean`. |
| Phases | `phs` and `eval_eq_zero_of_phs` in `NodePhase.lean`. |
| (5.3) | `tendsto_integral_wave` in `PhaseSubst.lean`. |
| Counting | `labN`, `dfac` and `AdmF` in `Labels.lean`. That all but countably many `xi` are admissible is replaced by `ae_ae_adm` in `DfacMass.lean`: almost every `xi` is admissible. |
| (5.4), Bernstein in the bulk | Replaced by `integral_tr1_sq_le`, `integral_tr2_sq_le` and `sum_trM_le` in `TrigBernstein.lean`, on the whole interval of the angle. |
| (5.7) | Replaced by `exists_local_growth` in `LocalGrowth.lean`: for each fixed `H` above the value of the density at a Lebesgue point, in the angle, growth at most like `e^{n H \|s\|}` up to a power of `n`, in a square that does not depend on `n`. |
| The contour argument and (5.5) | `quadrature_identity` in `Quadrature.lean`, `quadrature_of_bounds` in `QuadratureSides.lean`, `Win.point_le` in `LocalWindow.lean`, `Win.interval_le` in `LocalInterval.lean`, and `exists_null_orth` in `NullOrthLimit.lean`. |
| Lemma 6 (i) | `nullSmall_wsum` in `NullFunctional.lean` and `nullSmall_amul` in `Labels.lean`, with the density principle `mem_of_orth` in `SquareTools.lean` in place of weak limits. |
| Lemma 6 (ii), (5.8) and Lemma 7 | `projection_bound` in `NullSystem.lean`, one inequality for both parts of Lemma 7. |
| 5.2, upper bound | `bias_upper` in `BiasUpper.lean`. |
| (5.9), with Plancherel's identity | `lintegral_wave_sq` in `PhaseSubst.lean` and `total_mass` in `TraceIdentity.lean`. The total mass is bounded below up to a small loss. |
| (5.10) | `lintegral_dfac` and `lintegral_phiLim` in `DfacMass.lean`, as an upper bound. |
| Tails of the frequencies | `IsCut.by_parts` and `IsCut.tail` in `FreqTail.lean`. |
| Conclusion of Lemma 8 | Replaced by `no_deficit` and `exists_frequency` in `GoodFreq.lean`. Convergence in `L^1` is not stated. |
| 5.4, trigonometric approximation | `jackson` in `Jackson.lean` and `exists_trig_approx` in `BiasTest.lean`. |
| 5.4, lower bound | `exists_poly_density` and `dfac_near` in `BiasTools.lean`, `bias_ge_test` in `BiasTest.lean`, and `bias_ge_large` and `bias_lower_small` in `BiasLimit.lean`. The diagonal of the kernel is bounded below by `kap_lower` in `NullBasis.lean`. |
| 5.5, continuity and zeros of the limit | `tendsto_biasLimit` and `biasLimit_zero_iff` in `BiasProps.lean`. |
| 5.5, analytic densities | `exceptional_ratios`, from `inner_excess_le` and `innerMean_lipschitz` in `Analytic.lean`. |
| 5.5, the example | `exceptional_example` in `ExceptionalCase.lean`. |

## Section 6

| Written proof | Lean |
|---|---|
| (6.1), (6.2) and part (a) | `center_eq_pmin` and `exists_center_node` in `CenterMinimum.lean`: the minimum of the potential is at `0`, and a node is near `0`. Part (a) is `variance_near_upper_end` in `VarianceUpperEnd.lean`, for every peaked `r`. It does not use the upper bound in (6.1): it takes the minimum at `0`, a node at distance at most `A/n` from `0`, and `exists_log_modulus` in `LogModulus.lean`, by which `n` times the change of the potential between them is at most a multiple of `log n`. The upper bound in (6.1) is not proved in general. `exists_potential_modulus` in `RateModulus.lean` has it only if `r(0) - r(x)` behaves like `kappa x^q` as `x` decreases to `0`, with `q, kappa > 0`, and only for `gamma < gamma_+` close to `gamma_+`; it is used for part (b). |
| Lemma 11 | `sum_cut_le` in `Localize.lean`. |
| (6.5) and (6.6), cut-offs | Other cut-offs: `cutP_le` and `le_cutP` in `CutPoly.lean`, and `mass_le` in `Localize.lean`. |
| Lemma 12 | Inner windows: `exists_inner_window` in `InnerWindow.lean`, from `window_lower` in `WindowFrame.lean`. The outer windows are replaced by `exists_outer_mass` in `OuterMass.lean`, a bound for the sum of `c_i^2` over the nodes away from the centre. The bound for the central window, outside a subspace of small dimension, is not stated. In its place `exists_shell_mass` in `ShellBound.lean` and `exists_central_mode` in `CentralMode.lean` bound the sum of `c_i^2` over the nodes that are not near `0`. |
| Upper bound with Selberg's majorant | Replaced by `exists_upper_frame` in `UpperFrame.lean`, with the Fejér kernel, for the arcsine weight and `n <= 2p <= 2 Γ n` with a fixed `Γ`. |
| (6.8) | `exists_shell_mass` in `ShellBound.lean` and `exists_central_mode` in `CentralMode.lean`. |
| Proposition 9 (i) and (ii) | Not stated. In their place `IsSpectral.variance_le` and `IsSpectral.large_le` in `TraceSplit.lean`, and `exists_variance_central` in `CliffUpper.lean`. |
| Lemma 13 | `exists_sum_flog` and `exists_node_prod_precise` in `NodeProd.lean`, and `exists_node_prod_lower` in `LowerTerms.lean`. |
| Lemma 14 | `prod_ratio_le` in `ProdRatio.lean` and `exists_central_zeros` in `CentralZeros.lean`. One system of zeros is chosen for each node, without centres of mass. |
| (6.9) | `exists_rate_sub_le` in `RateModulus.lean`. |
| (6.10) to (6.13) | Not stated in this form. Of (6.10), only the upper bound of `nu` by a multiple of `\|x\|^q` near `0` is stated, in `exists_good_zeros` in `GoodZeros.lean`. (6.11) is replaced by `exists_node_prod_precise` and `exists_central_zeros`, and (6.12) and (6.13) by `exists_lower_node` in `LowerNode.lean`. |
| Lemma 15 | For one node, `exists_central_norm` in `CentralFinal.lean`. The inequality of Montgomery and Vaughan is not used. |
| 6.5, Proposition 9 (iii) | `exists_variance_lower` in `LowerSeq.lean`, by another argument: `lagrange_lower` in `LowerInterp.lean`; the further points by `exists_excess_gap` in `GapFlat.lean`, `exists_quantiles` in `QuantileCells.lean`, `exists_good_point` in `GoodPoint.lean` and `exists_good_zeros` in `GoodZeros.lean`; the bound for one node by `exists_lower_node` in `LowerNode.lean` and `exists_central_norm_lower` in `LowerSeq.lean`. |
| (6.14) | `cliffScale_pow`, `cliffConst_pow`, `exists_rate_factor`, `tendsto_rate_log` and `tendsto_rate_log_atTop` in `CliffRate.lean`. |
| (6.15) | `exists_variance_central` in `CliffUpper.lean`. |
| `V(n,p)` is nonincreasing for `p >= n` | `variance_le_of_le` in `CliffRate.lean`. |
| Proof of (b) | `variance_tendsto_before`, `variance_tendsto_beyond`, `variance_tendsto_far` and `sharp_cliff` in `SharpCliff.lean`, and `equispaced_cliff` in `EquiCliff.lean`. |
| Equispaced nodes, the facts on `P_n` | `cliff_floor_facts` in `SharpCliff.lean`, and `equispaced_cliff` for the two limits. |
| Equispaced nodes, all `p` on one side of the line | `equispaced_one_side` in `OneSide.lean`: for all large `n`, `V(n,P_n)` is a lower bound for `V(n,p)` if `n <= p <= pi n/2 - T W_n` and an upper bound if `p >= pi n/2 - T W_n`. If `T < C_*`, then for each real `b > V_+`, `V(n,p) <= b` for all large `n` and all `p >= pi n/2 - T W_n`. |
| Equispaced nodes, `T > C_*` and `n <= p_n <= pi n/2 - T W_n` | item 5 of `exponential_window_and_cliff` in `WindowAndCliff.lean`. |
| `V(n,1) = 1/n` | `variance_one` in `OneSide.lean`, for any nodes and `n >= 1`. |
| The example `T = 0` | `equispaced_floor_inside` in `OneSide.lean`. |

## The compared theorems

`BARRIERS.md` has the file of each of the 26 compared theorems. `exponential_window_and_cliff` in `WindowAndCliff.lean`
puts together `risk_decomposition`, `variance_rate`, `rate_shape`, `equispaced_rate`, `sharp_cliff`,
`equispaced_cliff` and `variance_le_of_le`.
The theorems on the setting, among them `pinv_spec`, `fit_spec`, `orthonormal_polynomials` and `integrals_converge`, are
elementary, and the written proof uses them without a separate argument.
