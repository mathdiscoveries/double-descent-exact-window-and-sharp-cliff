/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExponentialWindowDoubleDescentPolynomialRegression.Analytic
public import ExponentialWindowDoubleDescentPolynomialRegression.BiasLimit
public import ExponentialWindowDoubleDescentPolynomialRegression.Converge
public import ExponentialWindowDoubleDescentPolynomialRegression.ExceptionalCase
public import ExponentialWindowDoubleDescentPolynomialRegression.JacobiSpec
public import ExponentialWindowDoubleDescentPolynomialRegression.Nodes
public import ExponentialWindowDoubleDescentPolynomialRegression.OneSide
public import ExponentialWindowDoubleDescentPolynomialRegression.VarianceAboveWindow
public import ExponentialWindowDoubleDescentPolynomialRegression.VarianceUpperEnd
public import ExponentialWindowDoubleDescentPolynomialRegression.WindowAndCliff

/-!
# The exponential window of double descent in polynomial regression and the sharp place of its cliff

This file imports the modules with the 26 theorems of `Challenge.lean`. The main theorem
`exponential_window_and_cliff` is in `WindowAndCliff`. The parts (0) to (6) of the written theorem are:

* `extremal_densities`, `rate_shape` and `rate_duality` in `Extremal`, `variance_rate` in
  `VarianceRate`: the extremal densities and the exponential rate of the variance;
* `explicit_rate` in `OuterRate`, `rate_at_upper_end` in `UpperEnd`, `semicircle_rate` and
  `equispaced_rate` in `RateCases`: explicit forms of the rate;
* `variance_above_window` and `bias_limit` in the modules `VarianceAboveWindow` and `BiasLimit`;
* `exceptional_ratios` in `Analytic` and `exceptional_example` in `ExceptionalCase`;
* `variance_near_upper_end` in `VarianceUpperEnd`, `sharp_cliff` in `SharpCliff` and
  `equispaced_cliff` in `EquiCliff`: the cliff.

The other ten theorems say that the definitions describe the intended objects: `ratio_bounds` and
`nodes_spec` in `Nodes`, `jacobi_spec`, `orthonormal_polynomials`, `pinv_spec`, `fit_spec` and
`risk_decomposition` in `JacobiSpec`, `potential_spec` in `Transfer`, `invInterp_spec` in
`Weights`, and `integrals_converge` in `Converge`.

`OneSide` has three further facts, which the written proof states at the end of part (6b).
-/
