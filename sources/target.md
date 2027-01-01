# The exponential window of double descent in polynomial regression for every node density, and the sharp place of its cliff

## Setting

All logarithms are natural, "measure" and "almost every" refer to Lebesgue measure, and floor(t) is the largest integer <= t.

**Node density.** Let eta(x) = 1/(pi sqrt(1-x^2)) on (-1,1) (the arcsine density). A *design density* is a function rho = r eta on (-1,1), where r is a real continuous function on [-1,1] with r > 0 on (-1,1) (r may vanish at 1 or -1) and int_{-1}^1 rho dx = 1. Put

gamma_- = min_{[-1,1]} r, gamma_+ = max_{[-1,1]} r.

Since int r eta = 1 = int eta, we have 0 <= gamma_- <= 1 <= gamma_+ < infinity, and both inequalities around 1 are strict unless rho = eta. Example: equispaced nodes have rho = 1/2, r(x) = (pi/2) sqrt(1-x^2), gamma_- = 0, gamma_+ = pi/2.

**Nodes.** Let R(x) = int_{-1}^x rho. For every integer n >= 2 the nodes x_0 < ... < x_{n-1} in [-1,1] are given by one of two rules, the same rule for all n:

- closed rule: R(x_i) = i/(n-1); put N = n-1;
- open rule: R(x_i) = (i+1/2)/n; put N = n.

(The closed rule with rho = 1/2 gives x_i = -1 + 2i/(n-1).)

**Error weight.** Let alpha, beta >= -1/2 be real and let w(x) = c (1-x)^alpha (1+x)^beta on (-1,1), with c > 0 such that int w = 1. This includes the Chebyshev weight eta and the Legendre weight 1/2. Let phi_0, phi_1, ... be the polynomials with deg phi_k = k and positive leading coefficient that are orthonormal in L^2(w), whose norm is ||g||_w = (int_{-1}^1 |g|^2 w dx)^{1/2}.

**Regression.** For an integer p >= 1 let A = A_{n,p} be the n x p matrix with entries phi_k(x_i), 0 <= i <= n-1, 0 <= k <= p-1, and A^+ its Moore-Penrose pseudoinverse. Let f be a real polynomial and y_i = f(x_i) + eps_i, with real random eps_i of mean 0 and covariance matrix sigma^2 I_n, sigma >= 0 real. Let fhat = sum_{k<p} c_k phi_k with c = A^+ y (least squares if p <= n, the interpolant of smallest coefficient norm if p >= n), and let Efhat be its mean. Put

V(n,p) = ||A^+||_F^2 (squared Frobenius norm), B(n,p;f) = ||f - Efhat||_w^2.

Then E||f - fhat||_w^2 = B(n,p;f) + sigma^2 V(n,p).

**Extremal densities.** For an integrable function h on (-1,1) with 0 <= h <= C eta for some real C, put U^h(x) = int_{-1}^1 log|x-t| h(t) dt; this is a continuous function on [-1,1]. For real gamma > 0 consider integrable functions h_gamma on (-1,1), bounded by a constant times eta, with int h_gamma = gamma, and:

- if gamma > 1: h_gamma >= rho almost everywhere, and U^{h_gamma} equals its maximum over [-1,1] at almost every point where h_gamma > rho;
- if gamma < 1: 0 <= h_gamma <= rho almost everywhere, and U^{h_gamma} equals its minimum over [-1,1] at almost every point where h_gamma < rho;
- if gamma = 1: h_1 = rho.

**Rate.** Lambda(gamma) = 2 ( max_{[-1,1]} U^{h_gamma} - min_{[-1,1]} U^{h_gamma} ).

**Local variance.** v is the continuous function on [1,infinity) that is linear on [m,m+1] and has v(m) = 1/m, for every integer m >= 1.

**Exceptional ratios.** 𝓔 is the set of real gamma > 1 for which the set {x in (-1,1) : h_gamma(x)/(2 rho(x)) is an integer} has positive measure.

## Theorem

Let rho be a design density, let the nodes follow either rule, and let w be a weight as above.

**(0) Extremal densities.** For each real gamma > 0, h_gamma exists and is unique up to null sets. If 0 < gamma < gamma', then h_gamma <= h_{gamma'} almost everywhere. If gamma_- >= gamma > 0 or gamma >= gamma_+, then h_gamma = gamma eta.

**(1) The exponential window.** For every fixed real gamma > 0 (n so large that gamma n >= 1),

(1/n) log V(n, floor(gamma n)) -> Lambda(gamma) as n -> infinity.

Lambda is continuous on (0,infinity) and does not depend on w or on the node rule. It satisfies

Lambda(gamma) > 0 if and only if gamma_- < gamma < gamma_+,

it is strictly increasing on [gamma_-,1] intersected with (0,1], and strictly decreasing on [1,gamma_+]. So the maximum of Lambda is Lambda(1) = 2(max_{[-1,1]} U^rho - min_{[-1,1]} U^rho). In particular Lambda is identically 0 if and only if rho = eta.

**(2) Duality of the two sides of the peak.** Write Lambda_rho for Lambda. Let c_0 > gamma_+ be real. Then rho* = (c_0 eta - rho)/(c_0 - 1) is a design density, and for all real gamma with 0 < gamma < c_0,

Lambda_rho(gamma) = (c_0 - 1) Lambda_{rho*}( (c_0 - gamma)/(c_0 - 1) ).

This exchanges gamma > 1 and gamma < 1.

**(3) Explicit rate.** Suppose r is even, nonincreasing on [0,1] and not constant. For a, b in [0,1] put

G(a) = (2/pi) int_0^{pi/2} r(a sin s) ds, H(b) = (2/pi) int_0^{pi/2} r( sqrt(b^2 + (1-b^2) sin^2 s) ) ds.

For every gamma in (1,gamma_+) there is exactly one a = a(gamma) in (0,1) with G(a) = gamma; for every gamma in (gamma_-,1) there is exactly one b = b(gamma) in (0,1) with H(b) = gamma. Moreover

- Lambda(gamma) = 2 int_gamma^{gamma_+} artanh(a(s)) ds for 1 < gamma < gamma_+;
- Lambda(gamma) = 2 int_{gamma_-}^gamma arcosh(1/b(s)) ds for gamma_- < gamma < 1.

If in addition (r(0)-r(x))/x^q -> kappa as x decreases to 0, for real q > 0 and kappa > 0, then with m_q = (2/pi) int_0^{pi/2} sin^q s ds,

Lambda(gamma) / [ (2q/(q+1)) (kappa m_q)^{-1/q} (gamma_+ - gamma)^{1+1/q} ] -> 1 as gamma increases to gamma_+.

Two cases: (i) if rho(x) = (2/pi) sqrt(1-x^2), then gamma_- = 0, gamma_+ = 2, and Lambda(gamma) = 2( sqrt(u) - (1-u) artanh(sqrt(u)) ) with u = min(gamma, 2-gamma), for 0 < gamma < 2, gamma != 1, while Lambda(1) = 2. (ii) If rho = 1/2, then G(a) = int_0^{pi/2} (1 - a^2 sin^2 s)^{1/2} ds, H(b) = sqrt(1-b^2) and Lambda(1) = 2 log 2.

**(4) Variance above the window.** For every fixed real gamma > gamma_+,

V(n, floor(gamma n)) -> int_{-1}^1 v(gamma/r(x)) w(x) dx as n -> infinity.

The limit is less than 1. As gamma decreases to gamma_+ it converges to int_{-1}^1 v(gamma_+/r(x)) w(x) dx, which is less than 1 if rho != eta and equals 1 if rho = eta.

**(5) Bias.** Suppose in addition that r is locally Hoelder continuous on (-1,1): for each compact interval I in (-1,1) there are real C and beta_I > 0 with |r(x)-r(y)| <= C|x-y|^{beta_I} for x, y in I. The set 𝓔 is at most countable. For every fixed real gamma >= 1 not in 𝓔 and every fixed real polynomial f,

B(n, floor(gamma n); f) -> B_gamma(f) := int_{-1}^1 f(x)^2 ( 1 - 1/(1 + 2 floor( h_gamma(x)/(2 rho(x)) )) ) w(x) dx as n -> infinity.

B_gamma(f) is nondecreasing in gamma on [1,infinity) and continuous at every gamma >= 1 not in 𝓔 (from the right at gamma = 1), and B_1(f) = 0. If gamma > gamma_+ and gamma is not in 𝓔, then B_gamma(f) = 0 for every real polynomial f if and only if gamma <= 2 gamma_-. If rho is real analytic on (-1,1), and r is even, nonincreasing on [0,1] and not constant (for example rho = 1/2), then 𝓔 is empty. The set 𝓔 cannot be left out: if rho = w = eta, gamma = 2 and f = 1, then 2 is in 𝓔 and, for every n >= 2, B(n,2n;1) = 2/3 under the closed rule and B(n,2n;1) = 0 under the open rule.

**(6) The cliff at the upper end.** Suppose r is even, nonincreasing on [0,1] and not constant.

(a) There is a real constant C, depending only on rho, w and the node rule, such that for all integers n >= 2 and p with n <= p <= gamma_+ n,

| log V(n,p) - n Lambda(p/n) | <= C log n.

(b) Suppose in addition that (r(0)-r(x))/x^q -> kappa as x decreases to 0, for real q > 0 and kappa > 0. With m_q as in (3) put, for n >= 2,

W_n = n^{1/(q+1)} (log n)^{q/(q+1)}, C_* = ((q+1)/(2q))^{q/(q+1)} (kappa m_q)^{1/(q+1)}, V_+ = int_{-1}^1 v(gamma_+/r(x)) w(x) dx.

Let p_n >= n (n = 2, 3, ...) be integers with p_n/n -> gamma_+ and (gamma_+ n - p_n)/W_n -> T, where T is a real number, -infinity or +infinity. As n -> infinity:

- if T < C_* (T = -infinity included), then V(n,p_n) -> V_+, and V_+ < 1;
- if C_* <= T < infinity, then (log V(n,p_n))/log n -> (T/C_*)^{1+1/q} - 1;
- if T = +infinity, then (log V(n,p_n))/log n -> infinity.

For rho = 1/2 (equispaced nodes under the closed rule) gamma_+ = pi/2, q = 2, W_n = n^{1/3} (log n)^{2/3} and C_* = (9 pi/128)^{1/3} = 0.6044... . So there, for each fixed real C, along p_n = floor(pi n/2 - C W_n) (n large) the variance converges to V_+ if C < C_*, and tends to infinity if C > C_*.
