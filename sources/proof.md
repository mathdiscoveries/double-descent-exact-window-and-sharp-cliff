# Proof

Contents: 1 potential theory of the extremal densities (parts (0), (2), and the properties of Lambda); 2 explicit rates (part (3)); 3 the variance rate (part (1)); 4 variance above the window (part (4)); 5 bias (part (5)); 6 the upper end of the window (part (6)). Classical facts are named where they are used. For gamma < 1 and special densities, exponential rates through upper-constrained equilibrium measures are known (Rakhmanov, Ann. of Math. 165 (2007), for equispaced points; constrained equilibrium problems go back to Rakhmanov and Dragnev-Saff, and representations of extremal measures as integrals of equilibrium measures to Buyarov-Rakhmanov); full arguments are given here anyway.

## 0. Conventions

C, c > 0 denote constants that may change from line to line and depend only on rho, w, gamma, the node rule and on objects named in the context, never on n. P_d: complex polynomials of degree <= d. U^h(z) = int log|z-t| h(t) dt for all complex z. eta(x) = 1/(pi sqrt(1-x^2)). U^eta = g - log 2, where g >= 0 is the Green function of C \ [-1,1] with pole at infinity, g = 0 on [-1,1]. For a compact set S that is a finite union of nondegenerate intervals, om_S is the density of its equilibrium measure and g_S its Green function (0 on S, continuous on C), so U^{om_S} = g_S + log cap S. "Density" h always means 0 <= h <= C eta on (-1,1). As eta is in L^{3/2}(-1,1), Hoelder's inequality gives

**(0.1)** |U^h(z) - U^h(z')| <= C |z-z'|^{1/3}, with C depending only on the constant in h <= C eta,

because the L^3(R)-norm in t of log|z-t| - log|z'-t| is, by translation and scaling, at most C|z-z'|^{1/3}.

**(0.2) Vertical growth.** Let h be a density and x in (-1,1) a Lebesgue point of h. Then, as tau -> 0,
sup { | U^h(x+t+iy) - U^h(x+t) - pi h(x)|y| | : |t| <= tau, |y| <= tau } = o(tau).
*Proof.* U^h(X+iy) - U^h(X) = int h(u) k_y(X-u) du with k_y(s) = (1/2) log(1+y^2/s^2) and int_R k_y = pi|y|. Take tau small and M >= 2. Where |u-x| > M tau we have k_y(X-u) <= 2 y^2/(u-x)^2, and since h is bounded near x and integrable, this part of the integral is <= C tau/M + C tau^2; the same holds with h replaced by h(x). On |u-x| <= M tau put u = x + tau s, X = x+t. As k_y(tau s') = k_{y/tau}(s'), the difference between this part for h and for the constant h(x) is tau int_{|s| <= M} (h(x+tau s)-h(x)) k_{y/tau}(t/tau - s) ds. The first factor tends to 0 in L^1(|s| <= M) and is bounded there, so it tends to 0 in L^2; the second is bounded in L^2(R) for |y| <= tau. So the difference is o(tau) for each fixed M, uniformly in t and y. Let M -> infinity. QED

In particular U^h(x+iy) - U^h(x) = pi h(x) y + o(y) as y decreases to 0, for almost every x.

**(0.3)** int (r-1) eta = 0, so gamma_- <= 1 <= gamma_+, with strict inequalities unless r = 1 everywhere, by continuity of r. The decomposition E||f-fhat||_w^2 = B + sigma^2 V holds because fhat - Efhat = sum_k (A^+ eps)_k phi_k has mean 0 and E|A^+ eps|^2 = sigma^2||A^+||_F^2.

## 1. Extremal densities

### 1.1 Existence and uniqueness

*gamma > 1.* Fix C_1 > max(gamma, gamma_+) and let KK be the set of h with rho <= h <= C_1 eta and int h = gamma. It is nonempty, convex and weakly compact in L^{3/2}. By (0.1) weak convergence h_j -> h implies U^{h_j} -> U^h uniformly on [-1,1], so I(h) = -int U^h h is continuous and has a minimizer h on KK. The derivative of I at h towards h' in KK is -2 int U^h (h'-h) >= 0, so h maximizes int U^h h' over h' in KK. So there is a real l with U^h >= l a.e. on {h > rho} and U^h <= l a.e. on {h < C_1 eta} (otherwise mass could be moved from {h > rho} to {h < C_1 eta} with gain).
Claim: U^h <= l on [-1,1]. If not, let the maximum of U^h over [-1,1] be attained at x_0, U^h(x_0) > l. In a neighbourhood of x_0 in [-1,1], U^h > l, so h = C_1 eta a.e. there. W = U^h - U^{gamma eta} is continuous on C, harmonic off [-1,1] and has limit 0 at infinity as the masses agree; so W is harmonic at infinity too, and its maximum over the sphere is attained on [-1,1], where W = U^h + gamma log 2, i.e. at x_0. In a small disc about x_0, W has distributional Laplacian 2 pi (C_1-gamma) eta 1_{(-1,1)} dx >= 0, so W is subharmonic with an interior maximum, hence constant in the disc, contradicting that the Laplacian is not 0. So U^h <= l on [-1,1], and U^h = l a.e. on {h > rho}. As int (h-rho) = gamma-1 > 0, l is the maximum. So h is an extremal density.

*gamma < 1.* Minimize I over 0 <= k <= rho, int k = gamma. The same argument gives a real l with U^k >= l a.e. on {k > 0}, U^k <= l a.e. on {k < rho}. If min_{[-1,1]} U^k = U^k(x_0) < l, then k = 0 a.e. near x_0, W = U^k - U^{gamma eta} attains its minimum over the sphere at x_0, and near x_0 it is superharmonic with Laplacian -2 pi gamma eta 1_{(-1,1)} dx, not 0: contradiction. So U^k >= l on [-1,1], with equality a.e. on {k < rho}, a set of positive measure, and l is the minimum.

*Uniqueness.* Let h, h' be extremal for the same gamma > 1, with maxima l, l'. Since int (h-rho) = int (h'-rho), int U^h (h-h') = int U^h (h-rho) - int U^h (h'-rho) >= l(gamma-1) - l(gamma-1) = 0, and likewise int U^{h'}(h'-h) >= 0. So -int U^{h-h'}(h-h') <= 0. The left side is the logarithmic energy of a signed measure of mass 0, compact support and finite energy; it is >= 0, with equality only for the zero measure. So h = h' a.e. For gamma < 1 use rho - h in the same way.

**Notation.** L_gamma = U^{h_gamma}; for gamma > 1, l_gamma = max_{[-1,1]} L_gamma and D_gamma = l_gamma - L_gamma; for gamma < 1, l_gamma = min_{[-1,1]} L_gamma and D_gamma = L_gamma - l_gamma. For gamma = 1, h_1 = rho, and we use both conventions, depending on the side considered. In all cases D_gamma >= 0 on [-1,1], and Lambda(gamma) = 2 max_{[-1,1]} D_gamma.

If gamma >= gamma_+, gamma eta >= rho has constant potential on [-1,1], so h_gamma = gamma eta; the same if gamma <= gamma_-. **(1.1)**

### 1.2 Monotonicity

**Lemma 1.** (a) Let 1 <= gamma_1 < gamma_2, and V = D_{gamma_1} - D_{gamma_2} on C. Then V >= (gamma_2-gamma_1) g on C, h_{gamma_1} <= h_{gamma_2} a.e., and h_{gamma_2} - h_{gamma_1} >= (gamma_2-gamma_1) eta a.e. on {h_{gamma_1} > rho}.
(b) Let 0 < gamma_1 < gamma_2 <= 1, and V = D_{gamma_2} - D_{gamma_1} on C. Then V >= (gamma_2-gamma_1) g on C and h_{gamma_1} <= h_{gamma_2} a.e.
(c) For gamma >= 1, rho <= h_gamma <= max(rho, gamma eta) a.e. For gamma <= 1, min(rho, gamma eta) <= h_gamma <= rho a.e.

*Proof.* (a) Write h_j, L_j, l_j. -V = L_1 - L_2 - (l_1-l_2) is continuous on C and tends to -infinity at infinity. Let S_2 be the closed support of h_2-rho. On S_2, L_2 = l_2 by continuity and L_1 <= l_1, so -V <= 0. Off S_2, h_2 = rho <= h_1, so -V is subharmonic there. By the maximum principle V >= 0 on C. V is harmonic off [-1,1], and V - (gamma_2-gamma_1) g is bounded near infinity, harmonic off [-1,1] and equal to V >= 0 on [-1,1]; so it is >= 0. At almost every x with h_1(x) > rho(x), L_1(x) = l_1, so V(x) = L_2(x)-l_2 <= 0, V(x) = 0, and by (0.2), pi(h_2-h_1)(x) y + o(y) = V(x+iy) >= (gamma_2-gamma_1) g(x+iy) = (gamma_2-gamma_1) pi eta(x) y + o(y). Elsewhere h_1 = rho <= h_2.
(b) V = L_2 - L_1 - (l_2-l_1). Let S_1 be the closed support of rho-h_1. On S_1, L_1 = l_1 and L_2 >= l_2, so V >= 0; off S_1, h_1 = rho >= h_2, so -V is subharmonic; it tends to -infinity at infinity. So V >= 0, and V >= (gamma_2-gamma_1) g as before. At almost every x with h_2(x) < rho(x) (none if gamma_2 = 1), L_2(x) = l_2, so V(x) <= 0, V(x) = 0 and h_2(x) >= h_1(x) by (0.2). Elsewhere h_2 = rho >= h_1.
(c) Let gamma > 1. W = L_gamma - U^{gamma eta} is harmonic off [-1,1] including infinity, and on [-1,1] it equals L_gamma + gamma log 2, so its maximum over C is taken at every x with L_gamma(x) = l_gamma. At a.e. x with h_gamma(x) > rho(x), (0.2) gives 0 >= W(x+iy)-W(x) = pi(h_gamma - gamma eta)(x) y + o(y). For gamma < 1 the same W has its minimum over C where L_gamma = l_gamma, so h_gamma >= gamma eta a.e. on {h_gamma < rho}. QED

This proves (0): existence, uniqueness, (1.1), and monotonicity (for gamma_1 < 1 < gamma_2 pass through rho).

**Continuity in gamma.** If gamma' -> gamma then int |h_gamma' - h_gamma| = |gamma'-gamma| -> 0 by monotonicity, so by (0.1) L_gamma' -> L_gamma uniformly on [-1,1] (the h_gamma' are bounded by a common multiple of eta). For a monotone sequence gamma' -> gamma, h_gamma' -> h_gamma a.e. **(1.2)** So Lambda is continuous on (0,infinity).

**Positivity.** Lambda(gamma) = 0 iff L_gamma is constant on [-1,1]. Then L_gamma - U^{gamma eta} is constant on [-1,1], harmonic off it with limit 0 at infinity, so it vanishes identically, and h_gamma = gamma eta. If gamma > 1 this forces gamma eta >= rho, i.e. gamma >= gamma_+; if gamma < 1, gamma <= gamma_-; if gamma = 1, rho = eta. With (1.1), Lambda(gamma) > 0 iff gamma_- < gamma < gamma_+ (if rho = eta both sides are empty; if rho != eta then gamma_- < 1 < gamma_+).

**Strict monotonicity.** Let 1 <= gamma_1 < gamma_2 with Lambda(gamma_2) > 0. By Lemma 1(a), D_{gamma_2} <= D_{gamma_1} on [-1,1]. Let x in [-1,1] be a point where D_{gamma_2} is maximal, so D_{gamma_2}(x) > 0. If D_{gamma_1}(x) = D_{gamma_2}(x), then both are positive near x, so h_{gamma_1} = h_{gamma_2} = rho a.e. near x, V is harmonic in a complex disc about x, V >= 0 and V(x) = 0. So V = 0 in the disc, and by analytic continuation in the upper half plane, against V >= (gamma_2-gamma_1) g > 0. So Lambda(gamma_1) > Lambda(gamma_2). The same argument with Lemma 1(b) gives Lambda(gamma_1) < Lambda(gamma_2) if 0 < gamma_1 < gamma_2 <= 1 and Lambda(gamma_1) > 0. With continuity, Lambda is strictly decreasing on [1,gamma_+] and strictly increasing on [gamma_-,1] intersected with (0,1]. Hence the maximum is Lambda(1), and Lambda = 0 identically iff rho = eta.

### 1.3 Duality (part (2))

Let c_0 > gamma_+ (so c_0 > 1). r* = (c_0-r)/(c_0-1) is continuous and positive and int r* eta = 1, so rho* is a design density. Let 0 < gamma < c_0, gamma* = (c_0-gamma)/(c_0-1) and k = (c_0 eta - h_gamma)/(c_0-1); int k = gamma*. On [-1,1], U^k = (-c_0 log 2 - L_gamma)/(c_0-1). **(1.3)**
If gamma > 1 then gamma* < 1; h_gamma >= rho gives k <= rho*, and h_gamma <= max(rho, gamma eta) <= c_0 eta gives k >= 0. {k < rho*} = {h_gamma > rho}, where L_gamma is maximal and so U^k is minimal. So k is the extremal density of rho* for gamma*. If gamma < 1 then gamma* > 1, k >= rho*, k <= C eta, and on {k > rho*} = {h_gamma < rho} L_gamma is minimal and U^k maximal; again k is extremal. For gamma = 1, k = rho*. In all cases (1.3) gives Lambda_{rho*}(gamma*) = Lambda_rho(gamma)/(c_0-1). QED

## 2. Explicit rates (part (3))

Let r be even, nonincreasing on [0,1], not constant. Then gamma_+ = r(0) and gamma_- = r(1). Let dr^- denote the positive measure -dr on [0,1] (it has no atoms, as r is continuous).

**G and H.** Both are continuous and nonincreasing on [0,1]. G(0) = r(0), H(1) = r(1), and G(1) = H(0) = (2/pi) int_0^{pi/2} r(sin s) ds = int r eta = 1. If G(a_1) = G(a_2) with 0 < a_1 < a_2 <= 1, then r(a_1 sin s) = r(a_2 sin s) for all s, so r(x) = r(x a_1/a_2) for 0 <= x <= a_2, and iterating, r(x) = r(0) on [0,a_2], so G(a_2) = gamma_+. So G takes each value in (1,gamma_+) exactly once, at a point of (0,1). If H(b_1) = H(b_2) with 0 <= b_1 < b_2 < 1, then, writing the argument of r as sqrt(1-(1-b^2)cos^2 s), r is unchanged on [b_1,1] when 1-x^2 is multiplied by (1-b_2^2)/(1-b_1^2) < 1; iterating, r = r(1) on [b_1,1], so H(b_1) = gamma_-. So H takes each value in (gamma_-,1) exactly once, in (0,1).

**Equilibrium measures.** For 0 < b <= 1, om_{[-b,b]}(x) = 1/(pi sqrt(b^2-x^2)) on |x| < b, and g_{[-b,b]}(x) = arcosh(|x|/b) for real |x| >= b. For 0 <= a < 1 let Sigma_a = {a <= |x| <= 1}, the preimage of [a^2,1] under z -> z^2. So om_{Sigma_a}(x) = |x|/(pi sqrt((x^2-a^2)(1-x^2))) for a < |x| < 1, and g_{Sigma_a}(z) = (1/2) g_{[a^2,1]}(z^2), which on |x| <= a is largest at 0, with value (1/2) arcosh((1+a^2)/(1-a^2)) = artanh a.

**Case gamma > 1.** For s in (1,gamma_+) let a(s) be the solution of G(a) = s. We claim, for 0 < |x| < 1,

int_1^{gamma_+} om_{Sigma_{a(s)}}(x) ds = eta(x) ( r(0) - r(x) ). **(2.1)**

Let 0 < x < 1. By substitution b = a(s) the left side is eta(x) int phi dG^-, with phi(b) = x/sqrt(x^2-b^2) for 0 <= b < x, phi = 0 for b >= x, and dG^- = -dG on [0,1]. As r(0)-r(b sin s) = dr^-{t : t/sin s < b}, for every measurable phi >= 0
int phi dG^- = int dr^-(t) (2/pi) int_{sin s >= t} phi(t/sin s) ds. For our phi and t < x the inner integral, with c = cos s, is
(2/pi) int_{sin s > t/x} x sin s / sqrt(x^2 sin^2 s - t^2) ds = (2/pi) int_0^{sqrt(1-t^2/x^2)} x dc / sqrt(x^2-t^2-x^2c^2) = 1, and it is 0 for t >= x. So int phi dG^- = r(0)-r(x). This is (2.1).

Now let 1 < gamma < gamma_+, a = a(gamma), and h = rho + int_1^gamma om_{Sigma_{a(s)}} ds, which by (2.1) equals gamma_+ eta - int_gamma^{gamma_+} om_{Sigma_{a(s)}} ds. **(2.2)** Then h >= rho, h <= gamma_+ eta, int h = gamma. a(s) is decreasing, so for s < gamma, om_{Sigma_{a(s)}} vanishes on |x| <= a, and h = rho there. By Fubini and (2.2), U^h = const - int_gamma^{gamma_+} g_{Sigma_{a(s)}} ds on [-1,1] (note a(s) <= a < 1 for s >= gamma, so the capacities are bounded below). For s >= gamma, Sigma_a is contained in Sigma_{a(s)}, so U^h equals its maximum on Sigma_a, which contains {h > rho}. So h = h_gamma, and max U^h - min U^h = int_gamma^{gamma_+} artanh a(s) ds, all the integrands being largest at 0. This is the first formula.

**Case gamma < 1.** For s in (gamma_-,1) let b(s) be the solution of H(b) = s, and b(s) = 1 for 0 < s <= gamma_-. We claim, for 0 < |x| < 1,

int_0^1 om_{[-b(s),b(s)]}(x) ds = rho(x). **(2.3)**

Let 0 < x < 1. The left side is eta(x) [ gamma_- + int psi dH^- ], with psi(b) = sqrt((1-x^2)/(b^2-x^2)) for b > x and 0 otherwise, dH^- = -dH on [0,1]. (For s <= gamma_- the integrand is eta(x).) With t = sqrt(1-(1-b^2)c^2), c = cos s, i.e. b^2 = 1-(1-t^2)/c^2, we get as before int psi dH^- = int dr^-(t) (2/pi) int_{c^2 >= 1-t^2} psi( sqrt(1-(1-t^2)/c^2) ) ds. For t > x the inner integral, with u = sin s and du = c ds, is
(2/pi) int sqrt(1-x^2) c ds / sqrt((1-x^2)c^2-(1-t^2)) = (2/pi) int_0^{u_0} sqrt(1-x^2) du / sqrt((t^2-x^2)-(1-x^2)u^2) = 1, u_0 = sqrt((t^2-x^2)/(1-x^2)); for t <= x it is 0. So int psi dH^- = r(x)-r(1), which proves (2.3).

Let gamma_- < gamma < 1, b = b(gamma), k = int_0^gamma om_{[-b(s),b(s)]} ds. Then 0 <= k <= rho by (2.3), int k = gamma, and for |x| > b all om_{[-b(s),b(s)]} with s >= gamma vanish at x, so k = rho there. U^k = const + int_0^gamma g_{[-b(s),b(s)]} ds is minimal on [-b,b], since [-b,b] is contained in [-b(s),b(s)] for s <= gamma. So k = h_gamma, and the oscillation of U^k on [-1,1] is attained between 0 and 1 and equals int_0^gamma arcosh(1/b(s)) ds, whose integrand is 0 for s <= gamma_-. This is the second formula.

**Closing exponent.** Let (r(0)-r(x))/x^q -> kappa. Then gamma_+ - G(a) = kappa m_q a^q (1+o(1)) as a -> 0, and r(x) < r(0) for x > 0, so a(gamma) -> 0 as gamma -> gamma_+, a(s) = ((gamma_+-s)/(kappa m_q))^{1/q}(1+o(1)), artanh a(s) = a(s)(1+o(1)). Integrating, Lambda(gamma) = 2 (kappa m_q)^{-1/q} (q/(q+1)) (gamma_+-gamma)^{1+1/q}(1+o(1)).

**Cases.** (i) r(x) = 2(1-x^2): G(a) = 2-a^2, H(b) = 1-b^2. int 2b artanh b db = b - (1-b^2) artanh b. For gamma > 1, with a^2 = 2-gamma, Lambda = 2 int_0^a 2b artanh(b) db = 2(a-(1-a^2)artanh a). For gamma < 1, b(s)^2 = 1-s and arcosh((1-s)^{-1/2}) = artanh sqrt s, so Lambda = 2 int_0^gamma artanh(sqrt s) ds = 2(sqrt gamma - (1-gamma)artanh sqrt gamma). Both tend to 2 as gamma -> 1, so Lambda(1) = 2.
(ii) r(x) = (pi/2) sqrt(1-x^2): the formulas for G and H are immediate, and by the second formula with b(s) = sqrt(1-s^2), arcosh(1/b(s)) = artanh s, Lambda(gamma) = 2 int_0^gamma artanh s ds = (1+gamma)log(1+gamma)+(1-gamma)log(1-gamma) for gamma < 1, which tends to 2 log 2 = Lambda(1). QED

## 3. The variance rate (part (1))

### 3.1 Tools

**Norms.** ||q||_w <= ||q||_inf := max_{[-1,1]}|q|, and ||q||_inf <= C n^C ||q||_w for q in P_d, d <= Cn, since max_{[-1,1]} |phi_k| <= C(k+1)^C (Szego, Orthogonal Polynomials, Thm 7.32.1). **(3.1)**

**Variational forms.** The nodes are distinct, so A has rank min(n,p). For p >= n, A^+ e_i is the coefficient vector of the polynomial Q_i in P_{p-1} of least norm with Q_i(x_j) = delta_ij, and V(n,p) = sum_i ||Q_i||_w^2 = tr (AA^T)^{-1}. For p <= n, V(n,p) = tr (A^TA)^{-1}, so S <= V <= pS with S = max{ ||q||_w^2 / sum_i |q(x_i)|^2 : 0 != q in P_{p-1} }. **(3.2)**

**Nodes.** #{i : x_i <= x} = n R(x) + O(1) uniformly in x. An interval between neighbouring nodes has rho-mass 1/N, and an interval of length d has rho-mass <= C sqrt d; so neighbouring nodes have distance >= c n^{-2}. As R is strictly increasing and continuous, the largest distance between neighbouring nodes, and the distances of x_0 to -1 and of x_{n-1} to 1, tend to 0.

**Lemma 2.** Let h be a density and, for each n, let t_1,...,t_m in [-1,1] satisfy | #{j : t_j <= x} - n int_{-1}^x h | <= C_0 for all x in [-1,1]. Then for |z| <= 2 and n >= 2, sum_j log|z-t_j| <= n U^h(z) + C log n, and if |z-t_j| >= n^{-4} for all j, also sum_j log|z-t_j| >= n U^h(z) - C log n. C depends only on C_0 and on the constant in h <= C eta.

*Proof.* Let f(t) = max(log|z-t|, -4 log n). On [-1,1], |f| <= C log n, and f first decreases and then increases, so its total variation is <= C log n. Integrating by parts, |sum f(t_j) - n int f h| <= C C_0 log n. And 0 <= n int (f-log|z-t|) h dt <= C n int_{|t-Re z| < n^{-4}} log(1/|t-Re z|) eta(t) dt <= C by Hoelder. Finally log <= f, with equality at the t_j if |z-t_j| >= n^{-4}. QED

The nodes satisfy the hypothesis with h = rho; removing one point only changes C_0.

**Lemma 3 (growth).** Let gamma > 1. For n >= 2, |z| <= 2 and every u in P_d, d <= gamma n, with u(x_i) = 0 for all i,

|u(z)| <= C n^C ||u||_inf exp( n( L_gamma(z) - l_gamma ) ).

*Proof.* We may take n large (for each fixed n, the claim holds with C depending on n, as |u(z)| <= C_n ||u||_inf). Let om_n(z) = prod_i (z-x_i), u = om_n Q, deg Q <= (gamma-1)n, and nu = h_gamma - rho, M = ||u||_inf. Let S be the closed support of nu, so L_gamma = l_gamma on S. We show

|Q(x)| <= C n^C M exp( -n U^rho(x) ), x in [-1,1]. **(3.3)**

If |x-x_i| >= n^{-4} for all i this follows from Lemma 2. Otherwise |x-x_i| < n^{-4} for one i. On the circle |z-x_i| = n^{-4} all nodes have distance >= n^{-4} from z (n large), |u(z)| <= M exp(gamma n g(z)) <= CM by the Bernstein-Walsh inequality, as g(z) <= C n^{-2} there, and |U^rho(z)-U^rho(x)| <= C n^{-4/3} by (0.1). So Lemma 2 gives (3.3) on the circle in place of x, and the maximum principle for Q in the disc gives it at x.
On S, U^rho = l_gamma - U^nu. So log|Q| - n U^nu <= log M - n l_gamma + C log n on S. The left side is subharmonic on C \ S, bounded above near infinity since deg Q <= n int nu, and upper semicontinuous up to S. By the maximum principle the inequality holds on C. Add log|om_n(z)| <= n U^rho(z) + C log n. QED

### 3.2 gamma > 1

Let p = floor(gamma n), n so large that p > n.

*Upper bound.* Let m = p-n and nu = h_gamma - rho, of mass gamma-1. Let y_j satisfy int_{-1}^{y_j} nu = (gamma-1)(j-1/2)/m, 1 <= j <= m. As |m-n(gamma-1)| <= 1, the y_j satisfy the hypothesis of Lemma 2 for h = nu. Move each y_j by at most 2n^{-4} to a point y_j' in [-1,1] at distance >= n^{-4} from all nodes (possible for n large). An interval of length 4 n^{-4} contains O(1) of the y_j, so the y_j' satisfy the hypothesis too. Put r_n(x) = prod_j (x-y_j') and
q_i(x) = [ prod_{j != i} (x-x_j)/(x_i-x_j) ] r_n(x)/r_n(x_i), in P_{p-1}, q_i(x_j) = delta_ij.
By Lemma 2, for x in [-1,1], |q_i(x)| <= C n^C exp( n(L_gamma(x)-L_gamma(x_i)) ) <= C n^C exp(n Lambda(gamma)/2). So V <= sum_i ||q_i||_w^2 <= C n^C exp(n Lambda(gamma)).

*Lower bound.* Let L_gamma attain its minimum over [-1,1] at x°, let x_i be a node nearest to x°, so x_i -> x°. u(z) = (z-x_i)Q_i(z) vanishes at all nodes, has degree <= p <= gamma n, u'(x_i) = 1 and ||u||_inf <= 2||Q_i||_inf <= C n^C ||Q_i||_w. By Cauchy's estimate and Lemma 3,
1 <= n max_{|z-x_i| = 1/n} |u(z)| <= C n^C ||Q_i||_w exp( n( max_{|z-x_i|=1/n} L_gamma(z) - l_gamma ) ),
and the maximum tends to L_gamma(x°) = l_gamma - Lambda(gamma)/2. So V >= ||Q_i||_w^2 >= exp(n(Lambda(gamma)-o(1))).

### 3.3 0 < gamma <= 1

Let p = floor(gamma n), k = h_gamma, l = l_gamma = min_{[-1,1]} L_gamma.

*Selection.* Let T_j = N int_{-1}^{x_j} k. As k <= rho, T_j - T_{j-1} <= 1 for j >= 1. Select node 0 and every node j >= 1 with floor(T_j) > floor(T_{j-1}). The number of selected nodes in [-1,x_j] is floor(T_j)-floor(T_0)+1, so the selected nodes satisfy the hypothesis of Lemma 2 for h = k. Their total number is <= p+C, and >= p: T_0 <= 1/2 and k <= rho; under the closed rule T_{n-1} = gamma(n-1), and floor(gamma n - gamma)+1 >= p; under the open rule T_{n-1} >= gamma n - 1/2, and floor(gamma n-1/2)+1 >= p. If node j >= 1 is not selected, then T_j - T_{j-1} < 1, so k < rho on a subset of (x_{j-1},x_j) of positive measure, and L_gamma = l somewhere in [x_{j-1},x_j]. If gamma < 1, some nodes are not selected for n large, as the number of selected nodes is <= p+C < n. As the distances of neighbouring nodes tend to 0, by (0.1)

**(3.4)** if gamma < 1, then max{ L_gamma(x_j)-l : j not selected } -> 0 as n -> infinity.

If gamma = 1, then k = rho, so T_j = j under the closed rule and T_j = j+1/2 under the open rule. So every node is selected for every n, and (3.4) is not needed.

*Upper bound.* Delete O(1) selected nodes to get a set T of p nodes. For q in P_{p-1} and M = max_i|q(x_i)|, Lagrange interpolation on T and Lemma 2 (node distances are >= cn^{-2} >= n^{-4} for n large) give |q(x)| <= M sum_{s in T} prod_{s' in T, s' != s} |x-s'|/|s-s'| <= C n^C M exp( n(max L_gamma - min L_gamma) ) on [-1,1]. So ||q||_w^2 <= C n^C exp(n Lambda(gamma)) sum_i |q(x_i)|^2, and V <= pS <= C n^C exp(n Lambda(gamma)).

*Lower bound.* Let x' in [-1,1] be a point with L_gamma(x') = l; if gamma < 1, choose it in the closed support of rho-k. By Lemma 1(c), k >= min(rho, gamma eta) > 0 on (-1,1), so the number of selected nodes in any fixed interval I in [-1,1] of positive length, which is n int_I k + O(1) with int_I k > 0, tends to infinity. For each fixed delta > 0 this holds for the interval I of all x in [-1,1] with |x-x'| <= delta; if x' = 1 or x' = -1 it lies on one side of x', and its length is positive then too. Delete the O(1) selected nodes nearest to x' (if gamma = 1, all nodes are selected and p = n, and one node is deleted), to get a set T' of p-1 nodes. The number of deleted nodes is bounded, so for each delta > 0 and n large they all have distance <= delta from x', i.e. the deleted nodes tend to x'. If p = 1, T' is empty; this happens only for finitely many n. Let q(x) = prod_{s in T'}(x-s), in P_{p-1}. q vanishes at nodes of T'; at every other node x_j, by (3.4) or since x_j is close to x', Lemma 2 gives |q(x_j)| <= exp(n(l+o(1))). (For gamma = 1 the only node not in T' is the deleted one, and it is close to x'.) So sum_i |q(x_i)|^2 <= exp(2n(l+o(1))). Given eps > 0 there is a compact interval J in (-1,1) with L_gamma >= max L_gamma - eps on J. Outside a subset of measure <= 2n^{-3}, points of J have distance >= n^{-4} from all nodes, and there |q| >= exp(n(max L_gamma - eps) - C log n). As w >= c on J, ||q||_w^2 >= c_J exp(2n(max L_gamma-2eps)) for n large. So V >= S >= exp(n(Lambda(gamma)-4eps-o(1))).

This proves the limit in (1) for all gamma > 0. The other statements of (1) were shown in 1.2; the definition of Lambda involves neither w nor the node rule. QED

## 4. Variance above the window (part (4))

M_n = (1/N) A A^T. For p >= n it is invertible.

**Lemma 4.** Let gamma > gamma_+ and p = floor(gamma n). Then M_n >= c I for all large n.

*Proof.* First let w = eta, phi_0 = 1, phi_k(cos th) = sqrt2 cos(k th). Write x_i = cos th_i, th_i in [0,pi]. For real c_i, |A^Tc|^2 = sum_{|k| <= p-1} |sum_i c_i cos(k th_i)|^2 = sum_{|k| <= p-1} |sum_phi b_phi e^{ik phi}|^2, where phi runs over the points +-th_i of the circle R/2piZ, b_phi = c_i/2 at +-th_i if 0 < th_i < pi, b_phi = c_i if th_i in {0,pi}. So sum|b_phi|^2 >= (1/2)|c|^2. The image of rho dx on the circle, spread evenly over both arcs, has density r(cos th)/(2pi) <= gamma_+/(2pi), and neighbouring points +-th_i enclose an arc of mass 1/(2N) if both lie on the same half; under the closed rule 0 and pi are among the points, and under the open rule the arcs between th_{n-1} and -th_{n-1} and between th_0 and -th_0 have mass 2 * (1/(4N)) = 1/(2N). So neighbouring points have distance >= pi/(N gamma_+), i.e. >= Delta := 1/(2N gamma_+) when the circle has length 1. Selberg's minorant (Montgomery, Bull. AMS 84 (1978); Vaaler, Bull. AMS 12 (1985)) of the indicator of [-(p-1),p-1] is an integrable continuous function s^- with integral 2(p-1)-1/Delta whose Fourier transform vanishes outside (-Delta,Delta). By Poisson summation sum_{|k| <= p-1} |sum b_phi e^{ik phi}|^2 >= sum_{k in Z} s^-(k) |sum b_phi e^{ik phi}|^2 = (2(p-1)-1/Delta) sum|b_phi|^2. So lambda_min(AA^T) >= p-1-N gamma_+, which is >= cn for n large.
For general w, w <= C eta since alpha, beta >= -1/2. By duality c^TAA^Tc = sup{ |sum c_i q(x_i)|^2/||q||_w^2 : 0 != q in P_{p-1} }, which is >= 1/C times the same expression for eta. QED

**For the rest of this section** p = p_n >= n are integers with p_n/n -> gamma for some real gamma >= 1; gamma > gamma_+ is not assumed. (Section 6 uses gamma = gamma_+.)

**Facts on Jacobi polynomials.** Let kappa_p(x,y) = sum_{k<p} phi_k(x)phi_k(y).
(J1) phi_k(x)^2 w(x) <= C eta(x) for all k >= 0, |x| < 1 (Nevai-Erdelyi-Magnus, SIAM J. Math. Anal. 25 (1994); alpha, beta >= -1/2).
(J2) Uniformly for th in compact subsets of (0,pi), phi_k(cos th) = (2/(pi w(cos th) sin th))^{1/2} cos((k+tau)th - tau') + O(1/(k+1)) with real tau, tau' depending on alpha, beta (Darboux; Szego, Thm 8.21.8).
(J3) For real x != y, |kappa_p(x,y)| <= ( |phi_p(x)phi_{p-1}(y)| + |phi_{p-1}(x)phi_p(y)| )/|x-y| (Christoffel-Darboux: (x-y)kappa_p(x,y) = a_p( phi_p(x)phi_{p-1}(y) - phi_{p-1}(x)phi_p(y) ) for all real x, y; the recurrence coefficient a_p = int_{-1}^1 t phi_p(t)phi_{p-1}(t) w(t) dt is in (0,1] as the measure lives on [-1,1]). For x = y both sides of the identity are 0 and it gives no bound for kappa_p(x,x); (J3) is applied below only to pairs of distinct points.

Fix x in (-1,1) with m := gamma/r(x) > 1, and i = i_n with x_{i_n} -> x.

**(4.1)** For fixed integers j,k, (M_n)_{i+j,i+k} -> T_jk := (rho(x)/w(x)) sin(pi m(j-k))/(pi(j-k)), and T_jj = (rho(x)/w(x)) m.
*Proof.* Let x_{i+j} = cos th, x_{i+k} = cos th'. The mass between them is |j-k|/N and the density of the mass in th is r/pi, so th-th' = -pi(j-k)(1+o(1))/(N r(x)). By (J2), kappa_p(cos th,cos th') = ((1+o(1))/(pi w(x) sin th)) sum_{k'<p} [ cos((k'+tau)(th-th')) + cos((k'+tau)(th+th')-2tau') ] + O(log(p+1)). The second sum is bounded; the first, divided by N, tends to r(x) sin(pi m(j-k))/(pi(j-k)) for j != k and to gamma for j = k, since p/N -> gamma. And 1/(pi sin th) -> eta(x). QED

The symbol of T, sum_j T_{j0} e^{2 pi i j xi}, equals (rho/w)(x) N_m(xi), N_m(xi) = #{k in Z : |xi+k| < m/2}, as the Fourier coefficients of N_m are int_{-m/2}^{m/2} e^{-2 pi i j xi} dxi. N_m equals floor(m)+1 on a subset of (0,1) of measure m-floor(m) and floor(m) on the rest, up to null sets. So T is bounded and boundedly invertible on l^2(Z), and (T^{-1})_{00} = (w/rho)(x) int_0^1 dxi/N_m = (w/rho)(x) v(m).

**Lemma 5.** (i) liminf (M_n^{-1})_{ii} >= (w(x)/rho(x)) v(gamma/r(x)).
(ii) Let mu_0 > 0 be fixed and let Pi_n be the orthogonal projection onto the span of the eigenvectors of M_n with eigenvalue < mu_0. Then limsup ((1-Pi_n)M_n^{-1})_{ii} <= (w(x)/rho(x)) v(gamma/r(x)).

*Proof.* (i) For every finitely supported real c on Z with c_0 != 0 (used at the indices i+j), Cauchy-Schwarz gives (M_n^{-1})_{ii} >= c_0^2/(c^TM_nc) -> c_0^2/<c,Tc>. Letting c -> T^{-1}e_0 in l^2, the right side tends to (T^{-1})_{00}.
(ii) Let eps > 0 and let u be real and finitely supported on Z with |Tu-e_0| <= eps and |<u,Tu> - (T^{-1})_{00}| <= eps. Let s >= 1 be an integer with 2s >= max(alpha,beta)+1/2, p' = p-2s (still p'/N -> gamma), D(y) = ((1-y^2)/(1-x_i^2))^s, q = (1/N) sum_j u_j kappa_{p'}(x_{i+j}, .), and q~ = qD in P_{p-1}. By (4.1) for p', N||q||_w^2 = u^T((1/N)kappa_{p'}(x_{i+j},x_{i+k}))u -> <u,Tu>. For fixed small th_0 > 0, (J3), (J1) and |phi_k(x_{i+j})| <= C give N int_{|y-x|>th_0} |q|^2 w dy <= C/(N th_0^2) -> 0, and |D-1| <= C th_0 for |y-x| <= th_0, n large; |D| <= C. Letting n -> infinity, then th_0 -> 0: N||q~||_w^2 -> <u,Tu>.
Values at nodes: let de_l = q~(x_l) - delta_{il}. For fixed integer R_0, sum_{|l-i| <= R_0} de_l^2 -> sum_{|j| <= R_0} ((Tu)_j-delta_{0j})^2 <= eps^2. For nodes with |l-i| > R_0 in a fixed compact neighbourhood of x in (-1,1), (J3) and (J1) give |q~(x_l)| <= C_u/|l-i| (R_0 large; distances there are >= c|l-i|/n), so these contribute <= C_u/R_0. For the other nodes |q~(x_l)| <= (C_u/N)(|phi_{p'}|+|phi_{p'-1}|)(x_l)(1-x_l^2)^s <= C_u/N by (J1) and the choice of s (by continuity also at +-1), contributing <= C_u/N. So limsup |de|^2 <= eps^2 + C_u/R_0 for every R_0, i.e. limsup |de| <= eps.
Let de also denote the vector (de_l). q~ has the values e_i+de at the nodes (e_i the unit vector), and the least squared norm of a polynomial in P_{p-1} with values y is y^T(AA^T)^{-1}y = |M_n^{-1/2}y|^2/N. So |M_n^{-1/2}(e_i+de)| <= (N||q~||_w^2)^{1/2}, and since |(1-Pi_n)M_n^{-1/2}de| <= mu_0^{-1/2}|de|,
((1-Pi_n)M_n^{-1})_{ii} = |(1-Pi_n)M_n^{-1/2}e_i|^2 <= ( (N||q~||_w^2)^{1/2} + mu_0^{-1/2}|de| )^2,
whose limsup is <= ( ((T^{-1})_{00}+eps)^{1/2} + mu_0^{-1/2} eps )^2. Let eps -> 0. QED

*Proof of (4).* Let gamma > gamma_+, p = floor(gamma n). V = tr(AA^T)^{-1} = (1/N) sum_i (M_n^{-1})_{ii}. By Lemma 4 the summands are bounded, and Pi_n = 0 in Lemma 5 for some mu_0 > 0 and n large, so Lemma 5 gives (M_n^{-1})_{ii} -> (w/rho)(x)v(gamma/r(x)) whenever x_{i_n} -> x in (-1,1). For t in (0,1) let F_n(t) = (M_n^{-1})_{ii} with i = floor(tN). Then x_i -> R^{-1}(t), so F_n(t) -> (w/rho)(x)v(gamma/r(x)) at x = R^{-1}(t), and V = int_0^1 F_n(t)dt + O(1/N). By bounded convergence and the substitution t = R(x), V -> int v(gamma/r(x)) w(x) dx. As v < 1 on (1,infinity) and gamma/r > 1, the limit is < 1. As gamma decreases to gamma_+, bounded convergence gives int v(gamma_+/r)w; if rho != eta, r < gamma_+ on a nonempty open set and the value is < 1; if rho = eta it is v(1) = 1. QED

## 5. Bias (part (5))

r, hence rho, is now locally Hoelder on (-1,1). Put m_gamma(x) = h_gamma(x)/rho(x) for gamma >= 1; m_gamma >= 1 a.e., with h_gamma locally bounded.

**𝓔 is at most countable.** For real c >= 1 and gamma > 1 let Z(gamma,c) = {x : m_gamma(x) = c}. If c > 1, Z(gamma,c) lies in {h_gamma > rho}, and by Lemma 1(a) h_{gamma'} > h_gamma a.e. on it for gamma' > gamma; so for fixed c the sets Z(gamma,c), gamma > 1, are disjoint up to null sets, and only countably many have positive measure. Take c = 2,4,6,... . **(5.1)**

If gamma = 1 then for n > deg f, p = n, Efhat = f, B = 0, and B_1(f) = 0 as m_1 = 1. **From now on gamma > 1 is fixed**, p = floor(gamma n), n so large that p > n and p > deg f; h = h_gamma, m = m_gamma.

**Projection.** N_n = N_{n,p} := {u in P_{p-1} : u(x_i) = 0 for all i} has dimension p-n. A^+A is the orthogonal projection onto (ker A)^perp, and ker A corresponds to N_n. So f - Efhat = P f, where P = P_{N_n} is the orthogonal projection of L^2(w) onto N_n, and B(n,p;f) = ||Pf||_w^2. **(5.2)**

**Phases.** Let s_n(x) = N R(x) - a_0, a_0 = 0 (closed), 1/2 (open); so s_n(x_i) = i, and the nodes are exactly the points of [-1,1] where s_n is an integer. For real xi let e_xi(x) = exp(2 pi i xi s_n(x)). For b in L^1(-1,1) and real k != 0, int b e_k dx -> 0 as n -> infinity (substitute t = R(x) and use the Riemann-Lebesgue lemma). **(5.3)**

**Counting.** Call real xi *admissible* (for gamma) if m(x)/2+xi and m(x)/2-xi are not integers for a.e. x. All but countably many xi are admissible: the sets Z(gamma,c), c >= 1 real, are disjoint, so only countably many c have |Z(gamma,c)| > 0, and xi is admissible unless c/2+xi or c/2-xi is an integer for one of these c. For admissible xi put
KK_xi(x) = {k in Z : |k+xi| < m(x)/2}, J_xi = #KK_xi, d_xi = 1-1/J_xi if |xi| < m/2, d_xi = 0 otherwise.
For a.e. x the interval (-m/2-xi, m/2-xi) has length m >= 1 and no integer endpoint, so J_xi >= 1, J_xi is finite, and KK_xi(x) is a set of consecutive integers. xi = 0 is admissible iff gamma is not in 𝓔, and then J_0 = 1+2floor(m/2), so B_gamma(f) = int f^2 d_0 w.

**Bernstein in the bulk.** Let I' be a compact interval in the interior of a compact interval I'' in (-1,1). For q in P_d, d <= Cn, int_{I'}|q'|^2 dx <= C n^2 int_{I''}|q|^2 dx <= C n^2 ||q||_w^2, by scaling int_{-1}^1 (1-y^2)|q'|^2 dy <= d(d+1) int_{-1}^1 |q|^2 dy (Legendre expansion). Twice applied, int_{I'}|q''|^2 <= C n^4||q||_w^2. **(5.4)**

### 5.1 Weak limits of null polynomials

**Lemma 6.** Let xi be admissible and u_n in N_n, ||u_n||_w <= C, for n in an infinite set along which u_n conj(e_{xi+k}) -> a_k weakly in L^2(w) for every k in Z. Then
(i) for a.e. x: a_k(x) = 0 for k not in KK_xi(x), and sum_{k in KK_xi(x)} a_k(x) = 0;
(ii) liminf ||u_n||_w^2 >= int sum_k |a_k|^2 w dx.

*Proof.* (i) Fix integers K_1 <= K_2 and de > 0, and let E be the set of x with K_2+1+xi >= m(x)/2+de and 1-K_1-xi >= m(x)/2+de. We show sum_{k=K_1}^{K_2} a_k = 0 a.e. on E. **(5.5)** This suffices: for a.e. x, with KK_xi(x) = {k_1,...,k_2}, admissibility gives k_2+1+xi > m/2 and 1-k_1-xi > m/2, so x is in such a set E for all K_1 <= k_1, K_2 >= k_2 (with some rational de); subtracting (5.5) for different pairs gives a_k(x) = 0 outside KK_xi(x), and then the sum vanishes.

*Set-up.* By Egorov's theorem and (0.2) it is enough to prove (5.5) a.e. on compact sets G in E, G in (-1,1), on which the o(tau) in (0.2) for h = h_gamma is uniform. Let be in (0,1] be a Hoelder exponent of rho on a compact interval G_1 in (-1,1) containing G in its interior. Choose e_0 in (0,1) with (1-e_0)(1+be) > 1, and put T = n^{-1+e_0}, T' = T log n. So

s_n(x+t) = s^(t) + O(eps_n), s^(z) := s_n(x)+N rho(x) z, for x in G, |t| <= 4T', where eps_n = C n T'^{1+be} -> 0. **(5.6)**

*Growth.* There are ups_n -> 0 with |u_n(x+t+iy)| <= C n^C exp( n(pi h(x)+ups_n)|y| ) for x in G, |t| <= 2T', |y| <= 2T'. **(5.7)** Indeed, by Lemma 3, (3.1), L_gamma <= l_gamma on [-1,1] and (0.2), the function log|u_n(x+t+iy)| - C log n - n pi h(x) y is <= 0 for y = 0 and <= n ups_n' T' in the rectangle |t| <= 4T', 0 <= y <= 4T', with ups_n' -> 0 uniformly on G. It is subharmonic, and the harmonic measure of the three sides other than the bottom, seen from a point with |t| <= 2T', 0 < y <= 2T', is <= Cy/T'. So it is <= C n ups_n' y there. The case y < 0 is the same.

*Local functional.* Let chi(z) = (T sqrt pi)^{-1} exp(-z^2/T^2), entire, and for x in G
J_n(x) = int_{|t| <= T'} u_n(x+t) chi(t) sum_{k=K_1}^{K_2} conj(e_{xi+k}(x+t)) dt.
Let J^_n(x) be the same integral with s_n(x+t) replaced by s^(t) in the exponentials. By (5.6), int_G |J_n-J^_n| dx <= C eps_n int_G int_{|t| <= T'} |u_n(x+t)|chi(t) dt dx <= C eps_n int_{G_1}|u_n| dx -> 0.

*Claim: J^_n -> 0 in L^1(G).* Choose t_- < 0 < t_+ within 1/(N rho(x)) of -T' and T' with s^(t_-), s^(t_+) in 1/2+Z. Changing the limits of integration from -T', T' to t_-, t_+ changes J^_n(x) by at most C n^C exp(-(log n)^2/4) -> 0. Put Y(z) = u_n(x+z)chi(z)exp(-2 pi i xi s^(z)), entire, and Q = exp(2 pi i s^). Then
sum_{k=K_1}^{K_2} Q^{-k} = (Q^{-K_2} - Q^{1-K_1})/(1-Q).
Let Ga_+ be the path from t_- vertically up to t_-+iT, horizontally to t_++iT, and down to t_+; Ga_- its mirror image below the real axis. The integrand Y sum Q^{-k} is entire, so its integral over [t_-,t_+] equals that over Ga_+.
- Second term on Ga_+: at height y >= 0, |exp(2 pi i(1-K_1-xi)s^)| = exp(-2 pi(1-K_1-xi)N rho(x) y) <= exp(-pi N h(x)y - 2 pi de N rho(x) y). With (5.7) and |n-N| <= 1, |Y Q^{1-K_1}| <= C n^C |chi| exp(-cny) for n large. On the vertical sides Q is negative, so |1-Q| >= 1, and |chi| <= C n exp(-(log n)^2/4); on the top |Q| <= 1/2, |chi| <= Cn and exp(-cnT) = exp(-cn^{e_0}). So the contribution tends to 0 uniformly on G.
- First term: by the residue theorem (Ga_- followed by the reverse of Ga_+ is counterclockwise), int_{Ga_+} = int_{Ga_-} - 2 pi i sum Res. The integrand here is Y Q^{-K_2}/(1-Q), and its only possible poles are the zeros of 1-Q, i.e. the la with s^(la) in Z. They are real, since s^ is affine with real coefficients and slope N rho(x) > 0; those enclosed by the two paths are the ones in (t_-,t_+), and none lies on the paths, since s^(t_-) and s^(t_+) are in 1/2+Z. The sum runs over all these la, whether or not Y(la) = 0. At each of them Q = 1 and 1-Q has derivative -2 pi i N rho(x), not 0, so the zero of 1-Q is simple. If Y(la) is not 0, then la is a simple pole and -2 pi i Res = Y(la)/(N rho(x)). If Y(la) = 0, the singularity at la is removable, its residue is 0, and -2 pi i Res = Y(la)/(N rho(x)) holds too, both sides being 0. On Ga_-, at height -y, |exp(-2 pi i(K_2+xi)s^)| = exp(-2 pi(K_2+xi)N rho y) and |Q| = exp(2 pi N rho y); on the vertical sides |1-Q| >= |Q|, on the bottom |1-Q| >= |Q|/2. So the integrand is at most 2|u_n(x+z)chi(z)|exp(-2 pi(K_2+1+xi)N rho(x)y), and as above the contribution tends to 0 uniformly on G.
So J^_n(x) = (N rho(x))^{-1} sum_la Y(la) + o(1) uniformly on G. If s^(la) = j, then by (5.6) and since s_n' = N rho >= cn on G_1, there is a point x+t_la with s_n(x+t_la) = j and |t_la-la| <= C eps_n/n. It is a node, so u_n(x+t_la) = 0, and |u_n(x+la)| <= (C eps_n/n) sup_{I_la}|u_n'|, where I_la is the interval of length 1/n centred at x+la (n large). As sup_I |v| <= |I|^{-1} int_I|v| + int_I|v'|, and points la have distance >= c/n, so that the I_la overlap at most C times,
(1/(N rho)) sum_la |Y(la)| <= (C eps_n/n^2) int_{|t| <= 2T'} ( n|u_n'|+|u_n''| )(x+t) chi_1(t) dt, chi_1(t) = T^{-1}exp(-t^2/(2T^2)),
because chi(la) <= C chi_1(t) if |t-la| <= 1/n. Integrating over x in G and using (5.4) gives <= C eps_n -> 0. This proves the claim. So J_n -> 0 in L^1(G).

*End of (i).* For bounded measurable b on G, int_G b J_n dx = int u_n(y) sum_{k=K_1}^{K_2} conj(e_{xi+k}(y)) be_n(y) dy, be_n(y) = int_G b(x)chi(y-x)1_{|y-x| <= T'}dx. be_n -> b 1_G in L^2(dy), with supports in G_1, where w is between positive constants. So the right side tends to int_G b sum_{K_1}^{K_2}a_k dx, which is therefore 0. This is (5.5).

(ii) Let KK be a finite set of integers and b_k, k in KK, continuous functions with compact support in (-1,1). By (5.3), ||sum b_ke_{xi+k}||_w^2 -> int sum|b_k|^2 w. Expanding 0 <= ||u_n-sum b_ke_{xi+k}||_w^2, liminf||u_n||_w^2 >= 2Re int sum a_k conj(b_k) w - int sum|b_k|^2 w. Let b_k -> a_k in L^2(w), then KK increase to Z. QED

### 5.2 Upper bound at every frequency, and equality

**Lemma 7.** Let xi be admissible, F in L^2(w) real, u_n = P(F e_xi), Phi_n = ||u_n||_w^2, Phi = int F^2 d_xi w dx.
(i) limsup Phi_n <= Phi.
(ii) If |xi| < 1/2 and Phi_n -> Phi along a subsequence, then along it ||u_n-v_n||_w -> 0, v_n = F( e_xi - J_xi^{-1} sum_{k in KK_xi} e_{xi+k} ).

*Proof.* Pass to a further subsequence with Phi_n -> be (the limsup in (i), Phi in (ii)) and u_n conj(e_{xi+k}) -> a_k weakly for all k (||u_n||_w <= ||F||_w). As P is an orthogonal projection, Phi_n = <F e_xi,u_n>_w, so be = int F conj(a_0) w. Take x as in Lemma 6(i). If |xi| >= m/2 or KK_xi(x) = {0}, then a_0(x) = 0 = d_xi(x). Otherwise 0 is in KK_xi, J = J_xi >= 2, a_0 = -sum_{k != 0} a_k, and by Cauchy-Schwarz

sum_k|a_k|^2 >= |a_0|^2+|a_0|^2/(J-1) = |a_0|^2/d_xi. **(5.8)**

With Lemma 6(ii), be >= int_{d_xi>0} (|a_0|^2/d_xi) w, so by Cauchy-Schwarz be = |int F conj(a_0) w| <= Phi^{1/2} be^{1/2}. This is (i).
(ii) Now be = Phi, and 0 is in KK_xi a.e. as |xi| < 1/2 <= m/2. int_{d_xi>0} |a_0 d_xi^{-1/2} - F d_xi^{1/2}|^2 w <= be-2be+Phi = 0, so a_0 = F d_xi a.e. Then be >= int sum|a_k|^2 w >= int_{d_xi>0}(|a_0|^2/d_xi)w = Phi = be, so equality holds in (5.8) a.e., all a_k vanish where J = 1, and a_k = -a_0/(J-1) = -F/J for k in KK_xi\{0}, a_k = 0 off KK_xi. So a_k is the coefficient of e_{xi+k} in v_n. Given eps > 0 choose a measurable set X_eps on which J_xi is bounded, with int over the complement of F^2 w <= eps; replacing v_n by v_n 1_{X_eps} costs at most 2 eps^{1/2} in norm. By weak convergence and (5.3), <u_n,v_n>_w and ||v_n||_w^2 both tend to int F^2( d_xi^2+(J-1)/J^2 )w = int F^2 d_xi w = Phi. So ||u_n-v_n||_w^2 -> Phi-2Phi+Phi = 0. Every subsequence has such a further subsequence. QED

For gamma not in 𝓔, xi = 0 and F = f in Lemma 7(i) give **limsup B(n,p;f) <= B_gamma(f)**.

### 5.3 A trace identity

**Lemma 8.** Let F = (rho/w)^{1/2} (so ||F||_w = 1), Phi_n(xi) = ||P(F e_xi)||_w^2 and Phi(xi) = int F^2 d_xi w dx = int rho d_xi dx. Then Phi_n -> Phi in L^1(-tau,tau) for every tau > 0.

*Proof.* *Total mass.* Let u_1,...,u_{p-n} be an orthonormal basis of N_n. Phi_n(xi) = sum_j |int conj(u_j) (rho w)^{1/2} e_xi dx|^2. Substituting t = R(x), the integral is, up to a factor of modulus 1, int_0^1 [conj(u_j)(w/rho)^{1/2}](x(t)) e^{2 pi i xi N t}dt. By Plancherel in xi,
int_R Phi_n dxi = (1/N) sum_j int |u_j|^2 (w/rho) rho dx = (p-n)/N -> gamma-1. **(5.9)**
*Integral of Phi.* Fix x with m(x) >= 1 finite. For a.e. xi_0 in (0,1), exactly J = J_{xi_0}(x) >= 1 of the numbers xi in xi_0+Z satisfy |xi| < m(x)/2, each with d_xi(x) = 1-1/J. So the sum of d_xi(x) over xi_0+Z is J-1; as int_0^1 J_{xi_0}(x)dxi_0 = m(x), int_R d_xi(x)dxi = m(x)-1, and int_R Phi dxi = int rho(m-1)dx = int (h-rho)dx = gamma-1. **(5.10)**
*Tails.* We show sup_n int_{|xi|>X} Phi_n dxi -> 0 as X -> infinity (sup over all large n). Let eps > 0. By (J1), kappa_p(x,x) <= Cn eta/w. Choose psi in C^1 with compact support in (-1,1) with int (eta/w)( w^{1/2}-psi rho^{1/2} )^2 dx <= eps; this is possible: outside a compact interval psi = 0 costs int eta, which is small, and on it w and rho are continuous and positive. Write (w/rho)^{1/2} = psi + ((w/rho)^{1/2}-psi). By Plancherel the second part contributes to the integral over all xi at most 2(1/N) int kappa_p(x,x) ((w/rho)^{1/2}-psi)^2 rho dx <= C eps. For the first part, int conj(u_j) psi rho e_xi dx = -(2 pi i xi N)^{-1} int (conj(u_j) psi)' e_xi dx, so it contributes at most
2 (2 pi X N)^{-2} (1/N) sum_j int |(u_j psi)'|^2 rho^{-1} dx <= (C_psi/(X^2 n^3)) int_{supp psi} sum_j (|u_j|^2+|u_j'|^2)dx.
For each x, sum_j|u_j'(x)|^2 is the maximum of |q'(x)|^2 over q in N_n, ||q||_w = 1, so it is <= sum_{k<p}phi_k'(x)^2, and likewise sum_j|u_j(x)|^2 <= kappa_p(x,x). By (5.4) applied to phi_k the last integral is <= C_psi n^3. So the tail is at most C eps + C_psi/X^2 uniformly in n. Choose eps small, then X large.
*Conclusion.* 0 <= Phi_n <= 1 and limsup Phi_n <= Phi for a.e. xi (Lemma 7(i)), so int_{-X}^X max(0,Phi_n-Phi)dxi -> 0 for each X. By (5.9), (5.10), int_{-X}^X(Phi-Phi_n)dxi <= o(1)+int_{|xi|>X}Phi_n dxi. So for X >= tau, limsup int_{-tau}^tau|Phi-Phi_n| dxi <= limsup int_{|xi|>X}Phi_n dxi, which tends to 0 as X -> infinity. QED

Lemmas 6-8 hold for every gamma > 1, also for gamma in 𝓔.

### 5.4 Lower bound

Let gamma > 1, gamma not in 𝓔, B_gamma(f) > 0. We show liminf B(n,p;f) >= B_gamma(f). Fix an infinite set of n along which B(n,p;f) converges to its liminf.

Let ze > 0. Since f(w/rho)^{1/2} is in L^2(rho dx), there is a real polynomial q_0 with int |q_0(rho/w)^{1/2}-f|^2 w dx = int|q_0-f(w/rho)^{1/2}|^2 rho dx <= ze. Let F = (rho/w)^{1/2}.

Let 0 < tau < 1/4 with gamma' := gamma-2 sqrt(tau) > 1, p' = floor(gamma'n). By Lemma 8 for gamma', along an infinite subset of the fixed set, Phi_n -> Phi a.e. on (-tau,tau). Take an admissible xi (for gamma') in (-tau,tau) where this holds, and let u_n = P_{N_{n,p'}}(F e_xi) and v_n be as in Lemma 7 (for gamma'). By Lemma 7(ii) ||u_n-v_n||_w -> 0.

*Removing the frequency.* The function th -> e_{-xi}(cos th) is even, continuous and 2pi-periodic with Lipschitz constant 2 pi|xi| N gamma_+/pi <= 2 tau gamma_+ n. Indeed, for real th outside pi Z, cos th lies in (-1,1), where R has the continuous derivative rho = r eta, so |d/dth R(cos th)| = rho(cos th)|sin th| = r(cos th)/pi <= gamma_+/pi. At th in pi Z the function R(cos th) need not be differentiable, and no derivative is used there: on each open interval (j pi,(j+1) pi), j an integer, integrating the derivative gives the Lipschitz bound, by continuity it holds on the closed interval [j pi,(j+1) pi], and for any real th < th' one adds the bounds over the pieces into which the points of pi Z divide [th,th']. By Jackson's theorem (applied to real and imaginary part) there is an even trigonometric polynomial of degree <= d_n = ceil(sqrt(tau) n), that is, a polynomial E_n in P_{d_n} in x = cos th, with |E_n-e_{-xi}| <= C sqrt(tau) on [-1,1], C independent of tau and n. Put y_n = q_0 E_n u_n. It vanishes at all nodes, and its degree is <= p'-1+deg q_0+sqrt(tau)n+1 <= p-1 for n large. So y_n is in N_{n,p}. Moreover ||y_n-z_n||_w <= C_{q_0}sqrt(tau)+o(1), with

z_n = q_0 e_{-xi} v_n = q_0F( 1-J^{-1} sum_{k in KK} e_k ), J = J_xi, KK = KK_xi formed with gamma'.

As 0 is in KK, by (5.3) (truncating to sets where J is bounded, as in Lemma 7) with d' = 1-1/J: <z_n,f>_w -> int q_0F f d'w and ||z_n||_w^2 -> int q_0^2F^2 d'w.

*Limits.* By (5.2), B(n,p;f) >= |<f,y_n>_w|^2/||y_n||_w^2 whenever y_n != 0. Now let tau -> 0 along a sequence, with xi = xi(tau) and gamma' increasing to gamma. By (1.2) m_{gamma'} -> m_gamma a.e., xi -> 0, and m_gamma(x)/2 is not an integer for a.e. x; so J -> 1+2floor(m_gamma/2) = J_0 and d' -> d_0 a.e. So by dominated convergence, with q_0 fixed,
liminf B(n,p;f) >= (int q_0F f d_0w)^2 / int q_0^2F^2 d_0w,
provided the denominator is positive. As ze -> 0, q_0F -> f in L^2(w), and the right side tends to int f^2d_0w = B_gamma(f) > 0. This proves the limit in (5).

### 5.5 The remaining claims of (5)

*Monotonicity and continuity.* m_gamma is nondecreasing in gamma, so B_gamma(f) is. If gamma_0 >= 1 is not in 𝓔, then m_{gamma_0}/2 is a.e. not an integer (m_1 = 1), and by (1.2) floor(m_gamma/2) -> floor(m_{gamma_0}/2) a.e. as gamma -> gamma_0 monotonically; by dominated convergence B_gamma(f) -> B_{gamma_0}(f).

*Zero bias.* Let gamma > gamma_+, gamma not in 𝓔; then m_gamma = gamma/r. If gamma <= 2gamma_-, then gamma/(2r) <= 1, with equality only on a null set as gamma is not in 𝓔; so the floor is 0 a.e. and B_gamma(f) = 0. If gamma > 2gamma_-, then gamma/(2r) > 1 on a nonempty open subset of (-1,1), and B_gamma(1) > 0.

*𝓔 cannot be left out.* Let rho = w = eta, gamma = 2, f = 1, n >= 2, p = 2n. Then h_2 = 2 eta, so h_2/(2 rho) = 1 everywhere, 2 is in 𝓔, and B_2(1) = 2/3. By (5.2), B(n,2n;1) = ||P 1||_w^2.
Open rule: the nodes are cos((i+1/2)pi/n) up to order, the zeros of the Chebyshev polynomial Ch_n, so N_n = Ch_n P_{n-1}, which is orthogonal to 1. So B(n,2n;1) = 0.
Closed rule: the nodes are cos(pi i/N), N = n-1. For j >= 0 the vectors of values of Ch_j and Ch_{j'} at the nodes agree if j' = +-j mod 2N, and those of Ch_0,...,Ch_N are linearly independent. So N_n is spanned by the differences Ch_j-Ch_{j'} with 0 <= j, j' <= 2n-1 = 2N+1 and j' = +-j mod 2N. The only index j' with 0 < j' <= 2N+1 and j' = 0 mod 2N is 2N. So P 1 is the projection of 1 onto 1-Ch_{2N}, and B(n,2n;1) = 1/||1-Ch_{2N}||_w^2 = 1/(1+1/2) = 2/3.

*𝓔 is empty if rho is real analytic on (-1,1) and r is even, nonincreasing on [0,1] and not constant.* Suppose h_gamma = 2j rho on a set of positive measure for an integer j >= 1 and gamma > 1. If gamma >= gamma_+, then gamma eta = 2j rho on it, so everywhere on (-1,1) by analyticity, and r is constant: contradiction. Let gamma < gamma_+, a = a(gamma) in (0,1). On |x| <= a, h_gamma = rho != 2j rho. By symmetry h_gamma = 2j rho on a subset of (a,1) of positive measure. By (2.2), as in (2.1), h_gamma(x) = eta(x)[ gamma_+ - int_{[0,a]} x (x^2-b^2)^{-1/2} dG^-(b) ] for a < x < 1, which is real analytic on (a,1). So h_gamma = 2j rho on (a,1). On the other hand, by the definition of h_gamma in (2.2), h_gamma(x)-rho(x) = eta(x) int_{(a,x)} x(x^2-b^2)^{-1/2} dG^-(b), and G is C^1 on [0,1) since r is C^1 on (-1,1); so this is <= C int_a^x (x^2-b^2)^{-1/2}db -> 0 as x decreases to a. So 2j rho(a) = rho(a), a contradiction with rho(a) > 0. QED

## 6. The upper end of the window (part (6))

In this section r is even, nonincreasing on [0,1] and not constant, so gamma_+ = r(0) > 1. Constants C, c > 0 depend only on rho, w and the node rule (from 6.2 on also on T_0 below). For p >= n put gamma = p/n; it now varies with n. log^+ = max(log, 0).

### 6.1 Proof of (a)

It suffices to consider n large, since for each n there are finitely many p and 0 < V(n,p) < infinity. Let n <= p <= gamma_+ n, gamma = p/n.

*Uniformity.* By Lemma 1(c), h_gamma <= gamma_+ eta for 1 <= gamma <= gamma_+. So the constants in (0.1), in Lemma 2 for the densities rho and h_gamma - rho, and in Lemma 3 (whose proof uses only these bounds and the counting bound for the nodes) can be taken independent of gamma in (1,gamma_+]. For gamma = 1 and p = n, a polynomial u of degree <= n vanishing at all nodes is a multiple of om_n, and Lemma 3 holds by Lemma 2: om_n satisfies |om_n(z)| <= n^C exp(n U^rho(z)), and max_{[-1,1]} |om_n| >= n^{-C} exp(n max_{[-1,1]} U^rho), as by (0.1) there is a point at distance >= n^{-4} from all nodes where U^rho exceeds its maximum minus C/n.

*Upper bound.* The construction in 3.2 (without the y_j if p = n) gives V <= C n^C exp(n Lambda(p/n)) uniformly.

*Lower bound.* We claim that for |x| <= 1/2 and 1 <= gamma <= gamma_+

**(6.1)** 0 <= L_gamma(x) - L_gamma(0) <= C (gamma_+ - gamma) |x|.

By (2.2), for 1 < gamma < gamma_+ the difference is int_gamma^{gamma_+} ( g_{Sigma_{a(s)}}(0) - g_{Sigma_{a(s)}}(x) ) ds. Let 0 < a < 1. If |x| >= a the integrand with a(s) = a is artanh a <= artanh |x| <= C|x|. If |x| < a, then g_{Sigma_a}(x) = artanh t with t = sqrt((a^2-x^2)/(1-x^2)) (from cosh g_{[a^2,1]}(u) = (1+a^2-2u)/(1-a^2) for u < a^2 and tanh^2(g/2) = (cosh g - 1)/(cosh g + 1)). As 1-t^2 = (1-a^2)/(1-x^2) and artanh t = log(1+t) - (1/2) log(1-t^2),

**(6.2)** 0 <= artanh a - artanh t = log((1+a)/(1+t)) - (1/2) log(1-x^2) <= (a-t) + C x^2 <= x^2/a + C x^2 <= C|x|,

because t >= sqrt(a^2-x^2) and a - sqrt(a^2-x^2) <= x^2/a. This proves (6.1); the ends gamma = 1, gamma_+ follow by (1.2).

As rho(0) > 0, some node x_i has |x_i| <= C/n. Since h_gamma is bounded near 0 uniformly in gamma, |L_gamma(x+iy) - L_gamma(x)| <= C|y| for |x| <= 1/4, |y| <= 1. So n L_gamma(z) <= n L_gamma(0) + C on the circle |z-x_i| = 1/n. With this, the lower bound in 3.2 reads 1 <= C n^C ||Q_i||_w exp(-n Lambda(p/n)/2), as l_gamma - L_gamma(0) = Lambda(gamma)/2. So V >= c n^{-C} exp(n Lambda(p/n)). This proves (a). QED

### 6.2 Set-up for (b)

From now on (r(0)-r(x))/x^q -> kappa > 0 as x decreases to 0. As r is nonincreasing on [0,1],

**(6.3)** c|x|^q <= gamma_+ - r(x) <= C|x|^q for |x| <= 1.

Fix T_0 > 0. We consider integers p with 0 <= s := gamma_+ n - p <= T_0 W_n, and n large; all estimates are uniform in such p. "o(1)" is uniform in p. Put

t_1 = n^{-1/(q+1)} log n, t_2 = n^{-1/(q+1)} (log n)^2.

By part (3), a(gamma) = ((gamma_+-gamma)/(kappa m_q))^{1/q}(1+o(1)) as gamma increases to gamma_+. Fix C' > 0. As W_n = o(n) and gamma_+ > 1, for n large every integer p' with 0 < gamma_+ n - p' <= C' W_n satisfies 1 < p'/n < gamma_+. So a(p'/n) is defined for these p', and

**(6.4)** a(p'/n) <= C n^{-1/(q+1)} (log n)^{1/(q+1)} = o(t_1) if 0 < gamma_+ n - p' <= C' W_n, with C depending also on C'.

M_n = (1/N) A A^T as in section 4, and Q(c) = c^T M_n c = |A^T c|^2/N for c in R^n. lambda_min is the smallest eigenvalue of M_n.

**Proposition 9.** There are mu_0 > 0 and eps_n -> 0 (depending on T_0) such that for all p as above:
(i) at most n^{eps_n} eigenvalues of M_n (with multiplicity) are < mu_0;
(ii) lambda_min >= n^{-eps_n} exp(-n Lambda(p/n));
(iii) if moreover s >= W_n/T_0, then V(n,p) >= n^{-1-eps_n} exp(n Lambda(p/n)).

6.3-6.5 contain the proof, 6.6 the conclusion.

### 6.3 Localisation: proof of (i), and where small eigenvectors live

First let w = eta. A_p denotes A_{n,p}.

**Lemma 11.** Let chi_1,...,chi_J be real polynomials, deg chi_j <= e_j < p. Then for c in R^n, sum_j |A_{p-e_j}^T (chi_j c)|^2 <= max_{[-1,1]} (sum_j chi_j^2) |A_p^T c|^2, where (chi_j c)_i = chi_j(x_i) c_i.
*Proof.* All polynomials in this proof have real coefficients, and <u,v>_w = int_{-1}^1 u v w dx for them. Let g = sum_i c_i kappa_p(x_i,.), a real polynomial, so ||g||_w = |A_p^T c| and <g,u>_w = sum_i c_i u(x_i) for real u in P_{p-1}. For real u in P_{p-e_j-1}, sum_i c_i chi_j(x_i) u(x_i) = <g,chi_j u>_w = <chi_j g,u>_w. These u are the sums u = sum_{k < p-e_j} b_k phi_k with real vectors b = (b_k), and then ||u||_w = |b| and the number sum_i c_i chi_j(x_i) u(x_i) is the scalar product of b and A_{p-e_j}^T(chi_j c). So the supremum of these real numbers over real u in P_{p-e_j-1} with ||u||_w = 1 is |A_{p-e_j}^T(chi_j c)|, and by Cauchy-Schwarz it is <= ||chi_j g||_w. Sum the squares. QED

*Cut-offs.* Write x = cos th, th in [0,pi], psi = th - pi/2, so |x| = |sin psi| <= |psi|. For an integer m >= 1 let K_m(t) = ( sin(mt/2)/(m sin(t/2)) )^4, an even trigonometric polynomial of degree 2(m-1), and for al in [0,pi] let chi_{al,m}(cos th) = K_m(th-al) + K_m(th+al), a polynomial in x of degree <= 2m. For |t| <= pi, 0 <= K_m(t) <= min(1,(pi/(m|t|))^4), and K_m(t) >= (2/pi)^4 if |t| <= pi/m. The distance of th+al to 2 pi Z is min(th+al, 2pi-th-al) >= |th-al|. So

**(6.5)** 0 <= chi_{al,m}(cos th) <= 2 min(1,(pi/(m|th-al|))^4), and chi_{al,m}(cos th) >= (2/pi)^4 if |th-al| <= 1/m.

Let be in (0,1] be a constant to be fixed below. Let u_k = 2^k t_1 for 0 <= k <= k_1, where k_1 is chosen with u_{k_1} in [1/4,1/2). Shells: S_k = {u_k <= |psi| <= 2u_k} for k < k_1, S_{k_1} = {u_{k_1} <= |psi| <= pi/2}. Put m_k = ceil(be n u_k^q); then m_k u_k >= be 2^{k(q+1)} (log n)^{q+1}. In S_k choose centres al such that every point of S_k is within 1/m_k of a centre, and an interval of length l contains at most C(1+m_k l) centres; they get m_al = m_k. Add one *central* centre al = pi/2 with m_al = ceil(1/t_1). Write chi_al = chi_{al,m_al}, e_al = 2 m_al. With constants C, c_2 not depending on be, and for n large:

**(6.6)** sum_al chi_al^2 <= C on [-1,1]; sum over the noncentral al of chi_al^2 >= c_2 where |psi| >= t_1; sum over all al of chi_al^2 >= c_2 on [-1,1]; and for every fixed R >= 1, sum_{al : |th-al| > R/m_al} chi_al(cos th)^2 <= C R^{-7} + o(1) uniformly in th.

The lower bounds are clear from (6.5) (for the central centre note pi/ceil(1/t_1) >= t_1). For the others fix th. The shells S_k with |k-k_0| <= 1, where S_{k_0} contains th, contribute at most C sum_al min(1,(m_k|th-al|)^{-8}), which is <= C, and <= CR^{-7} for the restricted sum. For the remaining shells the distance from th to S_k is >= c u_k, and S_k has <= C m_k u_k centres, so together they contribute <= C sum_k (m_ku_k)^{-7} = o(1). (If |psi| < t_1, use k = 0, 1 in place of |k-k_0| <= 1.) The central term is <= C min(1,(m_al|psi|)^{-8}).

*Windows.* For R >= 1 let I_al = {i : |th_i-al| <= R/m_al}, x_i = cos th_i.

**Lemma 12.** One can fix be such that there is c_1 > 0, not depending on R, with: for each R >= 1 and all n >= n(R), for all noncentral al and all u in R^n supported in I_al, |A_{p-e_al}^T u|^2 >= c_1 N |u|^2. For the central al the same holds for all u supported in I_al and orthogonal to a certain subspace of dimension <= C_R (log n)^{C}.

*Proof.* *Outer shell k = k_1.* Let c_4 = min{gamma_+ - r(cos th) : |psi| >= 1/5} > 0. For n large I_al lies in {|psi| > 1/5}. An arc of the circle between neighbouring points among +-th_i, i in I_al, either has length >= 2/5 or stays in {r(cos th) <= gamma_+-c_4}; since int r(cos th) dth over it is >= pi/N (see Lemma 4), it has length >= pi/(N(gamma_+-c_4)) in both cases, n large. (If I_al lies in psi > 1/5, the arc through th = 0 has length >= 2/5 and all others stay in psi > 1/5; symmetrically for psi < -1/5.) So the proof of Lemma 4 gives |A_{p-e_al}^T u|^2 >= ( p-e_al-1-N(gamma_+-c_4) )|u|^2, and as e_al <= 2 be n+2 and N gamma_+-p <= T_0 W_n+C, this is >= c N|u|^2 if be <= c_4/8 and n is large.

*Inner shells k < k_1.* Put P = p-e_al-1/2, r_al = r(cos al) and M^{(al)} = (1/N) A_{p-e_al}A_{p-e_al}^T, the matrix formed with the first p-e_al columns only, so |A_{p-e_al}^T u|^2 = N u^T M^{(al)} u. For w = eta, the entries of N M^{(al)} = A_{p-e_al}A_{p-e_al}^T are (D(th_i-th_l)+D(th_i+th_l))/2, D(t) = sin(Pt)/sin(t/2). In the window |psi| <= 1.1, so D(th_i+th_l) = O(1), and D(t)/2 = sin(Pt)/t + O(1). So for i, l in I_al

**(6.7)** (M^{(al)})_{il} = (1/N) sin(P(th_i-th_l))/(th_i-th_l) + O(1/N) if i != l, and (M^{(al)})_{ii} = P/N + O(1/N).

As #I_al <= C N R/m_al + 1 = o(N), the matrix of the O(1/N) terms has norm o(1). By (6.3), the asymptotics of r at 0 and uniform continuity of r, there are de_n -> 0 (depending on R, be) with |r(cos th)-r_al| <= de_n u_k^q whenever |th-al| <= R/m_al, for all inner k: for u_k below a small constant use r = gamma_+-kappa|x|^q(1+o(1)) and R/(m_ku_k) -> 0, otherwise uniform continuity and R/m_k -> 0. Since int r(cos th) dth between th_i and th_l is pi|i-l|/N, for a fixed i_0 in I_al we have th_i = vt_i + eps^_i, vt_i = th_{i_0} - pi(i-i_0)/(N r_al), with |eps^_i-eps^_l| <= C de_n u_k^q |th_i-th_l| and P|eps^_i| <= C n (R/m_k) de_n u_k^q <= C R de_n/be = o(1).
Replace th by vt in (6.7). In the denominators this changes the entries by at most C de_nu_k^q/|i-l|, with row sums <= C de_n u_k^q log(2+C_{R,be}u_k^{-q}) = o(1). In the numerators, sin(P(th_i-th_l)) is the imaginary part of e^{iPth_i}e^{-iPth_l}, and changing the unimodular factors by o(1) changes the matrix with entries e^{iPth_i}e^{-iPth_l} r_al/(pi(l-i)), i != l, by o(1) in norm, as Hilbert's matrix (1/(i-l))_{i != l} has norm <= pi. So up to o(1) in norm the matrix ((M^{(al)})_{il})_{i,l in I_al} is a section of the Toeplitz matrix r_al sin(pi m^(i-l))/(pi(i-l)) with diagonal r_al m^, m^ = P/(N r_al). Its symbol is r_al N_{m^} >= r_al floor(m^) (section 4). Finally m^ >= 1: N(gamma_+-r_al) >= c n u_k^q with c not depending on be, by (6.3), while e_al+1/2+(N gamma_+-p) <= 2 be nu_k^q + 3 + T_0 W_n + C, and W_n = o(n t_1^q). So m^ >= 1 for be small and n large, and the claim holds, with c_1 the smaller of (1/2) min_{|x| <= 0.95} r and the constant from the outer shell. Fix be now.

*Central window.* Here al = pi/2 and e_al = 2 ceil(1/t_1) <= n^{1/(q+1)}. Let P = p-e_al-1/2 and M^{(al)} = (1/N) A_{p-e_al}A_{p-e_al}^T with this e_al. Then (6.7) holds for i, l in I_al for the same reason, and its O(1/N) terms form a matrix of norm o(1), as #I_al <= C_R n t_1 = o(n). In I_al, |P-N r(cos th)| <= H_n := C_R n^{1/(q+1)} (log n)^{q+1}. As N int r(cos th)dth between th_i and th_l is an integer multiple of pi, |sin(P(th_i-th_l))| = |sin int (P-Nr(cos th))dth| <= min(1,H_n|th_i-th_l|). So the off-diagonal part S' of the main term in (6.7) has entries <= C min(1/|i-l|, H_n/N), and its squared Hilbert-Schmidt norm is <= C #I_al H_n/N <= C_R t_1H_n <= C_R (log n)^{q+2}. So S' has at most C_R(log n)^{q+2} eigenvalues < -gamma_+/4. For u supported in I_al and orthogonal to their eigenvectors, |A_{p-e_al}^T u|^2/N = u^T M^{(al)} u >= (P/N-gamma_+/4-o(1))|u|^2 >= (gamma_+/2)|u|^2. QED

By Selberg's majorant (as in Lemma 4, with integral 2(p-1)+1/Delta), |A_{p'}^Tu|^2 <= C_2N|u|^2 for all p' <= p, u in R^n, if w = eta. Write chi_al c = 1_{I_al}chi_al c + (rest). By (x-y)^2 >= x^2/2-y^2, Lemma 11 and Lemma 12,

C N Q(c) >= sum_al |A_{p-e_al}^T(chi_al c)|^2 >= sum_al ( (c_1/2) N|chi_al c|^2 - (C_2+c_1) N|1_{I_al^c}chi_al c|^2 ),

where the sum may run over all noncentral al, or, if 1_{I_al}chi_al c is orthogonal to the exceptional subspace for the central al, over all al. By (6.6) this gives, for noncentral al, with F(c) = sum_{|psi_i| > t_1} c_i^2,

C Q(c) >= (c_1c_2/2) F(c) - (C R^{-7}+o(1))|c|^2, and C Q(c) >= (c_1c_2/2 - C R^{-7}-o(1))|c|^2 on a subspace of codimension <= C_R(log n)^C.

Fix R large. So for n large, still for w = eta: M_n has at most (log n)^C eigenvalues below a constant, and there is c_3 > 0 with

**(6.8)** if |c| = 1 and Q(c) <= c_3, then sum_{|x_i| <= t_1} c_i^2 >= 1/2.

For general w, M_n >= c M_n^{(eta)} (end of the proof of Lemma 4). So (i) and (6.8) hold for w too, with other constants. **This proves (i).**

### 6.4 A precise interpolant: proof of (ii)

X denotes the set of nodes.

**Lemma 13.** Uniformly for real x outside X with |x| <= 1/4 and for nodes |x_i| <= 1/4,
log|om_n(x)| = n U^rho(x) + log min(1, n dist(x,X)) + o(log n), log|om_n'(x_i)| = n U^rho(x_i) + log n + o(log n).
*Proof.* Let x be outside X, so that om_n(x) != 0 and dist(x,X) > 0. Let I_i be the interval with end points R^{-1}(i/n), R^{-1}((i+1)/n) (open rule), or R^{-1}((i-1/2)/N), R^{-1}((i+1/2)/N), cut off at +-1 (closed rule). The N rho-mass of I_i is 1, except 1/2 for i = 0, n-1 under the closed rule, and x_i splits this mass into halves (for the closed rule, i != 0, n-1). As |n-N| <= 1 and log|x-x_0|, log|x-x_{n-1}| are O(1),
log|om_n(x)| - nU^rho(x) = sum_i int_{I_i} (log|x-x_i|-log|x-t|) N rho(t)dt + O(1).
The I_i not contained in [-1/2,1/2] contribute at most C sum|I_i| <= C. The others have length between c/n and C/n, and as rho is uniformly continuous there, int_{I_i}(t-x_i)N rho dt = o(1/n). If I_i is not one of the at most C cells nearest to x, Taylor's formula shows that its term is at most o(1/n)/|x-x_i| + C n^{-2}/|x-x_i|^2; these sum to o(log n). For the nearest cells int_{I_i}log|x-t|N rho dt = -log n+O(1), and log|x-x_i| = -log n+O(1) except possibly for the nearest node, where it is log dist(x,X). This is the first formula. For the second, let x_i be a node with |x_i| <= 1/4 and let x -> x_i through points outside X with |x| <= 1/4. For x close to x_i, dist(x,X) = |x-x_i| < 1/n, so the first formula reads log|om_n(x)/(x-x_i)| = n U^rho(x) + log n + o(log n), with an error bound that does not depend on x or i. The zeros of om_n are simple, so om_n(x)/(x-x_i) -> om_n'(x_i) != 0, and U^rho is continuous. So the second formula holds with the same error bound. QED

Let k = ceil( K_0 log n/t_2 ) with a constant K_0 >= 1 to be chosen, and for real x

D(x) = Ch_k( (1+t_2^2-2x^2)/(1-t_2^2) ) / Ch_k( (1+t_2^2)/(1-t_2^2) ), Ch_k the Chebyshev polynomial,

a polynomial of degree 2k. For t_2 <= |x| <= 1 the argument of the numerator is in [-1,1]; for |x| < t_2 the numerator is cosh(2k artanh sqrt((t_2^2-x^2)/(1-x^2))). So |D| <= 1 on [-1,1]; |D(x)| <= 2exp(-2k artanh t_2) <= 2n^{-2K_0} for t_2 <= |x| <= 1; and by (6.2), D(x) >= (1/2)exp(-Ck x^2/t_2) >= 1/4 for |x| <= t_1 and n large, as k t_1^2/t_2 <= C K_0 log n (t_1/t_2)^2 + o(1) -> 0.

Let p' = p-2k, m = p'-n, gamma' = p'/n and nu = h_{gamma'}-rho, so int n nu = m. For n large 2 <= 2k <= n^{1/(q+1)} <= W_n and m >= 1, and 0 < gamma_+n-p' = s+2k <= (T_0+1)W_n, so (6.4) holds for this p' with C' = T_0+1. Since Lambda' = -2 artanh a on (1,gamma_+), (6.4) gives

**(6.9)** 0 <= n Lambda(p'/n)-n Lambda(p/n) <= 4k artanh a(p'/n) <= C (log n)^{1/(q+1)} = o(log n).

*The density nu.* By (2.2), nu = eta(gamma_+-r) - int_{gamma'}^{gamma_+} om_{Sigma_{a(s)}}ds, so nu <= C|x|^q eta by (6.3). For |x| >= 2a(gamma') the integral is <= C(gamma_+-gamma')eta <= C n^{-q/(q+1)}(log n)^{q/(q+1)} eta. So by (6.3), nu >= c|x|^q eta for |x| >= t_1, n large. **(6.10)**

*Two zero systems.* Cut [-1,1] into consecutive intervals J_1,...,J_m of n nu-mass 1 and let y_j in J_j be the centre of mass: int_{J_j}(t-y_j)n nu dt = 0. Call j near if J_j meets [-2t_2,2t_2]. By (6.10) the near J_j lie in [-3t_2,3t_2] for n large, and their number is k_n <= C n t_2^{q+1}+2 <= C(log n)^{2q+2}. Let de = n^{-1/(q+1)}(log n)^{-4q-8}. On [-4t_2,4t_2], n nu <= Cn^{1/(q+1)}(log n)^{2q}, so an interval there of length l* = n^{-1/(q+1)}(log n)^{-2q-1} has n nu-mass < 1 and contains at most 3 of the y_j. Let y_j^1 = y_j for all j, y_j^2 = y_j for j not near, and for near j choose y_j^2 with |y_j^2-y_j| <= 8 de(k_n+1) <= l*/2 and |y_j^2-y_l| >= 2de for all near l; this is possible, as the points excluded have measure <= 4de k_n. So every real x with |x| <= t_1 has distance >= de from all points of at least one of Y^1 = {y_j^1}, Y^2 = {y_j^2} (points that are not near have modulus >= 2t_2). Put r^b(x) = prod_j(x-y_j^b), b = 1,2.

**Lemma 14.** For |x| <= t_2, log|r^b(x)| <= nU^nu(x)+o(log n), and if dist(x,Y^b) >= de, also log|r^b(x)| >= nU^nu(x)-o(log n).
*Proof.* log|r^b(x)|-nU^nu(x) = sum_j int_{J_j}(log|x-y_j^b|-log|x-t|)n nu dt.
*j not near.* If J_j is contained in [-1/2,1/2], let d_j >= 2t_2 be the distance of J_j to 0. By (6.10), |J_j| <= C/(n d_j^q) <= d_j/10. As y_j is the centre of mass, Taylor's formula bounds the term by C(|J_j|/d_j)^2 <= C(n d_j^{q+1})^{-2}. At most C n d^{q+1} of these j have d_j in [d,2d], so summing over dyadic d >= t_2 gives <= C. The other j which are not near contribute at most C sum|J_j| <= C, as they have distance >= 1/4 from x.
*j near.* Let f(t) = max(log|x-t|,log de). f increases and decreases once each on [-4t_2,4t_2] and lies there between log de and log(5t_2), so its total variation there is <= C loglog n (n large). The J_j are disjoint, and every point lies in at most C of the intervals between y_j and y_j^2, as these have length <= l*/2. So sum_{near}|int_{J_j}(f(y_j^b)-f(t))n nu dt| <= C loglog n. Moreover 0 <= int (f-log|x-t|)n nu dt <= C de sup_{[-4t_2,4t_2]} n nu <= 1, and log|x-y_j^b| <= f(y_j^b) with equality if |x-y_j^b| >= de. QED

Let G^b = om_n r^b, of degree p', and L = L_{gamma'} = U^rho+U^nu, l = l_{gamma'}. By Lemmas 13 and 14, for |x| <= t_2,

|G^b(x)| <= min(1,n dist(x,X)) e^{n l+o(log n)}, and |(G^b)'(x_i)| >= n e^{nL(x_i)-o(log n)} >= n e^{n l-n Lambda(gamma')/2-o(log n)} **(6.11)**

for every node with |x_i| <= t_1 and dist(x_i,Y^b) >= de. (Lemma 13 gives the first bound for x outside X; for x in X both sides are 0, as om_n(x) = 0.) By Lemma 2 (the Y^b satisfy its hypothesis for nu), |G^b| <= Cn^C e^{n l} on [-1,1].

**Lemma 15.** Let y in R^n be supported on nodes with |x_i| <= t_1, dist(x_i,Y^b) >= de. There is q_y in P_{p-1} with q_y(x_i) = y_i for all i and ||q_y||_w^2 <= n^{o(1)} exp(n Lambda(p/n)) |y|^2/N.
*Proof.* Let Y_0 be the set of indices i with y_i != 0. For i in Y_0, |x_i| <= t_1 and dist(x_i,Y^b) >= de, so D(x_i) >= 1/4, and (G^b)'(x_i) != 0 by (6.11); put z_i = y_i/(D(x_i)(G^b)'(x_i)). For all other i put z_i = 0, without any division; there (G^b)'(x_i) may be 0. Let q_y(x) = D(x) sum_{i in Y_0} z_i G^b(x)/(x-x_i). As G^b vanishes at all nodes, each G^b(x)/(x-x_i) is a polynomial of degree p'-1 with the value (G^b)'(x_i) at x_i and 0 at all other nodes. So q_y has degree <= 2k+p'-1 = p-1, q_y(x_i) = y_i for i in Y_0, and q_y(x_i) = 0 = y_i for all other i. In the sums below only indices in Y_0 contribute. |z|^2 <= n^{-2+o(1)}e^{-2nl+n Lambda(gamma')}|y|^2 by (6.11).
*|x| <= t_2.* Here w <= C. Let x be outside the finite set X, which does not matter for the integral below, and let x_l be the node nearest to x. For i != l, |x_l-x_i| <= 2|x-x_i| and |1/(x-x_i)-1/(x_l-x_i)| <= (C/n)|x_l-x_i|^{-2}, so
min(1,n dist(x,X)) |sum_i z_i/(x-x_i)| <= n|z_l| + |sum_{i != l}z_i/(x_l-x_i)| + (C/n)sum_{i != l}|z_i|(x_l-x_i)^{-2}.
Nodes in [-1/2,1/2] are separated by c/n. By the inequality of Montgomery and Vaughan (J. London Math. Soc. (2) 8 (1974)) the matrix (1/(x_l-x_i))_{i != l} has norm <= Cn, and by Schur's test the last matrix has norm <= Cn. Integrating over x (cells of length <= C/n) we get int_{|x| <= t_2}q_y^2w <= n^{o(1)}e^{2nl} n|z|^2 <= n^{-1+o(1)}e^{n Lambda(gamma')}|y|^2.
*|x| >= t_2.* Here |x-x_i| >= t_2-t_1 >= t_2/2 for every i in Y_0 (n large), and |D| <= 2n^{-2K_0}, so |q_y| <= Cn^{C-2K_0}e^{nl}|z|, with C not depending on K_0. Choose K_0 so large that this part is smaller than the first. With (6.9) the lemma follows. QED

*Proof of (ii).* Let |c| = 1, c^TM_nc = lambda_min. If lambda_min > c_3 we are done, as Lambda >= 0. Otherwise by (6.8) and the choice of Y^1, Y^2 there are b and a set of nodes as in Lemma 15 such that y, the restriction of c to this set (0 elsewhere), has |y|^2 >= 1/4. By Lemma 15,
|y|^2 = sum_i c_iq_y(x_i) <= |A^Tc| ||q_y||_w <= (N lambda_min)^{1/2} ( n^{o(1)}e^{n Lambda(p/n)}|y|^2/N )^{1/2}.
So lambda_min >= n^{-o(1)}e^{-n Lambda(p/n)}. QED

### 6.5 Proof of (iii)

Let W_n/T_0 <= s <= T_0W_n, gamma = p/n, a = a(gamma), so a lies between two constant multiples of n^{-1/(q+1)}(log n)^{1/(q+1)}. Write L = L_gamma, l = l_gamma, nu = h_gamma-rho (supported in Sigma_a, of mass (p-n)/n). Let x_i be a node with |x_i| <= 1/s; so |x_i| <= a/2 for n large, and by (6.1)

**(6.12)** n(l-L(x_i)) >= n(l-L(0)) - Cs|x_i| >= n Lambda(p/n)/2 - C.

Let u(z) = (z-x_i)Q_i(z) = om_n(z)q(z), deg q <= p-n. The function Phi = log|q|-nU^nu is subharmonic in Om = (C with infinity) \ Sigma_a and bounded above, and upper semicontinuous up to Sigma_a. Let vp be the density on Sigma_a of the harmonic measure of Om at x_i. Then Phi(x_i) <= int Phi vp dx. As u'(x_i) = Q_i(x_i) = 1, q(x_i) = 1/om_n'(x_i), and Lemma 13 gives Phi(x_i) = -log n-nL(x_i)+o(log n). On Sigma_a, U^nu = l-U^rho. So

**(6.13)** n(l-L(x_i)) <= log n + int ( log|x-x_i| + log|Q_i(x)| ) vp dx + int ( nU^rho-log|om_n| ) vp dx + o(log n).

*Bound for vp.* The domain Om lies in the complement of [a,1], whose harmonic measure at x_0 < a has the density (1/pi)((a-x_0)(1-x_0))^{1/2}/( (x-x_0)((x-a)(1-x))^{1/2} ) (transplant the density 1/(pi((x-a)(1-x))^{1/2}) for the point infinity by a Moebius map). By monotonicity of harmonic measure, and symmetrically on [-1,-a], for a < |x| < 1

vp(x) <= bb(x) := C a^{1/2} |x|^{-1} ((|x|-a)(1-|x|))^{-1/2}.

*First term.* |x-x_i| <= 2|x|, and substituting |x| = a t, int log(|x|/a) bb dx <= C. So int log|x-x_i|vp dx <= log a+C.
*Second term.* By Jensen's inequality for the probability measure vp dx,
2 int log|Q_i|vp dx = int log(|Q_i|^2w/vp)vp dx + int log(vp/w)vp dx <= log||Q_i||_w^2 + int log(bb/w)vp dx.
log(bb/w) <= -log a + C + log^+( a/(|x|-a) ) + C log(2/(1-|x|)), and the last two functions have bounded integrals against bb. So 2 int log|Q_i|vp dx <= log||Q_i||_w^2-log a+C.
*Third term.* The finite set X has measure 0, so we need only x outside X. On |x| <= 1/4, Lemma 13 bounds nU^rho-log|om_n| by xi_n(x)+o(log n), xi_n = log^+(1/(n dist(x,X))). Over a cell between neighbouring midpoints of nodes, int xi_n <= C/n and int xi_n^3 <= C/n; where |x| >= a+1/n, bb varies by at most a constant factor on a cell, so this part of int xi_n bb is <= C int bb <= C; and on a <= |x| <= a+1/n Hoelder's inequality with exponents 3, 3/2 gives <= C n^{-1/3} a^{-1/2} n^{-1/6} -> 0. On |x| > 1/4, Lemma 2 (applied after removing the nearest node) gives nU^rho-log|om_n| <= C log n + log^+(n^{-4}/dist(x,X)), and bb <= C a^{1/2}(1-|x|)^{-1/2}, so this part is <= C a^{1/2} log n -> 0.

Inserting this in (6.13), n(l-L(x_i)) <= log n+(1/2)log a+(1/2)log||Q_i||_w^2+o(log n), and with (6.12)

||Q_i||_w^2 >= n^{-2-o(1)} a^{-1} e^{n Lambda(p/n)}.

There are >= cn/s nodes with |x_i| <= 1/s. So V >= sum over them of ||Q_i||_w^2 >= n^{-1-o(1)}e^{n Lambda(p/n)}/(s a), and s a <= C log n. This is (iii). QED

### 6.6 Proof of (b)

By the closing exponent in part (3) and the definition of C_*: if p_n <= gamma_+n and (gamma_+n-p_n)/W_n -> T in [0,infinity), then

**(6.14)** n Lambda(p_n/n)/log n -> (T/C_*)^{1+1/q},

since (2q/(q+1))(kappa m_q)^{-1/q} = C_*^{-(1+1/q)} and n (W_n/n)^{1+1/q} = log n.

*Lower bound by V_+.* Let p_n/n -> gamma_+. For x != 0, gamma_+/r(x) > 1, so by Lemma 5(i) and Fatou's lemma, as in the proof of (4), liminf V(n,p_n) >= V_+.

*Upper bound.* Let 0 <= gamma_+n-p_n <= T_0W_n. Let Pi_n be the spectral projection of M_n for eigenvalues < mu_0. Then
V(n,p_n) = (1/N)tr M_n^{-1} <= (1/N) sum_i ((1-Pi_n)M_n^{-1})_{ii} + (1/N) n^{eps_n}/lambda_min.
The summands in the first term are <= 1/mu_0, and by Lemma 5(ii) and bounded convergence (as in the proof of (4)) this term has limsup <= V_+. By Proposition 9(ii),

**(6.15)** V(n,p_n) <= V_+ + o(1) + n^{-1+o(1)} exp(n Lambda(p_n/n)).

*T < C_*.* If p_n <= gamma_+n and gamma_+n-p_n <= T_0W_n for all n, (6.14) along subsequences and (6.15) give limsup V <= V_+ as soon as limsup (gamma_+n-p_n)/W_n < C_*. For p_n > gamma_+n use that AA^T increases with p for fixed n, so V(n,p) is nonincreasing in p >= n and V(n,p_n) <= V(n,floor(gamma_+n)). With the lower bound, V(n,p_n) -> V_+.
*C_* <= T < infinity.* By (6.15) and (6.14), limsup log V/log n <= (T/C_*)^{1+1/q}-1; by Proposition 9(iii) and (6.14), liminf log V/log n >= the same number.
*T = infinity.* As Lambda is positive and continuous on [1,gamma_+) and by its closing exponent, Lambda(gamma) >= c(gamma_+-gamma)^{1+1/q} on [1,gamma_+]. So n Lambda(p_n/n)/log n -> infinity, and (a) gives the claim.
For rho = 1/2: r(x) = (pi/2)(1-x^2)^{1/2}, so gamma_+ = pi/2, q = 2, kappa = pi/4, m_2 = 1/2 and C_* = (3/4)^{2/3}(pi/8)^{1/3} = (9 pi/128)^{1/3}. QED

*Equispaced nodes, all p on one side of the line.* Let rho = 1/2 under the closed rule, let T be a fixed real number and P_n = floor(pi n/2 - T W_n). As W_n = o(n) and pi/2 > 1, P_n >= n for n large, P_n/n -> pi/2 and (pi n/2 - P_n)/W_n -> T. So by (b), V(n,P_n) tends to infinity if T > C_*, and to V_+ < 1 if T < C_*. Since V(n,p) is nonincreasing in p >= n, for n large V(n,p) >= V(n,P_n) for all integers p with n <= p <= pi n/2 - T W_n, and V(n,p) <= V(n,P_n) for all integers p >= pi n/2 - T W_n. Hence, if T > C_*, V(n,p_n) -> infinity for all integers p_n with n <= p_n <= pi n/2 - T W_n (n large); if T < C_* and b is a fixed number in (V_+,1), then V(n,p_n) <= b for n large whenever p_n >= pi n/2 - T W_n. In the first statement p_n >= n cannot be left out: for p = 1 the matrix A is the column with all entries phi_0 = 1, as int w = 1, so V(n,1) = 1/n. For T = 0 the ratio P_n/n lies strictly between 0 and pi/2 for every n, and V(n,P_n) -> V_+ < 1; so the growth in part (1), which is for p = floor(gamma n) with gamma fixed, does not follow from 0 < p/n < pi/2 alone when p/n varies with n.
