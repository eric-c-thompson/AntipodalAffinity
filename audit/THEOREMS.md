# Manuscript correspondence

The quoted statements and page numbers below document the original preprint. For the revised paper, see [four supplemental checks](audit/ManuscriptChecks.lean). Theorem 3.1 now explicitly assigns the two equal masses to the symmetrized law. When both the radius and the norm of q equal one, the original law is a point mass.

Numbers use the shared section counter in the corrected source. Pages refer to the supplied PDF. The namespace is `AntipodalAffinity`. The expandable inventory below gives the hypotheses, conclusions and dependencies. See [Verification](AntipodalAffinity/Verification.lean) for the axiom checks.

| Result | Title | Declaration | Module | Status | Qualification |
|---|---|---|---|---|---|
| Lemma 2.1 | Feasibility of a spherical first–second moment pair | `feasible` | [Deficit](AntipodalAffinity/Deficit.lean) | VERIFIED | Both matrix tests, both implications and a finite representative. See `pinv_spec` in [Basic](AntipodalAffinity/Basic.lean) for the singular case. |
| Theorem 3.1 | Exact deficit and extremal geometry | `exactDeficit`, `upper`, `equality_iff`, `section_support`, `zero_drift`, `boundary`, `degenerate`, `degenerate_mass`, `odd_version` | [Deficit](AntipodalAffinity/Deficit.lean), [Invisibility](AntipodalAffinity/Invisibility.lean) | VERIFIED | Exact deficit, sign, equality, both sections and their degenerate masses, zero drift and boundary. The bias has an odd representative. |
| Theorem 4.1 | Exact range at prescribed spherical moments | `momentRange`, `rank_one`, `upper_atom`, `lower_atom` | [MomentRange](AntipodalAffinity/MomentRange.lean) | VERIFIED BY EQUIVALENT FORMULATION | `feasible` supplies a representative P for every feasible pair. The set `Fiber` imposes both moment equalities. Includes atomic endpoints in both ranks. |
| Corollary 4.3 | Refinement of the drift-only envelope | `driftEnvelope` | [Deficit](AntipodalAffinity/Deficit.lean) | VERIFIED | Includes the rank restriction when the drift is nonzero. |
| Theorem 5.1 | Exact mean-square stability | `stability`, `concentration`, `tv_bound` | [Stability](AntipodalAffinity/Stability.lean) | VERIFIED | Both estimates with the stated factor. The TV bound applies in particular at zero drift. |
| Proposition 5.2 | No total-variation stability at fixed moments | `tvInstability` | [Stability](AntipodalAffinity/Stability.lean) | VERIFIED | Fixed moments on S². TV distance one from every maximizer at every index. |
| Proposition 5.3 | Weak stability on a fixed moment fiber | `weakStability` | [Weak](AntipodalAffinity/Weak.lean) | VERIFIED BY EQUIVALENT FORMULATION | The fiber is indexed by a representative as in 4.1. Weak cluster points, compact maximizers and the neighborhood conclusion. |
| Theorem 6.1 | Exact finite-order invisibility | `finite_invisibility`, `smooth_zero`, `smooth_positive`, `smooth_ranges`, `chi_positive`, `chi_unit` | [Invisibility](AntipodalAffinity/Invisibility.lean) | VERIFIED | Finite rule, singularity and exact mixtures. Smooth witnesses have ambient smooth extensions. Exclusion of zero holds for all strictly positive continuous densities. |
| Theorem 7.1 | Regularity-controlled recovery without a density floor | `recovery`, `pointwise`, `pointwise_sharp`, `recoveryL2`, `spectral_gaps`, `modes_dense`, `Sobolev.mode_pair` | [Recovery](AntipodalAffinity/Recovery.lean), [Harmonics](AntipodalAffinity/Harmonics.lean) | VERIFIED | All three bounds, the conditional floor bound and sharp pointwise constant. Approximation by the modes, the eigenvalue test and both spectral estimates are proved. |
| Theorem 7.2 | Sharp small-energy coefficient and recovery order | `trial_witness`, `D_lower`, `D_upper`, `recovery_order`, `D_remainder`, `smallEnergy`, `no_global_bound` | [SmallEnergy](AntipodalAffinity/SmallEnergy.lean) | VERIFIED | The order, sharp coefficient, stated threshold and failure of the global bound are all checked. The absolute remainder constant 512 follows from a polynomial cutoff and a weighted spectral inequality. |
| Consequence 8 | Factor-of-three near-rest restriction | `binary_eq`, `binary_expansion`, `near_inverse`, `nearRest` | [NearRest](AntipodalAffinity/NearRest.lean) | VERIFIED | Includes the score expansion and the binary affinity calculation. Limits use the right-hand filter at zero. |
| Lemma 9.1 | An exact Legendre integral | `legendreIntegral` | [Legendre](AntipodalAffinity/Legendre.lean) | VERIFIED | The initial values and `bonnet` fix Pₙ. Exact integral and bounded logarithmic remainder along the even degrees. |
| Theorem 9.2 | Explicit sector bounds for exact antipodal separation | `sep_nonempty`, `separationLower`, `nextOdd_spec`, `nextEven_spec`, `sector_formula`, `sector_sobolev`, `sector_integrals`, `sector_energy`, `sector_witness`, `sector_asymptotic`, `sectorBounds` | [Separation](AntipodalAffinity/Separation.lean), [Recovery](AntipodalAffinity/Recovery.lean), [SectorBounds](AntipodalAffinity/SectorBounds.lean) | VERIFIED | Includes the exact finite-degree bounds and the limiting coefficient. The explicit sector witness is checked at every order. Piecewise integration establishes its weak gradient. Frequency cancellation gives all polynomial moments. |
| Lemma 9.4 | Antipodal separation of Gauss–Radau latitudes | `radauGap`, `RightRadau.root`, `radau_separation` | [Quadrature](AntipodalAffinity/Quadrature.lean) | VERIFIED | For an arbitrary positive exact right-endpoint rule, `RightRadau.root` gives the defining zeros. The inequality holds for every pair of indices. |
| Lemma 9.5 | Local mass of an exact positive cubature | `capMass` | [Quadrature](AntipodalAffinity/Quadrature.lean) | VERIFIED | The bound holds for all positive representing measures, with C_b = 4(1+b)². |
| Theorem 9.6 | Sharp quadratic growth order of separation energy | `quadraticLower`, `quadraticEnergy`, `separation_order` | [Separation](AntipodalAffinity/Separation.lean), [Quadratic](AntipodalAffinity/Quadratic.lean) | VERIFIED | All N including zero. The smooth construction uses a periodic weight from the equiangular alternative. The pointwise gradient estimate uses the classical tangential gradient. The gap holds on both closed supports. |

The PDF and source agree on the statements. There is no appendix. Remarks 3.2–3.3, 4.2, 6.2 and 9.7, Examples 4.4 and 9.3, and open problems 10.1–10.2 are outside the numbered count. Two additional paragraphs on pp. 18–19 are tracked at the end.

## Reading the Lean statements

* An endomorphism of Euclidean space is the matrix in orthonormal coordinates. The second moment acts by averaging x ↦ ⟨v,x⟩x. Symmetry and quadratic forms define PSD, including the augmented form on (a,v). Trace is the sum of diagonal entries. Rank is the dimension of the range. The pseudoinverse selects the solution orthogonal to the kernel after projection onto the range, the minimum-norm least-squares definition.
* The variables for 4.1 and 5.3 range over arbitrary probability representatives. Existence of one is exactly the left side of each equivalence in `feasible`. Substituting the two equalities in `Represents` recovers any prescribed feasible pair. Conversely, each such P is itself a witness. The lemma `range_support` puts almost every unit vector in the range, so rank zero is impossible. The weak topology is Mathlib’s topology on `ProbabilityMeasure`.
* Support on a closed set means full mass there. The symmetrized measure has both antipodes in the degenerate case. At s=1 the original measure can have just one. The L² norm is the square root of the integral of the square.
* `polys` is the real span of all coordinate monomials whose exponent sum is ≤ N. `uni` is its single-variable counterpart. All area integrals use normalized `volume.toSphere`. The smooth witnesses are restrictions of globally smooth functions on ℝ³. The necessity arguments use continuity alone, so also apply to the intrinsic smooth class.
* For 9.4, `RightRadau k` specifies k distinct nodes in [−1,1], endpoint 1 and positive weights integrating every polynomial through degree 2k−2. Any enumerating order is allowed. A finite minimum ≥ a/k is the conjunction of these inequalities for all i,j. For 9.5 `angular` is arccos of the unit-vector inner product.

* `Sobolev p g` is the weak tangential derivative definition of H¹. Test fields φ(x)(v−⟨v,x⟩x) for the three basis vectors span all C¹ tangential test fields by taking the components as φ. A C¹ scalar on the sphere extends by radial projection near the sphere with a smooth cutoff away from the origin. The divergence of this field is the tangential derivative of φ along the projected v minus 2φ⟨v,x⟩. `surface_ibp` proves the integration formula and `sobolev_of_extension` checks compatibility with the classical derivative. `energy g` is the integral of its squared norm. The sets defining D and the separation energy quantify over pairs (p,g) satisfying this weak definition.

* In Section 8, `near_inverse` identifies the ordinary inverse near the isotropic limit. Parameter families need only satisfy the hypotheses eventually as b decreases to zero. Values outside this neighborhood do not affect the conclusion.
* In 9.2, `sector_formula` uses colatitude and azimuth, including the poles. The cost is the energy of the explicit competitor. The infimum need not equal this cost. In 9.6, axisymmetry is expressed by p(x) = f(⟨a,x⟩). The gradient in `latGrad` is the tangential projection of the ambient derivative. Pointwise bounds on the whole sphere imply both uniform norm estimates. The support distance bound is quantified over every pair in the two topological supports.

## Source inventory

<details>
<summary>Notation, dependencies, the 15 numbered LaTeX statements and the mathematical excerpt from Section 8</summary>

### Conventions

Sections 2–5 use Borel probabilities on the unit sphere in real dimension d ≥ 2, R(n) = −n, β = E n, M = E nnᵀ, q = M⁺β, s = √(βᵀq), c* = √(1−s²). Affinity χ is the integral of the geometric mean of the densities of P and its reversal against S = (P+Pᴿ)/2. Those densities are 1±h and g = √(1−h²). TV is half the L¹ distance.

From §6 the sphere is S² and U is normalized area. Matching means equality of integrals of every restricted real polynomial of total degree ≤ N, N a nonnegative integer. In §§7 and 9, p ≥ 0 belongs to H¹ and integrates to one. J is the U-integral of the squared tangential gradient. ℓ* is the next odd degree, λ* = ℓ*(ℓ*+1), λ₀ = (N+1)(N+2), C₀ = (1+√2)/2. E_sep is the infimum of J over matching densities with χ = 0. Hₙ is the nth harmonic number. Distances in §9 are geodesic.

### 2.1 · Setting, notation, and feasible moments · p. 2

Dependencies include PSD block criterion and finite chord mixtures.

~~~tex
A pair $(\beta,M)$ is represented by a probability measure on $\sphere^{d-1}$ if and only if
\begin{equation}\label{eq:feasible}
M\succeq0,\quad \Tr M=1,\quad \beta\in\ran M,\quad
s^2=\beta^{\mathsf T}M^+\beta\le1.
\end{equation}
Equivalently, $M\succeq0$, $\Tr M=1$, and the augmented moment matrix
$Y=\begin{psmallmatrix}1&\beta^{\mathsf T}\\\beta&M\end{psmallmatrix}$ is positive semidefinite. Every feasible pair has a finitely atomic representing measure.
~~~

### 3.1 · An exact deficit identity and the upper extremizers · p. 3

Dependencies include 2.1 necessity, symmetrization and Radon–Nikodym derivatives.

~~~tex
For any feasible $P$, let $q=M^+\beta$ and $s,c_*$ be as in \eqref{eq:s}. Then
\begin{align}\label{eq:deficit}
\Delta(P)&:=1-s^2-\chi(P)^2\\
&=\E_S\!\big[(h-q\cdot n)^2\big]+\Var_S\!\left(\sqrt{1-h^2}\right)\ge0.\notag
\end{align}
Consequently,
\begin{equation}\label{eq:upper}
\chi(P)\le\sqrt{1-\beta^{\mathsf T}M^+\beta}.
\end{equation}
Equality holds if and only if $h=q\cdot n$ and $|q\cdot n|=s$, $S$-almost everywhere. In particular, for $s>0$ all upper extremizers have their symmetrized measures supported on the two spherical sections $q\cdot n=\pm s$; for $s=0$, equality is equivalent to $P=P^R$. If $s=|q|>0$, each spherical section degenerates to one point, giving a two-point antipodal support.
~~~

### 4.1 · Complete affinity range on every moment fiber · p. 4

Dependencies include 2.1, 3.1, rank, finite convex combinations and continuity.

~~~tex
Fix $d\ge2$ and a feasible pair $(\beta,M)$. Let $r=\rank M$, $s^2=\beta^{\mathsf T}M^+\beta$, and $c_*=\sqrt{1-s^2}$. Then
\begin{equation}\label{eq:range}
\boxed{\left\{\chi(P):\int n\,dP=\beta,\ \int nn^{\mathsf T}\,dP=M\right\}
=\begin{cases}
\{c_*\},&r=1,\\[3pt]
[0,c_*],&r\ge2.
\end{cases}}
\end{equation}
Both endpoints are attained by finitely atomic measures. The statement includes singular $M$, zero drift, and $s=1$.
~~~

### 4.3 · Complete affinity range on every moment fiber · p. 6

Dependencies include 3.1, trace one and equality in the moment bound.

~~~tex
For every feasible pair,
\begin{equation}\label{eq:lorentz}
\chi(P)\le\sqrt{1-\beta^{\mathsf T}M^+\beta}\le\sqrt{1-|\beta|^2}.
\end{equation}
If $\beta\ne0$, equality in the second inequality requires $\rank M=1$.
~~~

### 5.1 · Stability of upper extremizers and its limitation · p. 7

Dependencies include 3.1, quadratic inequality and Markov.

~~~tex
Retain the notation of Theorem~\ref{thm:deficit}. Then
\begin{equation}\label{eq:stability}
\boxed{\E_S\left[(h-q\cdot n)^2+(g-c_*)^2\right]=2c_*(c_*-\chi(P)).}
\end{equation}
If $0<s<1$, then
\begin{equation}\label{eq:sectionconcentrate}
\big\|\,|q\cdot n|-s\big\|_{L^2(S)}
\le\sqrt{1+\left(\frac{1+c_*}{s}\right)^2}\,
\sqrt{2c_*(c_*-\chi(P))}.
\end{equation}
In particular, for any $\eta>0$,
\begin{equation}
S\left\{n:\big||q\cdot n|-s\big|>\eta\right\}
\le\frac{2c_*(c_*-\chi(P))}{\eta^2}
\left[1+\left(\frac{1+c_*}{s}\right)^2\right].
\end{equation}
If $s=0$, $\Tv(P,P^R)\le\sqrt{1-\chi(P)^2}$, using the convention $\Tv(P,Q)=\tfrac12\int|dP-dQ|$.
~~~

### 5.2 · Stability of upper extremizers and its limitation · p. 7

Dependencies include 3.1 and displaced latitudes with fixed moments.

~~~tex
There are feasible pairs $(\beta,M)$ with $0<s<1$ and sequences $P_j$ in the same moment fiber such that $\chi(P_j)\to c_*$, while the total-variation distance from $P_j$ to every upper extremizer on that fiber equals one.
~~~

### 5.3 · Stability of upper extremizers and its limitation · p. 8

Dependencies include 3.1, weak compactness and upper semicontinuity.

~~~tex
Fix feasible $(\beta,M)$ and let $P_j$ lie in its moment fiber. If
$\chi(P_j)\to c_*$, then every weak limit point of $(P_j)$ is an upper
extremizer. Consequently, for any weak-neighborhood $\mathcal U$ of
the compact extremizer set there exists $\delta>0$ such that
$c_*-\chi(P)<\delta$ on the fiber implies $P\in\mathcal U$.
~~~

### 6.1 · Arbitrary finite-moment blindness on the sphere · p. 8

Dependencies include positive cubature, exact smoothing, singular mixtures and continuity.

~~~tex
For every integer $N\ge0$, there exists a finitely supported probability measure $A_N$ on $\sphere^2$ such that
\begin{equation}\label{eq:exactmom}
\int f\,dA_N=\int f\,dU\quad\text{for every }f\in\PP_N,
\end{equation}
but $A_N$ and $A_N^R$ are mutually singular, so $\chi(A_N)=0$. In fact, the measures $(1-t)A_N+tU$, $0\le t\le1$, all satisfy \eqref{eq:exactmom} and have affinities exactly $t$.

There also exist $C^\infty$ nonnegative densities relative to $U$ satisfying \eqref{eq:exactmom} and having affinity zero. Among strictly positive $C^\infty$ densities with these moments, the full attainable affinity range is $(0,1]$.
~~~

### 7.1 · Quantitative recovery under angular regularity · p. 10

Dependencies include harmonic spectral gaps, parity and pointwise sharpness.

~~~tex
For every density satisfying \eqref{eq:J}--\eqref{eq:Nmatch},
\begin{equation}\label{eq:regularity}
\boxed{1-\chi(P)\le\min\left\{1,\sqrt{\frac{J(p)}{\lambda_*}},
C_0\frac{J(p)}{\lambda_0}\right\}.}
\end{equation}
If $p\ge\kappa>0$ almost everywhere, one also has
\begin{equation}\label{eq:floor}
1-\chi(P)\le\frac{J(p)}{2\kappa\lambda_*}.
\end{equation}
The constant $C_0$ is sharp in the pointwise estimate used below; it is not asserted to be optimal for the constrained spherical problem.
~~~

### 7.2 · Quantitative recovery under angular regularity · p. 11

Dependencies include 7.1, cubic remainder, weighted spectral estimates, polynomial projection and odd harmonics.

~~~tex
For $N\ge0$, define
\begin{equation}\label{eq:DN}
\begin{aligned}
D_N(E)=\sup\big\{&1-\chi(p):p\ge0,\ \int p\,dU=1,\ p\in H^1,\\
&\text{moments through degree }N\text{ match }U,\ J(p)\le E\big\}.
\end{aligned}
\end{equation}
Then
\begin{equation}\label{eq:localsharp}
\boxed{D_N(E)=\frac{E}{2\lambda_*}+O(E^{3/2})\quad(E\downarrow0).}
\end{equation}
For each fixed $E>0$, as $N\to\infty$,
\begin{equation}\label{eq:Norder}
\boxed{D_N(E)=\Theta_E(N^{-2}).}
\end{equation}
The implicit constant in the upper remainder is absolute (independent of $N$).
More precisely, there is an absolute $C_1>0$ such that for every $N$ and $E\ge0$,
\begin{equation}\label{eq:two-sided}
 D_N(E)\le\frac{E}{2\lambda_*}+C_1E^{3/2},
\end{equation}
while $D_N(E)\ge E/(2\lambda_*)$ whenever
$0\le E\le\lambda_* /(2\ell_*+1)$.
The leading coefficient in \eqref{eq:localsharp} is optimal, but
$J/(2\lambda_*)$ is not a global affinity-loss upper bound.
~~~

### 8 · NDK readouts and the factor-of-three near-rest restriction · p. 12

Dependencies include the directional moment bound, the isotropic limit and the binary expansion. The excerpt omits the physical interpretation.

~~~tex
In a binary antipodal sector with weights $(1\pm b)/2$, the reversal affinity is $\chi_{\mathrm{bin}}(b)=\sqrt{1-b^2}$. This identity is purely statistical. The complete-sphere affinity $\chi(P)$ and the binary affinity must not be conflated.

As a simple application, let a family $P_b$ satisfy $|\beta_b|=b$ and $M_b\to I/3$ as $b\downarrow0$. Then $\beta_b^{\mathsf T}M_b^{-1}\beta_b=3b^2+o(b^2)$, giving
\begin{equation}\label{eq:factor3}
\chi(P_b)\le1-\frac32 b^2+o(b^2),
\qquad \chi_{\mathrm{bin}}(b)=1-\frac12b^2+O(b^4).
\end{equation}
~~~

### 9.1 · The energy cost of exact antipodal separation · p. 13

Dependencies include Legendre orthogonality, derivative identity and harmonic sum asymptotic.

~~~tex
For every positive even integer $n$, with $P_n$ the Legendre polynomial,
\begin{equation}\label{eq:In}
 I_n:=\int_{-1}^1\frac{[1-P_n(z)]^2}{1-z^2}\,dz
 =2H_n=2\log n+O(1).
\end{equation}
~~~

### 9.2 · The energy cost of exact antipodal separation · p. 14

Dependencies include 7.1 odd gap, Sobolev chain rule, 9.1, the explicit sector density and exact energy.

~~~tex
Let $\ell_*$ be the smallest odd integer strictly greater than $N$,
and let $n_*$ be the smallest even integer strictly greater than $N$.
Then
\begin{equation}\label{eq:sep-bound}
\boxed{
2\ell_*(\ell_*+1)\ \le\ E_N^{\mathrm{sep}}
\ \le\ \frac{\pi^2}{8}\left[
\frac{2n_*(n_*+1)}{2n_*+1}+2\ell_*^2H_{n_*}\right].
}
\end{equation}
In particular,
\begin{equation}\label{eq:sep-asympt}
2\ell_*(\ell_*+1)\le E_N^{\mathrm{sep}}
\le \left(\frac{\pi^2}{4}+o(1)\right)N^2\log N
\qquad(N\to\infty).
\end{equation}
The upper bound is realized by an explicit nonnegative $H^1$ density
with moments exactly matching $U$ through degree $N$.
~~~

### 9.4 · The energy cost of exact antipodal separation · p. 16

Dependencies include Radau characterization, Legendre identities and angle estimate.

~~~tex
Let $k\ge2$ and let $z_1,\ldots,z_k$ be the nodes of the
$k$-point right-endpoint Legendre--Gauss--Radau quadrature on $[-1,1]$,
including $z_k=1$. Write $\theta_j=\arccos z_j$.
With $a=2\pi/(4+\pi)$, one has
\begin{equation}\label{eq:radaugap}
 \min_{1\le i,j\le k}|\theta_i+\theta_j-\pi|\ge\frac a k.
\end{equation}
~~~

### 9.5 · The energy cost of exact antipodal separation · p. 16

Dependencies include polynomial kernel of degree 2k−2, area and positivity.

~~~tex
Suppose a positive probability measure $Q_k$ on $\sphere^2$ integrates
all spherical polynomials of degree at most $2k-2$ exactly against $U$.
For every fixed $b>0$ there exists $C_b$ independent of $k$ and
$x\in\sphere^2$ such that
\begin{equation}\label{eq:capmass}
 Q_k(B(x,b/k))\le\frac{C_b}{k^2},\qquad k\ge2.
\end{equation}
~~~

### 9.6 · The energy cost of exact antipodal separation · p. 17

Dependencies include the 9.2 lower bound, equiangular quadrature, exact periodic smoothing and a tangential derivative estimate.

~~~tex
There are absolute constants $0<c_1\le c_2<\infty$ such that
\begin{equation}\label{eq:thetaN2}
 \boxed{\quad c_1(N+1)^2\le E_N^{\mathrm{sep}}
 \le c_2(N+1)^2\quad}\qquad(N\ge0).
\end{equation}
In particular, $E_N^{\mathrm{sep}}=\Theta(N^2)$ as $N\to\infty$.
For each $N$ there is a nonnegative, normalized, axisymmetric
$p_N\in C^\infty(\sphere^2)$ matching $U$ through degree $N$, with
\[
 \operatorname{dist}(\supp p_N,\supp p_N^R)\ge c/(N+1),\qquad
 \|p_N\|_\infty\le C,\qquad \|\nabla p_N\|_\infty\le C(N+1).
\]
Here and below distance on the sphere is geodesic. In particular,
$\chi(p_N)=0$ and $J(p_N)\le c_2(N+1)^2$.
~~~

</details>

## Additional unnumbered claims

### §9 · Attainment in H¹ · VERIFIED

The declarations `attainment` and `strict_separation` in [Attainment](AntipodalAffinity/Attainment.lean) use finite-band compactness, lower semicontinuity, the 9.2 lower bound and a smooth function fixing 0 and 2 with zero derivative at both.

<details>
<summary>Source paragraph on attainment</summary>

~~~tex
\paragraph{Attainment in $H^1$.}
For fixed $N$ the infimum in \eqref{eq:Esep} is a minimum.
A minimizing sequence is bounded in $H^1$ by normalization and
Poincar\'e's inequality. A subsequence converges weakly in $H^1$
and strongly in $L^2$ by compactness. Nonnegativity, normalization,
and all prescribed moments pass to the limit. Reversal is an $L^2$
isometry, so $p_jp_j^R\to pp^R$ in $L^1$ by Cauchy--Schwarz.
Thus $pp^R=0$ almost everywhere, and lower semicontinuity gives
attainment. In fact $E_N^{\rm sep}>2\lambda_*$ at each fixed $N$.
Equality would force $|o|=1$ almost everywhere for the odd part
of a minimizer, by the equality case of Cauchy--Schwarz in the lower
bound. The Sobolev chain rule applied to $o^2=1$ then gives
$2o\nabla o=0$ almost everywhere. A constant odd function cannot
have magnitude one on the connected sphere. This strict inequality
does not quantify the gap as $N$ increases.
~~~

</details>

### §9 · An equiangular alternative · VERIFIED

[Grid](AntipodalAffinity/Grid.lean) proves positivity, the sine-weighted cosine integral, the exact grid moments and the attained angular gap in `gridW_lower`, `arc_wave`, `grid_moment` and `grid_gap`. The recurrence for W adds exactly the next summand. The shift argument also gives the continuous circular mean by `periodic_rule` with constant window 2/π. [Polar](AntipodalAffinity/Polar.lean) gives the uniform-latitude mixture explicitly in `latitude_grid`. Repeated latitudes contribute their sum. The smooth realization uses a periodic angular window. See `grid_localization` for radius π/(4K), and [Quadratic](AntipodalAffinity/Quadratic.lean) for `latitude_exact`, `Window.support_gap` and `Window.energy_bound`. It proves the same gap and energy order without a convolution theorem.

<details>
<summary>Source paragraph on sampling</summary>

~~~tex
\paragraph{An equiangular alternative and its relation to sampling.}
The same order also follows from a classical sampling grid.
For $N\ge1$, put $K=2N+1$ and $t_j=2\pi j/K$ ($0\le j<K$).
Fold these angles into $[0,\pi]$ by $t\mapsto\arccos(\cos t)$.
These are the reflected colatitudes of the McEwen--Wiaux grid of
bandlimit $N+1$ \cite{MW}. For completeness define
\[
 W(t)=1-2\sum_{r=1}^{\lfloor N/2\rfloor}
              \frac{\cos(2rt)}{4r^2-1}.
\]
Assign mass $W(t_j)/K$ at $\cos t_j$ and combine repeats.
Telescoping gives $W(t)\ge 1/(2\lfloor N/2\rfloor+1)>0$.
For each $0\le d\le N$, the grid average of $W(t)\cos(dt)$ equals its
circular mean since its degree is at most $2N<K$. That mean is
$1$ for $d=0$, zero for odd $d$, and $1/(1-d^2)$ for positive even
$d$. These are exactly $\tfrac12\int_0^\pi\cos(dt)\sin t\,dt$.
Thus the associated uniform latitude measures reproduce every
spherical moment through $N$. All occupied colatitudes are even
multiples of $\pi/K$, while the reflected ones are odd multiples;
the cross-distance is exactly $\pi/K$. Smoothing as above, using
Lemma~\ref{lem:capmass} at $k=\lfloor N/2\rfloor+1$ for $N\ge2$,
proves the same upper order. In detail, radius $\pi/(4K)$ leaves a
support gap of at least $\pi/(2K)$ and is comparable to $1/k$. The Radau rule
achieves degree $2k-2$ with only $k$ latitudes. The constrained
Dirichlet-energy statement concerns what these classical quadratures
allow one to realize after smoothing.
~~~

</details>
