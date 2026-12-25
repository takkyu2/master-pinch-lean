# Mathematical Proof Guide: Exact Zero-Temperature Constraints and Density-Only Transport Criteria for Two-Dimensional U(1) Bose Metals

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Module index](Modules.md) ·
[Verification](Verification.md) · [Downstream checks](../scripts/Downstream.lean)

This document gives a self-contained mathematical roadmap of the formal proof
of all 82 public theorems in [`Solution.lean`](../Solution.lean) (independently
specified in [`Challenge.lean`](../Challenge.lean) and compared via
[`comparator.json`](../comparator.json)). Every stage links directly to the
corresponding Lean 4.36.0 modules under [`Pinch/`](../Pinch/).

## Quick navigation

| Stage | Topic | Key proof modules |
| --- | --- | --- |
| 1 | Optical measures, infrared bands, and weak scaling | [`Dyadic`](../Pinch/Dyadic.lean), [`Atom`](../Pinch/Atom.lean), [`Drude`](../Pinch/Drude.lean), [`Resolvent`](../Pinch/Resolvent.lean), [`Weak`](../Pinch/Weak.lean), [`Layer`](../Pinch/Layer.lean), [`Band`](../Pinch/Band.lean), [`Discrete`](../Pinch/Discrete.lean) |
| 2 | Imaginary-time pulse, logarithmic bounds, and counterexamples | [`Fourier`](../Pinch/Fourier.lean), [`Pulse`](../Pinch/Pulse.lean), [`Cutoff`](../Pinch/Cutoff.lean), [`Log`](../Pinch/Log.lean), [`Dini`](../Pinch/Dini.lean), [`Endpoint`](../Pinch/Endpoint.lean) |
| 3 | Finite-volume Ward identities, propagation, and analytic disk | [`Ward`](../Pinch/Ward.lean), [`Commutator`](../Pinch/Commutator.lean), [`Range`](../Pinch/Range.lean), [`Peierls`](../Pinch/Peierls.lean), [`Cone`](../Pinch/Cone.lean), [`Compactness`](../Pinch/Compactness.lean), [`Closed`](../Pinch/Closed.lean), [`SquareLimit`](../Pinch/SquareLimit.lean) |
| 4 | Half-disk barriers, spatial response, and projected commutators | [`Barrier`](../Pinch/Barrier.lean), [`Bootstrap`](../Pinch/Bootstrap.lean), [`Structure`](../Pinch/Structure.lean), [`Static`](../Pinch/Static.lean), [`Dynamic`](../Pinch/Dynamic.lean), [`Probe`](../Pinch/Probe.lean), [`Exclusion`](../Pinch/Exclusion.lean), [`MatrixProbe`](../Pinch/MatrixProbe.lean) |
| 5 | Tapered windows, logarithm-free bounds, and density-only criteria | [`Taper`](../Pinch/Taper.lean), [`WeightedBarrier`](../Pinch/WeightedBarrier.lean), [`Increment`](../Pinch/Increment.lean), [`Propagation`](../Pinch/Propagation.lean), [`Sampling`](../Pinch/Sampling.lean), [`MovingTest`](../Pinch/MovingTest.lean), [`TwoDilations`](../Pinch/TwoDilations.lean), [`HeatTransform`](../Pinch/HeatTransform.lean), [`Adjacent`](../Pinch/Adjacent.lean), [`GridRatios`](../Pinch/GridRatios.lean), [`EnergyWindows`](../Pinch/EnergyWindows.lean), [`Ballistic`](../Pinch/Ballistic.lean) |
| 6 | Box-charge concentration tails and additive constraints | [`Tilt`](../Pinch/Tilt.lean), [`Chernoff`](../Pinch/Chernoff.lean), [`Pressure`](../Pinch/Pressure.lean), [`Smooth`](../Pinch/Smooth.lean), [`GroundCut`](../Pinch/GroundCut.lean), [`Penalty`](../Pinch/Penalty.lean) |
| 7 | Positive Peierls path laws, block covariances, and mixing exclusions | [`Worldline`](../Pinch/Worldline.lean), [`Tail`](../Pinch/Tail.lean), [`Sum`](../Pinch/Sum.lean), [`Duhamel`](../Pinch/Duhamel.lean), [`Passivity`](../Pinch/Passivity.lean), [`PathBox`](../Pinch/PathBox.lean), [`NoElastic`](../Pinch/NoElastic.lean), [`PulsedSquare`](../Pinch/PulsedSquare.lean), [`Markov`](../Pinch/Markov.lean), [`Winding`](../Pinch/Winding.lean), [`Process`](../Pinch/Process.lean) |

---

## 1. Optical measures, infrared bands, and weak scaling

Fix one longitudinal axis with unit lattice spacing, unit charge, and
$\hbar = 1$, measuring energies and Matsubara frequencies in a fixed
microscopic unit. An admissible regular optical measure $\lambda$ (`Optical μ`
in [`Pinch/Defs.lean`](../Pinch/Defs.lean)) is a positive measure on
$\mathbb{R}$ supported almost everywhere on $(0, \infty)$ such that
$E \mapsto (1 + E)^{-1}$ is $\lambda$-integrable; [`Pinch/UV.lean`](../Pinch/UV.lean)
shows that this condition is equivalent to $\lambda((0, 1]) < \infty$ together
with $\int_{[1, \infty)} E^{-1}\thinspace d\lambda(E) < \infty$, and implies
$\lambda(\lbrace 0 \rbrace) = 0$ (`regular_weight`). Total mass may be
infinite.

Write $M(x) = \lambda((0, x])$ and $J(r) = \int \frac{r}{E^2 + r^2}\thinspace d\lambda(E)$,
so that the zero-momentum Matsubara response with Drude weight $D \ge 0$ is

$$
F_\nu(0) = D + \frac{2}{\pi} \int \frac{\nu^2}{E^2 + \nu^2}\thinspace d\lambda(E),
\qquad
\frac{F_r(0)}{r} = \frac{D}{r} + \frac{2}{\pi} J(r).
$$

If a one-sided measure on $[0, \infty)$ carries mass $\lambda(\lbrace 0 \rbrace)$
at zero energy, [`Pinch/Drude.lean`](../Pinch/Drude.lean) separates the atom
into the effective Drude weight $D_{\mathrm{eff}} = D + (2/\pi)\lambda(\lbrace 0 \rbrace)$
(`zero_frequency_atom`) and passes weak limits of finite measures through the
fixed-frequency kernel before separating collapsed lines (`optical_collapse`).

### 1.1. Dyadic comparisons and two-sided infrared bounds

The predicate `Pinched f` asserts uniform positive lower and finite upper
bounds on $f(r)$ as $r \downarrow 0$, which [`Pinch/Drude.lean`](../Pinch/Drude.lean)
equates with $0 < \liminf f$ and $\limsup f < \infty$ in `EReal` (`bm4_limits`).
In [`Pinch/Dyadic.lean`](../Pinch/Dyadic.lean), splitting the integral of
$J(r)$ at $2r$ and at $s > 0$ yields the two elementary comparisons

$$
J(r) \le \frac{M(2r)}{r} + \frac{4}{5} J(2r),
\qquad
J(r) \le \frac{M(s)}{r} + \frac{2r}{s} J(s),
$$

together with $M(r) \le 2 r J(r)$. Iterating the first inequality against the
ultraviolet bound controls $J(r)$ from above whenever $M(x) = O(x)$; applying
the second at $s = R r$ with a sufficiently large fixed $R$ transfers a
positive lower bound on $J(r)$ back to $M(R r)$. Because $F_\nu(0) \to D$ as
$\nu \downarrow 0$, [`Pinch/Atom.lean`](../Pinch/Atom.lean) concludes that
`BM4 μ D` holds if and only if $D = 0$ and $M(r)/r$ is pinched
(`optical_bands`). In [`Pinch/Band.lean`](../Pinch/Band.lean), geometric
summation across rescaled copies of a fixed band $(a r, b r]$ ($0 < a < b$)
proves that `BM4 μ 0` is equivalent to two-sided positive bounds on some fixed
relative band, and supplies explicit lower and upper bounds
$(c b - C a)/(b - a)$ and $(C b - c a)/(b - a)$ on all sufficiently wide bands
($0 \le a < b$, $C a < c b$; `relative_bands`).

### 1.2. Compactified weak scaling without measure compactness

To establish the exact scaling equivalences (`band_limit` and `weak_scaling`)
including the zero-slope case $\sigma = 0$,
[`Pinch/Resolvent.lean`](../Pinch/Resolvent.lean) weights the rescaled measure
by the slope kernel and maps $u = E/r \in [0, \infty)$ to the compact variable
$z = (1 + u^2)^{-1} \in (0, 1]$. Dilating the Matsubara frequency evaluates
integrals against rational functions $(1 + c z)^{-1}$, whose divided
differences generate every monomial $z^k$ by induction. Uniform polynomial
approximation on $[0, 1]$ transfers convergence from the single Matsubara ratio
$F_r(0)/r \to \sigma$ to every continuous function on $[0, 1]$ without invoking
Helly selection or weak compactness of measures.
[`Pinch/Weak.lean`](../Pinch/Weak.lean) recovers cumulative masses using
continuous piecewise-linear ramps and extends tests to all compactly supported
continuous functions on $\mathbb{R}$ (including nonzero values at the origin)
by even reflection $u \mapsto \lvert u \rvert$. Conversely,
[`Pinch/Layer.lean`](../Pinch/Layer.lean) recovers $F_r(0)/r \to \sigma$ from
cumulative convergence via Tonelli's theorem, and
[`Pinch/Band.lean`](../Pinch/Band.lean) lifts convergence of a single fixed
band $(a r, b r]$ ($0 \le a < b$) to cumulative convergence by geometric
scaling.

Two purely atomic probability measures constructed in
[`Pinch/Discrete.lean`](../Pinch/Discrete.lean) and
[`Pinch/PureAtoms.lean`](../Pinch/PureAtoms.lean) separate the optical
conditions: dyadic atoms of mass $2^{-n}$ at $2^{-n}$ ($n \ge 1$) obey `BM4`
while leaving empty bands $(2^{-n}, \frac{3}{2}\cdot 2^{-n}]$ and lacking a
limiting slope (`atomic_gaps`), whereas atoms of mass $1/n - 1/(n+1)$ at $1/n$
are singular to Lebesgue measure yet satisfy $F_r(0)/r \to 1$ and every
band-average limit (`atomic_limit`). In the opposite direction,
[`Pinch/Endpoint.lean`](../Pinch/Endpoint.lean) shows that a pointwise right
limit of a density for the **entire** infrared measure on $(0, a]$ implies
slope convergence (`density_sufficient`).

---

## 2. Imaginary-time pulse, logarithmic growth, and endpoint accuracy

For $\tau \ge 0$, [`Pinch/Fourier.lean`](../Pinch/Fourier.lean) evaluates the
cosine Fourier integral

$$
\int_0^\infty \frac{1 - \cos(\nu \tau)}{E^2 + \nu^2}\thinspace d\nu
  = \frac{\pi (1 - e^{-E \tau})}{2 E}
\qquad (E > 0),
$$

together with $\int_0^\infty (1 - \cos(\nu \tau))\thinspace \nu^{-2}\thinspace d\nu = \pi \tau / 2$.
[`Pinch/Pulse.lean`](../Pinch/Pulse.lean) verifies product integrability and
justifies Fubini's theorem to prove `pulse μ D t = W μ D t` (`pulse_response`).

At $D = 0$, [`Pinch/Cutoff.lean`](../Pinch/Cutoff.lean) compares $W(1/r)$ with
the sharp infrared cutoff $(2/\pi) \int_r^\infty F_\nu(0)/\nu^2\thinspace d\nu$
and bounds the absolute difference by $2 F_r(0)/r$ (`pulse_cutoff`). Integrating
this comparison in [`Pinch/Log.lean`](../Pinch/Log.lean) produces bounded
additive remainders with exact endpoint coefficients under uniform infrared
bounds, bounded remainders with arbitrary slack $\varepsilon > 0$ under limit
envelopes (`logarithmic`), extended-real bounds on $\liminf W/\log$ and
$\limsup W/\log$ under `BM4` (`lower_upper`), and $W(\tau)/\log \tau \to 2\sigma/\pi$
under slope convergence (`strong_log`).
[`Pinch/Dini.lean`](../Pinch/Dini.lean) refines this to exact endpoint
coefficients whenever the excess of $F_x(0)/x$ outside $[l, u]$ is integrable
against $dx/x$ (`integrable_envelopes`), first recovering a uniform upper bound
by comparing over a doubled interval.

To prove sharpness of the slack requirement,
[`Pinch/Endpoint.lean`](../Pinch/Endpoint.lean) analyzes the finite optical
densities $1 + a / \log(1/E)$ on $(0, e^{-2}]$ ($a = \pm 1$). Both signs have
Matsubara slope limit $1$, yet satisfy

$$
W(\tau) = \frac{2}{\pi}\bigl(\log \tau + a \log \log \tau\bigr) + O(1)
\qquad (\tau \to \infty),
$$

so the error relative to $(2/\pi) \log \tau$ diverges to $+\infty$ or $-\infty$
depending on the sign of $a$ (`unbounded_error`).

---

## 3. Finite Hamiltonians, Ward identities, and finite-speed propagation

### 3.1. Square-torus tensor products and weak thermodynamic limits

In [`Pinch/Defs.lean`](../Pinch/Defs.lean), `Cell L := ZMod (L + 1) × ZMod (L + 1)`
is the square torus of side $L + 1$ and volume $V = (L + 1)^2$, and
`Config L d := Cell L → Fin d` is the configuration basis with $d$ local states
per site. Under `CellTerms`, a fixed injective offset tuple
$u : \mathrm{Fin}\; N \to \mathrm{Cell}\; L$ of periodic taxicab radius at most
$R$ determines the support $a + u_b$ of each anchor term $T_a$, which acts as a
bounded Hermitian matrix tensored with the identity off its support and
commutes with the total diagonal charge $\sum_z n_z$. Both the operator norms
$\lVert T_a \rVert$ and the diagonal charges $\lvert n_z \rvert$ are uniformly
bounded by $B > 0$ independent of $L$. Local matrices may vary with site and
volume; no weak-coupling assumption, translation invariance, or spectral gap is
assumed.

In `SquareBox`, $H = \sum_a T_a$ is positive semidefinite with unitary
eigenbasis $U$, nonnegative eigenvalues $E_i \ge 0$, and normalized ground
vector $\psi$ (`Eigenbox`, constructed from any Hermitian nonnegative form with
a unit zero state in [`Pinch/MatrixProbe.lean`](../Pinch/MatrixProbe.lean),
`ground_basis`). For any allowed momentum $p$, the density measure `boxS`
places at each strictly positive energy $E_i$ the volume-normalized average of
the squared transition amplitudes of $\rho_{\pm p}\psi$, and `lines` uses the
same normalization for the longitudinal current and its adjoint. Under
`SquareLimit`, the contact $k_i \to K$, current spectra $J_i \Rightarrow j$,
and for each $p \in (0, 1]$ the density spectra at the grid-rounded momentum
`snapped (L i) p` converge weakly against all bounded continuous test functions
(including energy zero). Only after taking the volume limit are density
spectra restricted to $(0, \infty)$ (`positiveAxis`).

### 3.2. Ward identity, sum rules, and Lieb–Robinson propagation

[`Pinch/Ward.lean`](../Pinch/Ward.lean) and
[`Pinch/Commutator.lean`](../Pinch/Commutator.lean) establish the finite-volume
$f$-sum rule $\langle \psi, [\rho_p^\dagger, [H, \rho_p]] \psi \rangle = V m_1$
and the longitudinal Ward identity $m_1/p^2 - \chi_J(i\nu) = \nu^2 \chi_S(i\nu)/p^2$
(`box_ward`). [`Pinch/Moves.lean`](../Pinch/Moves.lean) bounds $m_1 \le C R^2 p^2$
under `LocalMoves` (`local_sum_rule`), and
[`Pinch/Thermodynamic.lean`](../Pinch/Thermodynamic.lean) transfers uniform
first-moment bounds to the positive-energy restriction of weak limits
(`bulk_sum_rule`). In [`Pinch/Kubo.lean`](../Pinch/Kubo.lean), two-sided
infrared bounds on $(K - \chi_j(i\nu))/\nu$ force $\int E^{-1}\thinspace dj < \infty$,
$K = 2 \int E^{-1}\thinspace dj$, $D = 0$, and $d\lambda = \pi\thinspace dj/E$
(`current_representation`).

For local current decompositions, [`Pinch/Lehmann.lean`](../Pinch/Lehmann.lean)
and [`Pinch/Laplace.lean`](../Pinch/Laplace.lean) compute the Laplace transform
of the symmetrized retarded current commutator as $-\chi(i\nu)$
(`lehmann_transform`). [`Pinch/Support.lean`](../Pinch/Support.lean),
[`Pinch/Contact.lean`](../Pinch/Contact.lean), and
[`Pinch/Peierls.lean`](../Pinch/Peierls.lean) exploit local charge conservation
to cancel constant phases in both commutations, writing the finite-momentum
Ward response via divided Peierls phases `vertex x z = dslope (plane x) 0 z` as
`contact + retarded currentTime = ward` (`peierls_response`).

In [`Pinch/Evolution.lean`](../Pinch/Evolution.lean) and
[`Pinch/Range.lean`](../Pinch/Range.lean), a moving-frame ODE and
distance-weighted Grönwall inequality prove the finite-speed commutator bound
with velocity $v = 2 J L e^R$ for bounded skew-adjoint generators in any
$C^\ast$-algebra (`finite_propagation`). For `SquareBox` models,
[`Pinch/Tensor.lean`](../Pinch/Tensor.lean),
[`Pinch/Shells.lean`](../Pinch/Shells.lean),
[`Pinch/Wave.lean`](../Pinch/Wave.lean),
[`Pinch/CellNorm.lean`](../Pinch/CellNorm.lean),
[`Pinch/CellLR.lean`](../Pinch/CellLR.lean),
[`Pinch/CellSupport.lean`](../Pinch/CellSupport.lean),
[`Pinch/CellPlanar.lean`](../Pinch/CellPlanar.lean),
[`Pinch/CellSpectral.lean`](../Pinch/CellSpectral.lean), and
[`Pinch/SquareLimit.lean`](../Pinch/SquareLimit.lean) verify disjoint-support
commutativity, linear planar shell counts $O(V(m + 1))$, periodic-seam phase
lifting, and uniform generator locality, reducing `SquareLimit` to
`ClosedSystem` (`square_to_closed`).

[`Pinch/Retarded.lean`](../Pinch/Retarded.lean),
[`Pinch/Cone.lean`](../Pinch/Cone.lean),
[`Pinch/Compactness.lean`](../Pinch/Compactness.lean),
[`Pinch/BoxKernel.lean`](../Pinch/BoxKernel.lean),
[`Pinch/Planar.lean`](../Pinch/Planar.lean),
[`Pinch/Grid.lean`](../Pinch/Grid.lean),
[`Pinch/Torus.lean`](../Pinch/Torus.lean), and
[`Pinch/Closed.lean`](../Pinch/Closed.lean) sum the Laplace-transformed shell
estimates to obtain a coarse $O(\nu^{-3})$ bound on an analytic disk of radius
proportional to $\nu$, and pass to an even analytic limit along the real
Fourier grid without requiring shellwise complex convergence (`cone_to_disk`,
`operator_disk`, `closed_system`).

---

## 4. Half-disk barriers, spatial response, and projected commutators

For an inelastic density family $S_p$ ($p \in (0, 1]$), write
$S(p) = S_p((0, \infty))$, $m_1(p) = 2 \int E\thinspace dS_p(E)$,
$X_{\ge b}(p) = 2 \int_{[b, \infty)} E^{-1}\thinspace dS_p(E)$,
$\chi(p, i\nu) = 2 \int E / (\nu^2 + E^2)\thinspace dS_p(E)$, and
$F_\nu(p) = \mathrm{response}\;\mu\;s\;\nu\;p$ (equal to $F_\nu(0)$ at $p = 0$
and $\nu^2 \chi(\lvert p \rvert, i\nu)/p^2$ for $p \ne 0$). From any `LocalDisk`
and an optical upper bound,
[`Pinch/Barrier.lean`](../Pinch/Barrier.lean) applies the exponential half-disk
barrier $\exp[-K(z^2 - 2 i z)]$ together with evenness to convert real-axis
bounds into complex bounds and quadratic momentum variation, losing only
$\log^2$ of the bound ratio. [`Pinch/Local.lean`](../Pinch/Local.lean) and
[`Pinch/Bootstrap.lean`](../Pinch/Bootstrap.lean) iterate frequency
monotonicity of `ward` (`Pinch/Spectral.lean`, `spectral_rules`) at the larger
scale $\nu' \sim \nu \ell_\nu^2$, where $\ell_x = \log(e/x) = 1 - \log x$, to
prove $\lvert F_\nu(p) \rvert \le K \nu \ell_\nu^2$ and
$\lvert F_\nu(p) - F_\nu(0) \rvert \le K p^2 \ell_\nu^4 / \nu$ on
$\lvert p \rvert \le a \nu$ (`finite_momentum`).

Using these bounds:

* [`Pinch/Structure.lean`](../Pinch/Structure.lean) integrates $\chi(p, i\nu)$
  from $\nu = p \ell_p^3$ upward in the sum rule
  $\int_0^\infty \chi\thinspace d\nu = \pi S(p)$ to prove
  $F_\nu(p) \to F_\nu(0) > 0$, $\liminf m_1(p)/p^2 \ge F_\nu(0)$, and
  $\liminf S(p)/(p^2 \log(1/p)) \ge \sigma_-/\pi$ in `EReal` (`density_pinch`).
* [`Pinch/Static.lean`](../Pinch/Static.lean) and
  [`Pinch/Soft.lean`](../Pinch/Soft.lean) substitute $\nu = p \ell_p^2$ into
  $X_{\ge b}(p) \le p^2(b^{-2} + \nu^{-2}) F_\nu(p)$ to obtain the logarithmic
  high-energy static susceptibility bound and absolute decay
  $X_{\ge b(p)}(p) \to 0$ whenever $b(p)/(p^{3/2}\ell_p) \to \infty$ (yielding
  an eventual lower bound $2 \int_{(0, b(p))} E^{-1}\thinspace dS_p(E) \ge c/2$
  whenever $E^{-1}$ is $S_p$-integrable and $X_{S_p} \ge c > 0$ eventually;
  `static_pinch`) together with extended-real concentration below
  $B p^{3/2} \ell_p$ (`susceptibility_scale`).
* [`Pinch/Scaling.lean`](../Pinch/Scaling.lean) and
  [`Pinch/Dynamic.lean`](../Pinch/Dynamic.lean) evaluate `PathScale` along two
  rays $\nu = p^{d_1}, p^{d_2}$ with $0 < d_1 < d_2 < \min(1, z)$, forcing
  equality of large-argument exponents and therefore $z = 2$ (and
  $y \Phi(y) \to \sigma/(b X)$ under slope convergence; `dynamic_exponent`).
* [`Pinch/Cauchy.lean`](../Pinch/Cauchy.lean),
  [`Pinch/Probe.lean`](../Pinch/Probe.lean),
  [`Pinch/MatrixProbe.lean`](../Pinch/MatrixProbe.lean), and
  [`Pinch/Exclusion.lean`](../Pinch/Exclusion.lean) establish the weighted
  Cauchy–Schwarz commutator inequality
  $\lvert \langle [A, B] \rangle_+ \rvert^2 \le p^2 F_\nu(p)(X_B + M_B/\nu^2)$
  for admissible inelastic probe spectra $S_B$ (`Inelastic`, with finite total
  weight and finite first energy moment $M_B = 2 \int E\thinspace dS_B(E) < \infty$)
  and integrable $E^{-1}$ ($X_B = 2 \int E^{-1}\thinspace dS_B(E) < \infty$;
  `commutator`, `matrix_commutator`), construct the zero-energy counterexample
  showing why the elastic projection must be subtracted
  (`elastic_counterexample`), and prove the `LocalDisk` probe exclusion
  (`probe_pinch`).

Combining Stages 1–4 yields `master_pinch` and `square_pinch`.

---

## 5. Tapered windows, logarithm-free bounds, and density-only criteria

### 5.1. Eliminating logarithmic losses via relative-error time windows

Write $S_p = \mathrm{positiveAxis}\;s\;p$, $j_+ = j\vert_{(0, \infty)}$,
$Y_\nu(p) = \nu^2 \chi_{S_p}(i\nu) / p^2$ for $p > 0$,
$Y_\nu(0) = K - \chi_j(i\nu)$, and $G_\nu = Y_\nu(0)/\nu$. Starting from
`SquareLimit`, [`Pinch/Continuum.lean`](../Pinch/Continuum.lean) establishes
first-moment bounds and bulk continuity $Y_\nu(p) \to Y_\nu(0)$ as
$p \downarrow 0$ for fixed small $\nu > 0$ before assuming any infrared optical
bound, and [`Pinch/Comparison.lean`](../Pinch/Comparison.lean) packages the
resulting real-axis bounds with tapered short-time analytic approximants
(`AxisSystem`). Using nonnegativity of $Y_\nu(0)$ and monotone convergence,
[`Pinch/Probes.lean`](../Pinch/Probes.lean) deduces passivity
$2 \int dj_+/E \le K$ and shows that an upper bound `UpperAt G` alone forces
zero Drude weight and recovers $Y_\nu(0) = F_\nu(0)$ with
$d\mu_0 = \pi\thinspace dj_+/E$ (`square_upper`).

To remove the logarithmic factors in `finite_momentum`,
[`Pinch/Taper.lean`](../Pinch/Taper.lean) truncates the retarded integral at
$T = R/\nu$ and subtracts the tangent line of $e^{-\nu u}$ at $T$, defining the
tapered window on $0 \le u \le R/\nu$:

$$
h_R(u) = e^{-\nu u} - e^{-R}(1 + R - \nu u).
$$

Both endpoint terms cancel, and the transformed spectral weight
$E h_R(0) - E^2 \int_0^{R/\nu} h_R(u) \sin(E u)\thinspace du$ differs from
$E \nu^2 / (\nu^2 + E^2)$ by at most $(1 + R) e^{-R}$ times that positive
weight, uniformly across all $E > 0$.
[`Pinch/WindowWard.lean`](../Pinch/WindowWard.lean),
[`Pinch/ShortTime.lean`](../Pinch/ShortTime.lean), and
[`Pinch/CutBoxResponse.lean`](../Pinch/CutBoxResponse.lean) pass this window
through the finite-box Ward identities and grid compactness to produce even
analytic approximants $f_R$ on a fixed disk $\lvert z \rvert \le d$ satisfying

$$
\sup_{\lvert z \rvert \le d} \lvert f_R(z) \rvert \le B e^{2 R / \nu},
\qquad
\lvert f_R(p) - Y_\nu(p) \rvert \le (1 + R) e^{-R} Y_\nu(p)
\quad (0 \le p \le d).
$$

Assuming temporarily $Y_\nu(p) \le M(\nu + p)$ ($M \ge B$) on $[0, d]$, set
$f_0 = 0$ and take $f_k$ at cutoff $R = k$ for $k \ge 1$.
[`Pinch/WeightedBarrier.lean`](../Pinch/WeightedBarrier.lean) divides the
difference $f_{k+1} - f_k$ by $\nu - i z$ on the upper half-disk to localize
linear real-axis growth to scale $\nu$, while preserving the zero first
derivative of the even difference at the origin. Each increment contributes at
most

$$
\frac{512 e^3}{d^2} (k + 1)^3 e^{-k} \frac{M p^2}{\nu},
$$

which is summable in $k$. [`Pinch/Increment.lean`](../Pinch/Increment.lean)
sums the telescoping increments to obtain
$\lvert Y_\nu(p) - Y_\nu(0) \rvert \le C_d M p^2 / \nu$ with **no logarithm**.

### 5.2. Reverse propagation from moving density measurements

[`Pinch/Propagation.lean`](../Pinch/Propagation.lean) closes the bootstrap from
any moving path $P(\nu) \ge 0$ with $P(\nu)/\nu \to 0$ obeying the single
inequality

$$
Y_\nu(P(\nu)) \le C \nu + \frac{2}{64^2} Y_{64 \nu}(P(\nu)).
$$

Inducting downward from higher frequencies using monotonicity of $Y_\nu(p)$ in
$\nu$ and the logarithm-free quadratic change estimate closes $Y_\nu(p) \le T \nu$
on $0 \le p \le a_0 \nu$ and spreads it to $Y_\nu(p) \le M(\nu + p)$ on the
fixed interval $(0, d]$, proving `momentum_no_log` (when $P = 0$) and enabling
the reverse implication from density data alone.

For $p > 0$, define the finite measure $d\mu_p = (\pi E / p^2)\thinspace dS_p$,
so $Y_\nu(p) = (2/\pi) \int \nu^2/(\nu^2 + E^2)\thinspace d\mu_p$. Given any
continuous positive filter $g$ on $[0, \infty)$ with $(1 + x^2) g(x) \to 0$,
set $I_g(p, t) = t \int g(t E)\thinspace d\mu_p = (\pi t / p^2) \int E g(t E)\thinspace dS_p$.
For every $c > 0$, [`Pinch/Sampling.lean`](../Pinch/Sampling.lean) proves

$$
I_g(p, 1/\nu) \le B_g \frac{Y_\nu(p)}{\nu},
\qquad
\frac{Y_\nu(p)}{\nu} \le C_{g, c}\thinspace I_g(p, 1/\nu) + \frac{2}{c} \frac{Y_{c \nu}(p)}{c \nu}.
$$

Taking $c = 64$ and $P(\nu) = p(1/\nu)$ propagates an observed upper bound on
$I_g$ directly to the optical axis (including $D = 0$); once the linear and
quadratic controls hold, $Y_{c\nu}(P(\nu))$ and $Y_{c\nu}(0)$ differ by
$o(\nu)$, transferring both lower and upper bounds in either direction
(`density_filter`). [`Pinch/TimeFilters.lean`](../Pinch/TimeFilters.lean),
[`Pinch/HeatRate.lean`](../Pinch/HeatRate.lean), and
[`Pinch/Observables.lean`](../Pinch/Observables.lean) instantiate this for
$g(x) = e^{-x}$ (`density_derivative`, `density_rate_test`) and for
$g(x) = (e^{-x} - e^{-a x})/(x \log a)$ (`density_ratio_bounds`).

### 5.3. Exact limits, two incommensurable dilations, and discrete grids

Write $C(p, t) = \int e^{-t E}\thinspace dS_p(E)$ and, along any `LongWave` path
$p(t)$ ($t p(t) \to 0$) and dilation $a > 1$, define
$A_a(p, t) = \pi [C(p, t) - C(p, a t)] / (p^2 \log a)$ and
$A_a(t) = A_a(p(t), t)$. Under an optical upper bound,
[`Pinch/UnitForms.lean`](../Pinch/UnitForms.lean)
and [`Pinch/MovingTest.lean`](../Pinch/MovingTest.lean) compare the bounded
weighted measures $t\thinspace d\mu_p / (1 + (t E)^2)$ and
$t\thinspace d\mu_0 / (1 + (t E)^2)$ in $z = (1 + (t E)^2)^{-1} \in [0, 1]$ by
induction on $z^k$ via $(z^k - z^k/(1 + c z))/c = z^{k+1}/(1 + c z)$ and
polynomial approximation, proving

$$
A_a(t) - B_a(t) \to 0,
\qquad
B_a(t) = \frac{\pi [W(a t) - W(t)]}{2 \log a} = \frac{H(a t) - H(t)}{\log a},
\qquad
H(t) = \int \frac{1 - e^{-t E}}{E}\thinspace d\mu_0
$$

even when $G_\nu$ has no limit (`density_optical_comparison`,
`density_ratio_limit`, `moving_weak`).

Write $L(t) = \int e^{-t E}\thinspace d\mu_0$.
[`Pinch/TimeSlope.lean`](../Pinch/TimeSlope.lean) proves $H'(t) = L(t)$ for
$t > 0$, and [`Pinch/TwoDilations.lean`](../Pinch/TwoDilations.lean) notes that
the set of $d \in \mathbb{R}$ for which $H(e^d t) - H(t)$ converges forms an
additive subgroup; two positive steps with irrational ratio (such as $\log 2$
and $\log 3$) generate a dense subgroup. By monotonicity of $L$,

$$
\frac{H(a t) - H(t)}{a - 1} \le t L(t) \le \frac{H(t) - H(t/a)}{1 - 1/a}
\qquad (a = e^d > 1),
$$

forcing $t L(t)$ to be Cauchy as $d \downarrow 0$ and identifying both proposed
limits (`optical_dilations`). [`Pinch/HeatTransform.lean`](../Pinch/HeatTransform.lean)
proves the elementary Laplace Tauberian equivalence
$t L(t) \to \sigma \Leftrightarrow F_\nu(0)/\nu \to \sigma$ (`optical_laplace`)
by pushing $t e^{-t E}\thinspace d\mu_0$ onto $y = e^{-t E} \in [0, 1]$ and
matching polynomial moments, completing `two_time_ratios` and
`two_three_criterion` in [`Pinch/DensityCriterion.lean`](../Pinch/DensityCriterion.lean).
In [`Pinch/DyadTime.lean`](../Pinch/DyadTime.lean), the dyadic probability
measure $\sum_{k \ge 1} 2^{-k} \delta_{2^{-k}}$ telescopes to
$B_2(t) = (1 - e^{-t})/\log 2 \to 1/\log 2$ while $B_3(t)$ and $F_\nu(0)/\nu$
diverge (`single_ratio_counterexample`).

For discrete observation schedules, let
$D_n = (\pi n / p_n^2)[C(p_n, n\Delta) - C(p_n, (n + 1)\Delta)]$ at fixed
spacing $\Delta > 0$ with $n p_n \to 0$.
[`Pinch/TimeMesh.lean`](../Pinch/TimeMesh.lean) and
[`Pinch/Adjacent.lean`](../Pinch/Adjacent.lean) write $L_p, H_p$ for the same
functionals with $\mu_p$, showing for $n\Delta \le t < (n + 1)\Delta$
($t > 2\Delta$) that

$$
t L_p(2 t) \le 2 D_n,
\qquad
\lvert D_n - t L_p(t) \rvert \le 5 \Delta L_p(t/4),
$$

which propagates upper bounds via the filter $e^{-2 x}$ and yields
`adjacent_bounds` and `adjacent_limit`. Likewise,
[`Pinch/FineGrid.lean`](../Pinch/FineGrid.lean) and
[`Pinch/GridRatios.lean`](../Pinch/GridRatios.lean) select the most recent grid
time $x = T_{i(t)} \le t$ (so $x/t \to 1$, hence $t/2 \le x \le t$ for large
$t$) and prove

$$
t L_p(a t) \le 2 A_a(p, x),
\qquad
\lvert A_a(p, x) - A_a(p, t) \rvert \le \frac{a + 1}{\log a}\left(1 - \frac{x}{t}\right) t L_p(t/2),
$$

establishing `sampled_ratios` without any continuity hypothesis on $p_n$.

### 5.4. Moving energy windows and logarithm-free static and probe bounds

Under slope convergence to $\sigma$, [`Pinch/Thresholds.lean`](../Pinch/Thresholds.lean)
approximates step indicators from both sides using continuous ramps and permits
nonzero limits of $(1 + x^2) g(x)$ at infinity, so
[`Pinch/EnergyWindows.lean`](../Pinch/EnergyWindows.lean) evaluates the
limiting band weight via $g(x) = (\pi x)^{-1} \mathbf 1_{(u, v]}$ and inverse
moment via $g(x) = 2(\pi x^2)^{-1} \mathbf 1_{[u, \infty)}$ even when the
moving measures have atoms at $u/t$ or $v/t$ (`dynamic_band`,
`hard_window_limit`).

Under `SquareLimit` and `UpperAt` alone:

* [`Pinch/HardScale.lean`](../Pinch/HardScale.lean) extends
  $Y_\nu(p) \le M(\nu + p)$ to all $\nu > 0$ at small $p$ using the first
  moment, yielding $X_{\ge b}(p) \le B(p^2/b + p^3/b^2)$ for every $b > 0$ and
  decay whenever $b/p^{3/2} \to \infty$ (`hard_no_log`).
* [`Pinch/SharpStatic.lean`](../Pinch/SharpStatic.lean) concentrates `extX`
  below $B p^{3/2}$ to any tolerance $\varepsilon > 0$ (`susceptibility_no_log`)
  and strengthens the projected commutator inequality to
  $X_B + M_B/\nu^2 \ge d/(\nu + p)$ for every $\nu > 0$ at small $p$ whenever
  $S_B$ is an admissible inelastic spectrum (finite total weight and finite
  first energy moment $M_B < \infty$) with integrable $E^{-1}$ ($X_B < \infty$)
  and overlap at least $c p$ (`commutator_no_log`).
* [`Pinch/Ballistic.lean`](../Pinch/Ballistic.lean) integrates the
  logarithm-free change bound $L p^2 / \nu^3$ over $[r, \infty)$ for
  $0 < p \le r$ to prove $S_p([r, \infty))/p^2 = W(1/r)/2 + O(1)$ uniformly in
  $p$ (`integrated_weight`), giving $S_{p(r)}([r, \infty))/(p(r)^2 \log(1/r)) \to \sigma/\pi$
  even at $p(r) = r$ (`integrated_weight_limit`).

---

## 6. Box-charge concentration and additive constraints

For an $r \times r$ subsquare with isolated-box pressure $P(t)$ and one-sided
derivatives $l = P_-'(0)$ and $u = P_+'(0)$,
[`Pinch/Smooth.lean`](../Pinch/Smooth.lean) constructs a depth-ramped charge
$Q = \sum_{k=1}^r \min(k/t_0, 1)\thinspace q_k$ ($t_0 = (\delta/(8 C)) r$)
obeying $\lvert Q - N \rvert \le (\delta/8) r^2$, transition jumps
$\lvert Q_i - Q_j \rvert \le B / r$, and active row sum
$\sum_{j : Q_i \ne Q_j} \lvert H_{ij} \rvert \le B r^2$.
[`Pinch/Tilt.lean`](../Pinch/Tilt.lean) tilts an exact zero eigenvector $\psi$
($H \psi = 0$) by $\psi_{\mathrm{tilt}}(i) = \exp(-b r (Q_i - t))\thinspace \psi(i)$
for small $b > 0$, writes $H \psi_{\mathrm{tilt}}$ via the remnant matrix
$H_{ij}(1 - e^{-b r(Q_i - Q_j)})$, and applies a Schur row-sum bound on active
entries ($Q_i \ne Q_j$) to bound
$\langle \psi_{\mathrm{tilt}}, H \psi_{\mathrm{tilt}} \rangle \le \varepsilon r^2 \lVert \psi_{\mathrm{tilt}} \rVert^2$
for arbitrarily small $\varepsilon > 0$.
[`Pinch/Chernoff.lean`](../Pinch/Chernoff.lean),
[`Pinch/Pressure.lean`](../Pinch/Pressure.lean), and
[`Pinch/CutBox.lean`](../Pinch/CutBox.lean) combine the elementary bound
$1 + 2 b r (Q_i - t) \le e^{2 b r (Q_i - t)}$ with the isolated-box pressure
lower bound to force $\lVert \psi_{\mathrm{tilt}} \rVert^2 \le 1$, and apply
Markov's inequality to both $N$ and $-N$ to obtain the cubic exponential upper
tail $2 e^{-c r^3}$ (`coexistence_tails`, `charge_concentration`).

For concrete square-torus `CellTerms`,
[`Pinch/Depth.lean`](../Pinch/Depth.lean),
[`Pinch/LayerSums.lean`](../Pinch/LayerSums.lean),
[`Pinch/Active.lean`](../Pinch/Active.lean),
[`Pinch/BoxLayers.lean`](../Pinch/BoxLayers.lean),
[`Pinch/CutTensor.lean`](../Pinch/CutTensor.lean),
[`Pinch/EnergyFloor.lean`](../Pinch/EnergyFloor.lean),
[`Pinch/Partition.lean`](../Pinch/Partition.lean),
[`Pinch/Separate.lean`](../Pinch/Separate.lean), and
[`Pinch/GroundCut.lean`](../Pinch/GroundCut.lean) verify the `Layers` and
`SeparatedBoxes` hypotheses, retaining periodic seams and allowing a subarea
ground-energy excess $G = o(r^2)$, to prove `square_concentration`.

Separately, [`Pinch/Penalty.lean`](../Pinch/Penalty.lean) uses the continuous
functional calculus for Hermitian matrices ($\lvert A_j \rvert \ge \pm A_j$) to
prove that for any finite matrix $H$ with nonnegative real quadratic form
$\mathrm{Re}\langle x, H x \rangle \ge 0$ and unit zero eigenvector $\psi$
($H \psi = 0$), adding $\varepsilon \sum_j \lvert A_j \rvert - t N$ for
Hermitian constraints $A_j$ satisfying $\sum_j A_j = N$ and $A_j \psi = 0$
produces a neutral plateau for the real quadratic form
$\mathrm{Re}\langle x, L x \rangle$ across $\lvert t \rvert < \varepsilon$
(`additive_plateau`), yielding a spectral ground-space plateau when $H$ is
Hermitian.

---

## 7. Positive path laws, block covariances, and mixing exclusions

Fix a block length $\Delta > 0$ and write $W_n = W(n\Delta)$, $c_0 = W_1$, and
$c_k = \mathrm{corr}\; \mu\; D\; \Delta\; k$. Under `matchesPulse`,
[`Pinch/Worldline.lean`](../Pinch/Worldline.lean) differentiates the real part of
the centered characteristic function at zero to identify $\mathrm{Var}(X_{n+k} - X_k) = W_n$
and obtains disjoint block covariances by polarization (`pulse_variance`, and
`thermodynamic_covariance` for any real normalization sequence $V_j$, yielding
per-volume limits when $V_j > 0$ eventually). Since
$2 c_k = W_{k+1} - 2 W_k + W_{k-1}$ cancels
the linear Drude term $D \tau$, the energy representation immediately gives
$c_k \le 0$ for all $k \ge 1$ and the sum rule
$c_0 + 2 \sum_{k \ge 1} c_k = D \Delta$ ([`Pinch/Sum.lean`](../Pinch/Sum.lean),
`anticorrelation`, `first_moment`).

Bounding $(1 - e^{-\Delta E})^2 e^{-(k-1)\Delta E}/E$ between
$\Delta^2 E e^{-(k + 1)\Delta E}$ and $\Delta^2 E e^{-(k - 1)\Delta E}$ in
[`Pinch/Moment.lean`](../Pinch/Moment.lean),
[`Pinch/Tail.lean`](../Pinch/Tail.lean), [`Pinch/Bulk.lean`](../Pinch/Bulk.lean),
and [`Pinch/AllLag.lean`](../Pinch/AllLag.lean) yields monotonicity of $-c_k$,
two-sided bounds $-c_k \asymp k^{-2}$ for all $k \ge 1$, divergence of
$\sum_{k \ge 1} k \lvert c_k \rvert$, and $k^2 c_k \to -\sigma/\pi$ whenever
$F_r(0)/r \to \sigma$ (`inverse_square_tail`, `inverse_square_limit`,
`worldline_pinch`). In [`Pinch/Markov.lean`](../Pinch/Markov.lean), Cauchy–Schwarz
on finite-state stationary Markov edges with uniform $L^2$ contraction $C r^k$
($0 \le r < 1$) forces $\lvert c_{k+1} \rvert \le B C r^k$, finite absolute
first moment, and hence `¬ BM4 μ D` (`uniform_mixing`).

To connect microscopic Peierls-twisted Hamiltonians to positive path laws,
[`Pinch/Channels.lean`](../Pinch/Channels.lean) resolves every transition by
anchor and configuration pair with longitudinal displacement
$d_{a i j} = \sum_b x(u_b)[n_{a+u_b}(i) - n_{a+u_b}(j)]$.
[`Pinch/Duhamel.lean`](../Pinch/Duhamel.lean),
[`Pinch/Characteristic.lean`](../Pinch/Characteristic.lean),
[`Pinch/Difference.lean`](../Pinch/Difference.lean),
[`Pinch/Window.lean`](../Pinch/Window.lean),
[`Pinch/Transition.lean`](../Pinch/Transition.lean),
[`Pinch/Passivity.lean`](../Pinch/Passivity.lean),
[`Pinch/PathBox.lean`](../Pinch/PathBox.lean),
[`Pinch/NoElastic.lean`](../Pinch/NoElastic.lean), and
[`Pinch/PulsedSquare.lean`](../Pinch/PulsedSquare.lean) carry out the
second-order Duhamel expansion with continuous bounded energy kernel
$\int_0^\tau (\tau - u) e^{-u \lvert E \rvert}\thinspace du$, matching
centered cosine expectations `ctest` to the real part
$\mathrm{Re}\langle \psi, e^{-n\Delta H(\theta)} \psi \rangle$ near $\theta = 0$
(in abstract `PathBox`, Hermiticity is assumed for the untwisted sum and first
twist derivative `jumpJ` but not for `tiltedH` away from $\theta = 0$, whereas
`fieldH` in `PulsedSquare` is Hermitian for every real $\theta$). Because a
nonzero zero-energy current amplitude would contribute a negative quadratic
term $-\tau^2$ against linear contact growth, arbitrarily long positive pulses
eliminate elastic current lines both in finite volume and after taking weak
limits, establishing $j(\lbrace 0 \rbrace) = 0$, $D = K - X_j \ge 0$, where
$X_j = 2 \int E^{-1}\thinspace dj(E)$, and the thermodynamic covariance
theorems (`peierls_paths`, `square_paths`).

Finally, [`Pinch/Winding.lean`](../Pinch/Winding.lean) proves the full
thermal-circle winding and free-energy curvature identity (`full_circle`), while
[`Pinch/Frequency.lean`](../Pinch/Frequency.lean),
[`Pinch/RandomPhase.lean`](../Pinch/RandomPhase.lean), and
[`Pinch/Process.lean`](../Pinch/Process.lean) construct an abstract stationary
real increment process matching any admissible pulse via a random frequency and
Haar phase (`realize_response`).
