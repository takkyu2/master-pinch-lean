# Exact Zero-Temperature Constraints and Density-Only Transport Criteria for Two-Dimensional U(1) Bose Metals

This Lean 4 formalization proves zero-temperature necessary conditions along one
longitudinal axis for a dissipative low-frequency optical response in
two-dimensional $U(1)$ lattice systems, together with imaginary-time
density-only transport criteria and positive-worldline covariance constraints.
The purely optical theorems require only an admissible positive spectral
measure; spatial and density-measurement consequences are derived from
finite-range charge-conserving Hamiltonians on two-dimensional square tensor
products; and variance and covariance consequences are derived from positive
stationary Peierls-resolved path laws. These three layers of hypotheses are
separated cleanly in the specification.

Fix a longitudinal coordinate axis, set the lattice spacing, charge unit, and
$\hbar$ to one, and measure energies and frequencies in a fixed microscopic
unit. Let $\lambda$ (denoted `μ` in Lean) be a positive regular optical measure
supported on $(0, \infty)$ with finite mass $\lambda((0, 1]) < \infty$ and
finite ultraviolet inverse moment $\int_{[1, \infty)} E^{-1}\thinspace d\lambda(E) < \infty$
(its total mass may be infinite), and write $M(x) = \lambda((0, x])$ for the
cumulative optical weight. Allowing a nonnegative Drude coefficient $D \ge 0$
(corresponding to a two-sided zero-frequency delta atom $\pi D \delta_0$), the
zero-momentum Matsubara optical response is

$$
F_\nu(0) = D + \frac{2}{\pi} \int \frac{\nu^2}{E^2 + \nu^2}\thinspace d\lambda(E),
\qquad \nu > 0,
$$

and the continuous imaginary-time rectangular Peierls pulse functional is

$$
W(\tau)
  = \frac{2}{\pi} \int_0^\infty (1 - \cos \nu \tau)\thinspace \frac{F_\nu(0)}{\nu^2}\thinspace d\nu
  = D \tau + \frac{2}{\pi} \int \frac{1 - e^{-E \tau}}{E}\thinspace d\lambda(E),
\qquad \tau \ge 0.
$$

## Main results

**1. Infrared optical bands and logarithmic pulse growth.** Call the two-sided
infrared bounds on the Matsubara ratio $F_\nu(0)/\nu$ condition `BM4`, with
asymptotic endpoints $\sigma_- = \liminf_{\nu \downarrow 0} F_\nu(0)/\nu$ and
$\sigma_+ = \limsup_{\nu \downarrow 0} F_\nu(0)/\nu$. In
[`optical_bands`](Challenge.lean#L431), [`bm4_limits`](Challenge.lean#L635),
and [`relative_bands`](Challenge.lean#L434),

$$
0 < \liminf_{\nu \downarrow 0} \frac{F_\nu(0)}{\nu}
  \le \limsup_{\nu \downarrow 0} \frac{F_\nu(0)}{\nu} < \infty
\quad \Longleftrightarrow \quad
D = 0 \ \text{and}\ M(x) \asymp x \ \ (x \downarrow 0),
$$

which is also equivalent (at $D = 0$) to two-sided positive bounds on some
fixed relative band $(a r, b r]$ ($0 < a < b$) as $r \downarrow 0$. Under
`BM4`, [`lower_upper`](Challenge.lean#L460) confines every limit point of
$W(\tau)/\log \tau$ to $[2\sigma_-/\pi, 2\sigma_+/\pi]$, while
[`unbounded_error`](Challenge.lean#L478) exhibits finite optical densities with
slope limit $1$ and both signs of a $\log \log \tau$ remainder, showing that
limit envelopes require arbitrarily small slack in the bounded-remainder
estimate [`logarithmic`](Challenge.lean#L454). For $D = 0$ and any single fixed
$0 \le a < b$, [`band_limit`](Challenge.lean#L439) and
[`weak_scaling`](Challenge.lean#L442) prove

$$
\lim_{\nu \downarrow 0} \frac{F_\nu(0)}{\nu} = \sigma
\quad \Longleftrightarrow \quad
\lim_{r \downarrow 0} \frac{\lambda((a r, b r])}{(b - a) r} = \sigma,
$$

equivalently $r^{-1} \int g(E/r)\thinspace d\lambda(E) \to \sigma \int_0^\infty g(u)\thinspace du$
for every continuous compactly supported real function $g : \mathbb{R} \to \mathbb{R}$,
which implies $W(\tau)/\log \tau \to 2\sigma/\pi$ ([`strong_log`](Challenge.lean#L465)),
including $\sigma = 0$. Explicit purely atomic probability measures
([`atomic_gaps`](Challenge.lean#L468) and [`atomic_limit`](Challenge.lean#L473))
separate `BM4`, the scaling limit, and absolute continuity with respect to
Lebesgue measure.

**2. Microscopic spatial, susceptibility, and commutator constraints.** In
[`SquareLimit`](Challenge.lean#L369), a sequence of zero-temperature
finite-range charge-conserving Hamiltonians on two-dimensional square tori of
side $L + 1$ converges weakly in the uniform contact term $K$, the longitudinal
current spectrum $j$ (with positive-energy restriction $j_+ = j\vert_{(0, \infty)}$),
and the grid-rounded density spectra $S_p$ (symmetrized across $\pm p$,
normalized per volume, and restricted to strictly positive energies after the
volume limit). Writing $S(p) = S_p((0, \infty))$ and
$\chi_j(i\nu) = 2 \int E / (\nu^2 + E^2)\thinspace dj(E)$,
[`square_pinch`](Challenge.lean#L778) (under two-sided bounds on
$(K - \chi_j(i\nu))/\nu$) and [`square_upper`](Challenge.lean#L867) (under an
infrared upper bound alone, `UpperAt`) derive the optical representation
$K - \chi_j(i\nu) = F_\nu(0)$ with $D = 0$ and $d\lambda(E) = \pi\thinspace dj_+(E)/E$;
together with logarithm-free real-momentum control
([`momentum_no_log`](Challenge.lean#L873)), [`square_pinch`](Challenge.lean#L778)
and [`hard_no_log`](Challenge.lean#L949) yield (with the left-hand `liminf` in
`EReal`)

$$
\liminf_{p \downarrow 0} \frac{S(p)}{p^2 \log(1/p)} \ge \frac{\sigma_-}{\pi},
\qquad
\lim_{p \downarrow 0} 2 \int_{[b(p), \infty)} \frac{dS_p(E)}{E} = 0
\quad \text{whenever} \quad
\frac{b(p)}{p^{3/2}} \to \infty.
$$

Under `SquareLimit` and an infrared upper bound alone (`UpperAt`),
[`susceptibility_no_log`](Challenge.lean#L957) concentrates the extended static
susceptibility below $B p^{3/2}$ (for some $B > 0$ depending on $\varepsilon$)
to any fixed absolute tolerance $\varepsilon > 0$ (even if total static response
is infinite), and [`commutator_no_log`](Challenge.lean#L967) forces
$X_B + M_B / \nu^2 \ge d / (\nu + p)$ (for some $d > 0$) for every $\nu > 0$ at
small $p$ for any probe $B$ whose positive-energy spectrum $S_B$ is an
admissible inelastic measure (`Inelastic`, having finite total weight and
finite first energy moment $M_B = 2 \int E\thinspace dS_B(E) < \infty$) with
integrable $E^{-1}$ (finite static susceptibility $X_B = 2 \int E^{-1}\thinspace dS_B(E) < \infty$)
and elastic-subtracted charge commutator overlap at least $c p$ ($c > 0$), with
[`elastic_counterexample`](Challenge.lean#L532) showing why zero-energy
subtraction is necessary. In the abstract `LocalDisk` and `BM4` framework
(supplied for `SquareLimit` by [`square_to_closed`](Challenge.lean#L773) and
[`closed_system`](Challenge.lean#L695)),
[`dynamic_exponent`](Challenge.lean#L602) forces $z = 2$ under two-path scaling
$\chi(p, i p^{d_j}) \sim X \Phi(p^{d_j}/(b p^z))$ for $0 < d_1 < d_2 < \min(1, z)$.
Separately, for $r \times r$ subsquares ($r \to \infty$, $r \le L + 1$) inside
square-torus models ($d \ge 1$) with isolated-square pressure limits $-P(t)$ and
subarea ground-energy excess $G = o(r^2)$,
[`square_concentration`](Challenge.lean#L812) proves a cubic exponential upper
tail $2 e^{-c r^3}$ ($c > 0$) for box-charge deviations outside the open
interval $(P_-'(0) - \delta, P_+'(0) + \delta)$ (including endpoints), and
[`additive_plateau`](Challenge.lean#L626) shows that for any finite matrix $H$
whose real quadratic form $\mathrm{Re}\langle x, H x \rangle$ is nonnegative
with a unit zero eigenvector $\psi$, penalizing any finite family of Hermitian
constraints $A_j$ annihilating $\psi$ and summing to $N$ produces a neutral
plateau for the real quadratic form $\mathrm{Re}\langle x, L x \rangle$ of
$L = H + \varepsilon \sum_j \lvert A_j \rvert - t N$ across
$\lvert t \rvert < \varepsilon$ (giving a spectral ground-space plateau when
$H$ is Hermitian).

**3. Density-only imaginary-time criteria and moving energy windows.** Let
$C(p, t) = \int e^{-t E}\thinspace dS_p(E)$ be the inelastic imaginary-time
density correlator. Choose any eventually positive momentum path $p = p(t)$
with $t\thinspace p(t) \to 0$ as $t \to \infty$ (no regularity of $p$ is
assumed), and set

$$
A_a(t) = \frac{\pi \bigl[C(p(t), t) - C(p(t), a t)\bigr]}{p(t)^2 \log a},
\qquad a > 1.
$$

In the same `SquareLimit` setting, [`density_ratio_bounds`](Challenge.lean#L891)
proves that for **any one** fixed $a > 1$, eventual positive lower and finite
upper bounds on $A_a(t)$ are equivalent to two-sided infrared bounds on
$(K - \chi_j(i\nu))/\nu$, with the reverse implication starting from density
data alone. For exact slope convergence,
[`two_three_criterion`](Challenge.lean#L912) (and more generally
[`two_time_ratios`](Challenge.lean#L905) for any $a, b > 1$ with
$\log a / \log b$ irrational) proves

$$
\lim_{\nu \downarrow 0} \frac{K - \chi_j(i\nu)}{\nu} = \sigma
\quad \Longleftrightarrow \quad
\lim_{t \to \infty} A_2(t) = \sigma \ \text{and}\ \lim_{t \to \infty} A_3(t) = \sigma,
$$

while [`single_ratio_counterexample`](Challenge.lean#L859) constructs a dyadic
atomic optical measure (without asserting a lattice Hamiltonian realization)
whose optical pulse ratio at dilation $a = 2$ converges to $1/\log 2$ while its
dilation $a = 3$ optical pulse ratio and Matsubara slope fail to converge.
Two discrete-time criteria require no continuous time variable: for fixed
spacing $\Delta > 0$ and eventually positive $p_n$ with $n p_n \to 0$, the
single adjacent-difference sequence

$$
D_n = \frac{\pi n}{p_n^2} \bigl[C(p_n, n\Delta) - C(p_n, (n + 1)\Delta)\bigr]
$$

characterizes both two-sided bounds ([`adjacent_bounds`](Challenge.lean#L927))
and the exact continuous Matsubara limit ([`adjacent_limit`](Challenge.lean#L933));
likewise, [`sampled_ratios`](Challenge.lean#L986) extends the one- and
two-dilation criteria for $A_a$ to any strictly increasing unbounded observation
grid $T_n$ satisfying $T_{n+1}/T_n \to 1$ and $T_n p_n \to 0$ (in particular
$T_n = n\Delta$, sampling $n\Delta, 2 n\Delta, 3 n\Delta$). Under slope
convergence to $\sigma$, [`dynamic_band`](Challenge.lean#L939) and
[`hard_window_limit`](Challenge.lean#L944) prove that for every fixed
$0 < u < v$,

$$
\lim_{t \to \infty} \frac{S_{p(t)}((u/t, v/t])}{p(t)^2} = \frac{\sigma}{\pi} \log \frac{v}{u},
\qquad
\lim_{t \to \infty} \frac{2}{t\thinspace p(t)^2} \int_{[u/t, \infty)} \frac{dS_{p(t)}(E)}{E} = \frac{2\sigma}{\pi u}.
$$

None of these criteria requires a positive path law or analytic continuation to
real frequency.

**4. Positive path laws and inverse-square block anticorrelations.** When a
sequence of models is accompanied by stationary square-integrable positive path
laws whose centered cosine expectations
$\mathbb{E}[\cos(\theta(X_n - X_0 - \mathbb{E}[X_n - X_0]))]$ match the real
part $\mathrm{Re}\langle \psi, e^{-n\Delta H(\theta)} \psi \rangle$ of a
finite-box Peierls-twisted matrix exponential near $\theta = 0$
([`PathBox`](Challenge.lean#L303) or [`PulsedSquare`](Challenge.lean#L396); in
abstract `PathBox`, the untwisted sum and first twist derivative `jumpJ` are
required to be Hermitian while Hermiticity of `tiltedH` at $\theta \ne 0$ is an
additional condition for a Hermitian twisted-Hamiltonian interpretation,
satisfied automatically by `fieldH` in `PulsedSquare`),
[`peierls_paths`](Challenge.lean#L725) derives $j(\lbrace 0 \rbrace) = 0$,
$D = K - X_j \ge 0$, where $X_j = 2 \int E^{-1}\thinspace dj(E)$, the optical
representation, the limiting variance per volume $W(n\Delta)$, and the disjoint
block covariance per volume at fixed block length $\Delta > 0$ and lag $k \ge 1$:

$$
c_k = -\frac{1}{\pi} \int e^{-(k - 1)\Delta E} \bigl(1 - e^{-\Delta E}\bigr)^2 \frac{d\lambda(E)}{E}.
$$

Under two-sided infrared bounds (`BM4` or `Pinched ((K - χ_j(iν))/ν)`),
[`square_paths`](Challenge.lean#L826) and [`worldline_pinch`](Challenge.lean#L737)
force $D = 0$, $-c_k \asymp k^{-2}$ for all $k \ge 1$, and divergence of the
absolute first moment ($\sum_{k \ge 1} k \lvert c_k \rvert = \infty$), excluding
finite-state stationary Markov edge-increment laws with uniform $L^2$
contraction ([`uniform_mixing`](Challenge.lean#L746)) while remaining compatible
with ordinary absolute summability $\sum_{k \ge 1} \lvert c_k \rvert < \infty$;
whenever the Matsubara slope converges to $\sigma$, $k^2 c_k \to -\sigma/\pi$
([`inverse_square_limit`](Challenge.lean#L512),
[`worldline_pinch`](Challenge.lean#L737), [`square_paths`](Challenge.lean#L826)).

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Module index](docs/Modules.md) ·
[Verification](docs/Verification.md) · [Metadata](formalization.yaml) ·
[Citation](CITATION.cff)

## Verified theorems

All 82 public theorems in [`Solution.lean`](Solution.lean) are listed in
[`comparator.json`](comparator.json) and independently specified in
[`Challenge.lean`](Challenge.lean) in the `Pinch` namespace.
[`Challenge.lean`](Challenge.lean) imports only `Mathlib` (996 physical lines,
76,815 bytes) and places a single intentional `by sorry` placeholder at each of
the 82 theorem slots. [`Solution.lean`](Solution.lean) proves all 82 targets
from [`Pinch/Defs.lean`](Pinch/Defs.lean) and 130 proof modules under
[`Pinch/`](Pinch/) without importing `Challenge.lean`, contains zero `sorry`
placeholders, and depends solely on Lean's three standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

In the summary tables below, $\lambda$ denotes the optical measure (`μ` in
Lean), $\ell_x = 1 - \log x = \log(e/x)$ (`ell`), $m_1(s) = 2 \int E\thinspace ds(E)$
(`m1`), $X_s = 2 \int E^{-1}\thinspace ds(E)$ (`staticX`),
$X_{\ge b}(s) = 2 \int_{[b, \infty)} E^{-1}\thinspace ds(E)$ (`hardX`),
$\chi_s(i\nu) = 2 \int E / (\nu^2 + E^2)\thinspace ds(E)$ (`chi`, written
$\chi(p, i\nu)$ for $s = S_p$), $Y_\nu(p) = \nu^2 \chi_{S_p}(i\nu)/p^2$ (`ward`)
for $p > 0$ with $Y_\nu(0) = K - \chi_j(i\nu)$, $F_\nu(p)$ denotes `response`
(equal to $F_\nu(0)$ at $p = 0$ and $Y_\nu(\lvert p \rvert)$ for $p \ne 0$),
$B_a(t) = \pi [W(a t) - W(t)] / (2 \log a)$ (`opticalRatio`), $c_0 = W(\Delta)$,
and $X_B = X_{S_B}$, $M_B = m_1(S_B)$ for a probe spectrum $S_B$.

### Optical measures, scaling limits, and imaginary-time pulses

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`regular_weight`](Challenge.lean#L428) | Characterizes `Optical μ` by positive support, finite mass on $(0, 1]$, and integrable $E^{-1}$ on $[1, \infty)$, and shows $\lambda(\lbrace 0 \rbrace) = 0$. | [Solution](Solution.lean#L39) |
| [`zero_frequency_atom`](Challenge.lean#L640) | For a measure on $[0, \infty)$ with integrable $(1 + E)^{-1}$ and $D \ge 0$, splits out the effective Drude weight $D + (2/\pi)\lambda(\lbrace 0 \rbrace)$ and equates `BM4 μ D` with $D = 0$, $\lambda(\lbrace 0 \rbrace) = 0$, and $M(r)/r$ pinched. | [Solution](Solution.lean#L315) |
| [`optical_collapse`](Challenge.lean#L647) | Passes weak limits of finite spectra through the fixed-frequency Matsubara kernel, capturing lines that collapse to zero energy in the effective Drude weight. | [Solution](Solution.lean#L327) |
| [`bm4_limits`](Challenge.lean#L635) | Equates `BM4 μ D` with $0 < \liminf (F_\nu(0) / \nu)$ and $\limsup (F_\nu(0) / \nu) < \infty$ in `EReal`. | [Solution](Solution.lean#L309) |
| [`optical_bands`](Challenge.lean#L431) | Proves $F_\nu(0) \to D$ as $\nu \downarrow 0$, and for $D \ge 0$ equates `BM4 μ D` with $D = 0$ and two-sided positive bounds on $M(r)/r$. | [Solution](Solution.lean#L43) |
| [`relative_bands`](Challenge.lean#L434) | Equates `BM4 μ 0` with two-sided positive bounds on some fixed relative band $(a r, b r]$ ($0 < a < b$), and derives explicit bounds $(c b - C a)/(b - a)$ and $(C b - c a)/(b - a)$ on all sufficiently wide bands ($0 \le a < b$, $C a < c b$). | [Solution](Solution.lean#L47) |
| [`band_limit`](Challenge.lean#L439) | For any fixed $0 \le a < b$ and real $\sigma$, equates $F_r(0)/r \to \sigma$ at $D = 0$ with convergence of the mean optical weight on $(a r, b r]$ to $\sigma$. | [Solution](Solution.lean#L53) |
| [`weak_scaling`](Challenge.lean#L442) | At $D = 0$, equates $F_r(0)/r \to \sigma$ with convergence $r^{-1} \int g(E/r)\thinspace d\lambda(E) \to \sigma \int_0^\infty g(u)\thinspace du$ for every continuous compactly supported real function $g : \mathbb{R} \to \mathbb{R}$. | [Solution](Solution.lean#L58) |
| [`density_sufficient`](Challenge.lean#L844) | Shows that if the entire measure on $(0, a]$ ($a > 0$) has a nonnegative density with right limit $\sigma$ at $0$, then $F_r(0)/r \to \sigma$ at $D = 0$. | [Solution](Solution.lean#L573) |
| [`atomic_gaps`](Challenge.lean#L468) | Constructs a purely atomic probability measure on $2^{-n}$ satisfying `BM4` with empty narrow bands $(2^{-n}, \frac{3}{2} 2^{-n}]$ and no limiting Matsubara slope. | [Solution](Solution.lean#L91) |
| [`atomic_limit`](Challenge.lean#L473) | Constructs a purely atomic probability measure on $1/n$ (singular to Lebesgue measure) whose Matsubara slope and every fixed-band average converge to $1$. | [Solution](Solution.lean#L98) |
| [`pulse_response`](Challenge.lean#L446) | Proves integrability of both pulse integrands and the exact identity `pulse μ D t = W μ D t` for all $t \ge 0$ and real $D$. | [Solution](Solution.lean#L64) |
| [`pulse_cutoff`](Challenge.lean#L450) | Bounds the discrepancy between $W(1/r)$ and $(2/\pi)\int_r^\infty F_\nu(0)/\nu^2\thinspace d\nu$ at $D = 0$ ($r > 0$) by $2 F_r(0)/r$. | [Solution](Solution.lean#L69) |
| [`logarithmic`](Challenge.lean#L454) | At $D = 0$, proves bounded-remainder logarithmic bounds on $W(\tau)$ ($\tau \ge 2$) with exact endpoints under uniform bounds and with arbitrary slack $\varepsilon > 0$ under limit envelopes. | [Solution](Solution.lean#L74) |
| [`integrable_envelopes`](Challenge.lean#L805) | At $D = 0$, recovers exact logarithmic endpoint coefficients with bounded remainder when the excess of $F_x(0)/x$ outside $[l, u]$ is integrable against $dx/x$ near zero. | [Solution](Solution.lean#L531) |
| [`lower_upper`](Challenge.lean#L460) | Under `BM4 μ 0`, places $\liminf W(\tau)/\log \tau$ and $\limsup W(\tau)/\log \tau$ inside $[2\sigma_-/\pi, 2\sigma_+/\pi]$ with $\sigma_- > 0$. | [Solution](Solution.lean#L81) |
| [`strong_log`](Challenge.lean#L465) | Proves $W(\tau)/\log \tau \to 2\sigma/\pi$ whenever $F_r(0)/r \to \sigma$ at $D = 0$. | [Solution](Solution.lean#L87) |
| [`unbounded_error`](Challenge.lean#L478) | Exhibits finite densities $1 \pm 1/\log(1/E)$ on $(0, e^{-2}]$ with slope limit $1$ and $W(\tau) = (2/\pi)(\log \tau \pm \log \log \tau) + O(1)$, so $W(\tau) - (2/\pi)\log \tau$ diverges with either sign. | [Solution](Solution.lean#L105) |

### Finite Hamiltonians, Ward identities, locality, and spatial response

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`ground_basis`](Challenge.lean#L654) | Produces an orthonormal energy eigenbasis (`Eigenbox`) for any Hermitian nonnegative matrix with a normalized zero eigenvector. | [Solution](Solution.lean#L340) |
| [`box_ward`](Challenge.lean#L572) | Establishes the finite-volume $f$-sum rule and longitudinal Ward identity $m_1/p^2 - \chi_J(i\nu) = \nu^2 \chi_S(i\nu)/p^2$. | [Solution](Solution.lean#L228) |
| [`local_sum_rule`](Challenge.lean#L579) | Bounds the finite-volume doubled first energy moment $m_1 \le C R^2 p^2$ under `LocalMoves`. | [Solution](Solution.lean#L236) |
| [`bulk_sum_rule`](Challenge.lean#L587) | Transfers a uniform bound $m_1 \le C p^2$ to the strictly positive-energy restriction of a weak limit along converging momenta. | [Solution](Solution.lean#L245) |
| [`lehmann_transform`](Challenge.lean#L676) | Proves integrability and evaluates the Laplace transform of the symmetrized retarded current commutator as $-\chi(i\nu)$. | [Solution](Solution.lean#L368) |
| [`peierls_response`](Challenge.lean#L682) | Expresses the finite-volume longitudinal Ward response as the divided-phase contact term plus the retarded bond-current Laplace transform. | [Solution](Solution.lean#L375) |
| [`current_representation`](Challenge.lean#L596) | Recovers $K = 2 \int E^{-1}\thinspace dj$, $D = 0$, and $d\lambda = \pi\thinspace dj/E$ from `Pinched ((K - χ_j(iν))/ν)` on a positive-energy current measure $j$. | [Solution](Solution.lean#L255) |
| [`finite_propagation`](Challenge.lean#L668) | Proves a finite-speed Lieb–Robinson commutator bound with velocity $2 J L e^R$ for bounded skew-adjoint generators in a $C^\ast$-algebra. | [Solution](Solution.lean#L356) |
| [`cone_to_disk`](Challenge.lean#L568) | Converts a linearly growing retarded shell expansion (`Conical`) into an even analytic momentum disk (`LocalDisk`). | [Solution](Solution.lean#L223) |
| [`operator_disk`](Challenge.lean#L673) | Derives `LocalDisk` directly from finite-volume short-range generators (`BoxLimit`) and real-axis convergence on torus momenta. | [Solution](Solution.lean#L364) |
| [`closed_system`](Challenge.lean#L695) | Derives the optical representation, $m_1(S_p) \le C^2 p^2$, and `LocalDisk` from `ClosedSystem` and two-sided infrared bounds. | [Solution](Solution.lean#L389) |
| [`master_pinch`](Challenge.lean#L707) | Assembles the cumulative optical bands, logarithmic pulse bounds, equal-time density lower bound, high-energy static susceptibility decay, and strong limits under `ClosedSystem`. | [Solution](Solution.lean#L402) |
| [`square_to_closed`](Challenge.lean#L773) | Derives `ClosedSystem` with uniform locality and planar shell constants from `SquareLimit`. | [Solution](Solution.lean#L491) |
| [`square_pinch`](Challenge.lean#L778) | Concrete square-torus theorem deriving the optical, real-momentum, logarithmic pulse, equal-time density, high-energy static susceptibility, and strong-limit bounds directly from `SquareLimit`. | [Solution](Solution.lean#L497) |
| [`spectral_rules`](Challenge.lean#L518) | Proves the frequency sum rule $\int_0^\infty \chi_s(i\nu)\thinspace d\nu = \pi S_0(s)$, Ward bounds and monotonicity, the high-energy static bound $X_{\ge b}(s) \le p^2(b^{-2} + \nu^{-2}) Y_\nu(p)$, and the static Cauchy–Schwarz inequality $4 S_0(s)^2 \le p^2 Y_\nu(p)(X_s + m_1(s)/\nu^2)$. | [Solution](Solution.lean#L157) |
| [`finite_momentum`](Challenge.lean#L535) | From `LocalDisk` and an optical upper bound, bounds $\lvert F_\nu(p) \rvert \le K \nu \ell_\nu^2$ and $\lvert F_\nu(p) - F_\nu(0) \rvert \le K p^2 \ell_\nu^4 / \nu$ on $\lvert p \rvert \le a\nu$. | [Solution](Solution.lean#L178) |
| [`density_pinch`](Challenge.lean#L543) | Under `Densities`, `LocalDisk`, and `BM4 μ 0`, proves $Y_\nu(p) \to F_\nu(0) > 0$, $\liminf m_1(S_p)/p^2 \ge F_\nu(0)$, and $\liminf S(p)/(p^2 \log(1/p)) \ge \sigma_-/\pi$ in `EReal`. | [Solution](Solution.lean#L187) |
| [`static_pinch`](Challenge.lean#L550) | Bounds $X_{\ge b}(S_p) \le K (p^3 \ell_p^2 / b^2 + p / \ell_p^2)$ and shows that whenever $b(p)/(p^{3/2}\ell_p) \to \infty$, the high-energy part $X_{\ge b(p)}(S_p) \to 0$ in absolute terms, yielding the eventual lower bound $2 \int_{(0, b(p))} E^{-1}\thinspace dS_p(E) \ge c/2$ whenever $E^{-1}$ is $S_p$-integrable and $X_{S_p} \ge c > 0$ eventually as $p \downarrow 0$. | [Solution](Solution.lean#L197) |
| [`susceptibility_scale`](Challenge.lean#L765) | Concentrates the extended static susceptibility `extX` below $B p^{3/2} \ell_p$ to any tolerance $\varepsilon > 0$, including when total static response is $\infty$. | [Solution](Solution.lean#L480) |
| [`dynamic_exponent`](Challenge.lean#L602) | Proves $z = 2$ for two-path scaling $\chi(p, i p^{d_j}) \sim X \Phi(p^{d_j}/(b p^z))$ with $0 < d_1 < d_2 < \min(1, z)$, and fixes $y \Phi(y) \to \sigma / (b X)$ when the slope converges. | [Solution](Solution.lean#L265) |
| [`commutator`](Challenge.lean#L523) | For admissible inelastic spectra (`Inelastic`, with finite total weights and finite first energy moments) and integrable $E^{-1}$ on $S_B$, bounds the squared positive-energy projected overlap by $p^2 Y_\nu(p)(X_B + M_B/\nu^2)$ and separates the elastic projection. | [Solution](Solution.lean#L164) |
| [`matrix_commutator`](Challenge.lean#L658) | Expresses the finite-volume Hermitian commutator bound after subtracting the full zero-energy eigenspace projection $2 i\thinspace \mathrm{Im}\langle A\psi, P_0 B\psi \rangle$ (where $P_0$ projects onto $\ker H$). | [Solution](Solution.lean#L345) |
| [`elastic_counterexample`](Challenge.lean#L532) | Exhibits a zero-energy spectral pair with vanishing positive-energy spectra and nonzero full commutator overlap $2$. | [Solution](Solution.lean#L174) |
| [`probe_pinch`](Challenge.lean#L559) | Under `LocalDisk` and `BM4 μ 0`, forces $X_B + M_B/\nu^2 \ge d / (\nu \ell_\nu^2)$ on $0 < p \le b\nu$ whenever $S_B$ is an admissible inelastic spectrum (finite total weight and finite first energy moment $M_B < \infty$) with integrable $E^{-1}$ ($X_B < \infty$) and the projected overlap is at least $c p$ ($c > 0$). | [Solution](Solution.lean#L211) |

### Density-only transport criteria and logarithm-free estimates

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`optical_laplace`](Challenge.lean#L850) | At $D = 0$, equates $F_r(0)/r \to \sigma$ with rescaled Laplace convergence $t \int e^{-t E}\thinspace d\lambda \to \sigma$. | [Solution](Solution.lean#L580) |
| [`optical_dilations`](Challenge.lean#L854) | Equates convergence of two optical pulse increments $B_a(t), B_b(t)$ with irrational $\log a / \log b$ to equality of their limits and Matsubara slope convergence. | [Solution](Solution.lean#L585) |
| [`single_ratio_counterexample`](Challenge.lean#L859) | Proves that the dyadic optical measure has a convergent $a = 2$ pulse ratio (`1 / log 2`) while its $a = 3$ ratio and Matsubara slope fail to converge. | [Solution](Solution.lean#L593) |
| [`square_upper`](Challenge.lean#L867) | Shows that an infrared upper bound alone (`UpperAt`) on $(K - \chi_j(i\nu))/\nu$ suffices for zero Drude weight and the finite optical representation. | [Solution](Solution.lean#L603) |
| [`momentum_no_log`](Challenge.lean#L873) | Eliminates logarithmic losses under `SquareLimit` and `UpperAt`: bounds $0 \le Y_\nu(p) \le M(\nu + p)$ and $\lvert Y_\nu(p) - Y_\nu(0) \rvert \le L p^2/\nu$ on a fixed interval $p \in (0, d]$. | [Solution](Solution.lean#L610) |
| [`density_filter`](Challenge.lean#L880) | Characterizes `Pinched ((K - χ_j(iν))/ν)` in both directions using any continuous positive filter $g$ on $[0, \infty)$ with $(1 + u^2) g(u) \to 0$ along any `LongWave` path. | [Solution](Solution.lean#L618) |
| [`moving_weak`](Challenge.lean#L885) | Under slope convergence to $\sigma$, evaluates the moving density test against any continuous real $g$ with a finite limit of $(1 + u^2) g(u)$ at infinity. | [Solution](Solution.lean#L624) |
| [`density_ratio_bounds`](Challenge.lean#L891) | Characterizes two-sided infrared optical bounds in both directions by late two-sided bounds on $A_a(t)$ for any single $a > 1$ and `LongWave` path. | [Solution](Solution.lean#L631) |
| [`density_optical_comparison`](Challenge.lean#L895) | Under an optical upper bound alone, proves $A_a(t) - B_a(t) \to 0$ with no limiting slope assumed. | [Solution](Solution.lean#L636) |
| [`density_ratio_limit`](Challenge.lean#L900) | Proves $A_a(t) \to \sigma$ for every $a > 1$ in the forward direction from slope convergence. | [Solution](Solution.lean#L642) |
| [`two_time_ratios`](Challenge.lean#L905) | Allows separate `LongWave` paths for two incommensurable time dilations $a, b > 1$, proving their limits must agree and force $Y_\nu(0)/\nu \to \sigma$. | [Solution](Solution.lean#L648) |
| [`two_three_criterion`](Challenge.lean#L912) | Equates $Y_\nu(0)/\nu \to \sigma$ (including $\sigma = 0$) with simultaneous convergence $A_2(t) \to \sigma$ and $A_3(t) \to \sigma$. | [Solution](Solution.lean#L656) |
| [`density_derivative`](Challenge.lean#L918) | Identifies `densityRate` with $-\pi t\thinspace \partial_t C(p, t) / p^2$, differentiated in time with momentum held fixed. | [Solution](Solution.lean#L663) |
| [`density_rate_test`](Challenge.lean#L921) | Proves both the two-sided bound equivalence and exact slope-limit equivalence for the single-time energy-weighted test `densityRate`. | [Solution](Solution.lean#L667) |
| [`adjacent_bounds`](Challenge.lean#L927) | Characterizes two-sided optical bounds by two-sided bounds on consecutive uniform-mesh density differences $D_n$ ($n p_n \to 0$). | [Solution](Solution.lean#L674) |
| [`adjacent_limit`](Challenge.lean#L933) | Equates continuous Matsubara slope convergence to $\sigma$ with convergence of the single discrete sequence $D_n \to \sigma$. | [Solution](Solution.lean#L681) |
| [`sampled_ratios`](Challenge.lean#L986) | Extends both the single-dilation bound test and incommensurable two-dilation limit test to any strictly increasing unbounded grid $T_n$ with $T_{n+1}/T_n \to 1$ and $T_n p_n \to 0$. | [Solution](Solution.lean#L742) |
| [`dynamic_band`](Challenge.lean#L939) | Under slope convergence to $\sigma$, proves $S_{p(t)}((u/t, v/t]) / p(t)^2 \to (\sigma/\pi) \log(v/u)$ for every $0 < u < v$. | [Solution](Solution.lean#L688) |
| [`hard_window_limit`](Challenge.lean#L944) | Under slope convergence to $\sigma$, proves $(t p(t)^2)^{-1} X_{\ge u/t}(S_{p(t)}) \to 2\sigma/(\pi u)$ for every $u > 0$. | [Solution](Solution.lean#L694) |
| [`hard_no_log`](Challenge.lean#L949) | Under `SquareLimit` and `UpperAt`, proves $X_{\ge b}(S_p) \le B(p^2/b + p^3/b^2)$ for all $b > 0$ and vanishing whenever $b(p)/p^{3/2} \to \infty$. | [Solution](Solution.lean#L700) |
| [`susceptibility_no_log`](Challenge.lean#L957) | Concentrates the extended static susceptibility below $B p^{3/2}$ (with no logarithmic factor) to any fixed tolerance $\varepsilon > 0$ under `SquareLimit` and `UpperAt`. | [Solution](Solution.lean#L709) |
| [`commutator_no_log`](Challenge.lean#L967) | Strengthens the projected probe bound under `SquareLimit` and `UpperAt` to $X_B + M_B/\nu^2 \ge d / (\nu + p)$ for every $\nu > 0$ at small $p$ whenever $S_B$ is an admissible inelastic spectrum (finite total weight and finite first energy moment $M_B < \infty$) with integrable $E^{-1}$ ($X_B < \infty$) and the projected overlap is at least $c p$ ($c > 0$). | [Solution](Solution.lean#L720) |
| [`integrated_weight`](Challenge.lean#L975) | Compares the high-energy density weight $S_p([r, \infty))/p^2$ with $W(1/r)/2$ up to $O(1)$, uniformly across $0 < p \le r$. | [Solution](Solution.lean#L729) |
| [`integrated_weight_limit`](Challenge.lean#L981) | Under slope convergence to $\sigma$, proves $S_{p(r)}([r, \infty))/(p(r)^2 \log(1/r)) \to \sigma/\pi$ for any path with $0 < p(r) \le r$. | [Solution](Solution.lean#L736) |

### Box-charge concentration and additive constraints

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`coexistence_tails`](Challenge.lean#L609) | Proves a $2 e^{-c r^3}$ upper tail outside $(l - \delta, u + \delta)$ from `SeparatedBoxes`, `Layers`, and one-sided pressure derivatives $l, u$. | [Solution](Solution.lean#L278) |
| [`charge_concentration`](Challenge.lean#L618) | Specializes `coexistence_tails` to differentiable pressure with $l = u = P'(0)$. | [Solution](Solution.lean#L288) |
| [`square_concentration`](Challenge.lean#L812) | Supplies the geometric layer and separation bounds for square-torus `CellTerms` ($d \ge 1$) with ground-energy lower bound $H \ge -G$, $G = o(r^2)$, and isolated-square pressure limits. | [Solution](Solution.lean#L539) |
| [`additive_plateau`](Challenge.lean#L626) | For any matrix $H$ with $\mathrm{Re}\langle x, H x \rangle \ge 0$ and unit zero eigenvector $\psi$, and Hermitian constraints $A_j$ annihilating $\psi$ and summing to $N$, proves a neutral plateau for the real quadratic form $\mathrm{Re}\langle x, L x \rangle$ of $L = H + \varepsilon \sum_j \lvert A_j \rvert - t N$ on $\lvert t \rvert < \varepsilon$ (giving a spectral ground-space plateau when $H$ is Hermitian). | [Solution](Solution.lean#L297) |

### Positive path laws, block covariances, and mixing exclusions

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`pulse_variance`](Challenge.lean#L483) | Identifies interval variances with $W(n\Delta)$ and block covariances with `corr μ D Δ` for a stationary process matching the pulse curvature. | [Solution](Solution.lean#L111) |
| [`thermodynamic_covariance`](Challenge.lean#L490) | Passes variance and block-covariance limits across varying probability spaces normalized by an arbitrary real sequence $V_j$ from fixed-block-count curvature convergence (yielding per-volume thermodynamic limits when $V_j > 0$ eventually, as in `peierls_paths` and `square_paths`). | [Solution](Solution.lean#L119) |
| [`peierls_paths`](Challenge.lean#L725) | From finite-volume `PathBox` laws matching centered cosine expectations to $\mathrm{Re}\langle \psi, e^{-n\Delta\thinspace \mathrm{tiltedH}(\theta)} \psi \rangle$ near $\theta = 0$ (without assuming Hermiticity of `tiltedH` at $\theta \ne 0$), derives $j(\lbrace 0 \rbrace) = 0$, $D = K - X_j \ge 0$, optical representation, and per-volume variance/covariance limits. | [Solution](Solution.lean#L428) |
| [`square_paths`](Challenge.lean#L826) | Combines `PulsedSquare` with two-sided Matsubara bounds on one sequence of tori to derive `SquareLimit`, $D = 0$, and inverse-square covariance bounds and limits. | [Solution](Solution.lean#L554) |
| [`anticorrelation`](Challenge.lean#L499) | Proves $c_k \le 0$ for all $k \ge 1$, the variance expansion $W(n\Delta) = n c_0 + 2 \sum_{i=0}^{n-1} (n - i - 1) c_{i+1}$, and the sum rule $c_0 + 2 \sum_{k \ge 1} c_k = D\Delta$. | [Solution](Solution.lean#L129) |
| [`first_moment`](Challenge.lean#L503) | Shows that nonnegative disjoint covariances force linear $W(n\Delta)$, and a finite absolute first moment $\sum k \lvert c_k \rvert < \infty$ bounds $\lvert W(n\Delta) - n D\Delta \rvert$ uniformly. | [Solution](Solution.lean#L135) |
| [`inverse_square_tail`](Challenge.lean#L508) | Under `BM4 μ 0`, proves asymptotic bounds $-c_k \asymp k^{-2}$ and divergence of $\sum k \lvert c_k \rvert$. | [Solution](Solution.lean#L141) |
| [`inverse_square_limit`](Challenge.lean#L512) | Proves $k^2 c_k \to -\sigma/\pi$ whenever $F_r(0)/r \to \sigma$ at $D = 0$, including $\sigma = 0$. | [Solution](Solution.lean#L150) |
| [`worldline_pinch`](Challenge.lean#L737) | For a matched positive process under `BM4 μ 0`, proves monotonicity of $-c_k$, two-sided $k^{-2}$ bounds for **all** $k \ge 1$, first-moment divergence, and the slope-limit coefficient. | [Solution](Solution.lean#L441) |
| [`uniform_mixing`](Challenge.lean#L746) | Proves geometric covariance decay $\lvert c_{k+1} \rvert \le B C r^k$, finite first moment, and `¬ BM4 μ D` under finite-state `MixingEdges`. | [Solution](Solution.lean#L454) |
| [`full_circle`](Challenge.lean#L754) | Derives the thermal-circle winding identity $X = L Y$ and twisted free-energy curvature $G''(0) = \mathrm{Var}(Y)/\beta$ at inverse temperature $\beta > 0$ from the periodic-twist characteristic function of a square-integrable winding number $Y$. | [Solution](Solution.lean#L468) |
| [`realize_response`](Challenge.lean#L798) | Constructs a stationary real increment process with measure-preserving time shifts matching `pulse μ D (n Δ)` for every `Optical μ`, $D \ge 0$, and $\Delta > 0$. | [Solution](Solution.lean#L523) |

## Reading the specification

The 110 model definitions in [`Challenge.lean`](Challenge.lean) are duplicated
verbatim in [`Pinch/Defs.lean`](Pinch/Defs.lean) (checked byte-for-byte by
[`scripts/check.py`](scripts/check.py) and kernel-checked for body equality by
[`scripts/Interface.lean`](scripts/Interface.lean)).

| Component | Meaning |
| --- | --- |
| [Optical measures and pulses](Challenge.lean#L22) | `Optical`, `mass`, `F`, `pulse`, `W`, `Pinched`, `BM4`, `Band`, `Envelope`, and the slowly varying density family `edge`, `slow`, `exampleWeight`. |
| [Stationary path observables](Challenge.lean#L49) | `curvature`, `stationary`, `matchesPulse`, `blockCov`, and the spectral correlation functional `corr`. |
| [Inelastic density response](Challenge.lean#L65) | `Inelastic`, `S0`, `m1`, `staticX`, `hardX`, `chi`, `ward`, `spectrum`, `comm`, `response`, `ell`, `Densities`, and `LocalDisk`. |
| [Retarded channels and finite eigenbases](Challenge.lean#L98) | `Channel`, `retarded`, `Conical`, `Eigenbox`, `transition`, `flow`, `lines`, `boxS`, `boxJ`, `doubleCharge`, `rho`, `LocalMoves`, `absorption`, and `PathScale`. |
| [Box-charge tails and penalties](Challenge.lean#L153) | `sqMass`, `meanQ`, `energyQ`, `deviation`, `SeparatedBoxes`, `Layers`, and the Hermitian functional-calculus penalty `penalty`. |
| [Short-range propagation and torus limits](Challenge.lean#L185) | `evolve`, `bracket`, `ShortRange`, `speed`, `BoxKernel`, `BoxLimit`, `amp`, `expect`, `currentTime`, `plane`, `vertex`, `axisCurrent`, `Supported`, `localCurrent`, `bonds`, `contact`, `Planar`, `PairLocal`, `Torus`, `SpectralLimit`, `ClosedSystem`, and `positiveAxis`. |
| [Peierls path boxes and mixing](Challenge.lean#L290) | `tiltedH`, `jumpJ`, `jumpK`, `ctest`, `PathBox`, `stepNoise`, `MixingEdges`, and extended static susceptibility `extX`. |
| [Square-torus tensor products](Challenge.lean#L330) | `Cell L := ZMod (L + 1) × ZMod (L + 1)`, `Config L d`, `taxi`, `cellQ`, `onsite`, `CellTerms`, `harmonic`, `snapped`, `posX`, `deltaX`, `waveQ`, `SquareBox`, `SquareLimit`, subsquare definitions `inside`, `totalIn`, `openBox`, `bottomEnergy`, `biased`, and Peierls-twisted `fieldH`, `PulsedSquare`. |
| [Density-measurement functionals](Challenge.lean#L408) | `UpperAt`, `LongWave`, `densityTime`, `densityRatio`, `densityRate`, `opticalRatio`, `LateBounds`, `adjacent`, and `densityTest`. |

### Physical inputs, order of limits, and explicit non-claims

* **Square-torus models.** `CellTerms` models $H = \sum_a T_a$ on site
  configurations of a periodic square torus of side $L + 1$, volume
  $(L + 1)^2$, fixed finite local dimension $d$, and fixed finite support
  cardinality $N$ and periodic taxicab radius $R$. On-site charges are diagonal
  and uniformly bounded; each Hermitian term $T_a$ has uniformly bounded
  operator norm, commutes with total charge, and acts as the identity outside
  its support. Local matrices may vary with site and volume subject to these
  uniform bounds; no weak-coupling assumption, translation invariance, or
  spectral gap is required. In `SquareBox`, $H$ is shifted to be positive
  semidefinite with a chosen unit ground eigenvector $\psi$ (ground-state
  degeneracy is permitted).
* **Order of limits.** Zero temperature is taken in each finite box first. Next
  the volume limit is taken for the contact $K$, the current spectrum $j$, and
  for each $p \in (0, 1]$ the density spectra at momenta rounded down onto the
  torus grid $2\pi \mathbb{Z} / (L + 1)$ (weakly against bounded continuous
  functions including energy zero). Only after the volume limit are density
  spectra restricted to $(0, \infty)$ and infrared limits ($p \downarrow 0$,
  $\nu \downarrow 0$, $t \to \infty$) taken. In `peierls_paths` and
  `square_paths`, the volume limit is taken at fixed block count before large
  time or lag; finite-temperature winding (`full_circle`) treats the full
  thermal circle separately.
* **Explicit non-claims.** All results are necessary conditions along a single
  tested axis (applied separately per axis by relabeling coordinates). No
  specific Hamiltonian is proved to realize a metallic phase; no pointwise
  real-frequency DC conductivity limit is asserted; static helicity moduli are
  not identified with dynamical Drude weights; finite-wave-number
  susceptibilities are not identified with thermodynamic compressibilities; the
  single-ratio counterexample (`single_ratio_counterexample`) constructs an
  optical measure rather than a lattice Hamiltonian; and bath reductions,
  filling obstructions, discrete-time rotor models, row-circulation exclusions,
  and periodic-wire applications lie outside this repository.

## How the proof works

The 131 modules in [`Pinch/`](Pinch/) are organized into seven stages (detailed
in [`docs/Proof.md`](docs/Proof.md) and indexed in topological order in
[`docs/Modules.md`](docs/Modules.md)):

1. **Optical dyadic comparisons and compactified weak scaling.** Iterated
   dyadic inequalities for $J(r) = \int r/(E^2 + r^2)\thinspace d\lambda$
   establish `BM4` $\Leftrightarrow$ $D = 0$ and $M(r) \asymp r$. Compactifying
   $E/r$ via $z = (1 + (E/r)^2)^{-1}$ approximates continuous tests on $[0, 1]$
   by polynomials without invoking weak compactness of measures, proving
   `band_limit` and `weak_scaling`.
2. **Pulse Fourier inversion, sharp cutoffs, and counterexamples.** Direct
   Fourier inversion proves the cosine-to-exponential pulse identity, and a
   sharp cutoff at $r = 1/\tau$ bounds the remainder by $2 F_r(0)/r$, yielding
   the logarithmic and Dini-envelope estimates alongside atomic and slowly
   varying counterexamples.
3. **Finite-volume Ward identities and Lieb–Robinson propagation.** Finite
   eigenbasis algebra connects double commutators, divided Peierls phases, and
   retarded current Laplace transforms. A distance-weighted moving-frame
   Grönwall argument proves finite-speed propagation in general $C^\ast$-algebras,
   and planar shell counting yields analytic continuation on a momentum disk.
4. **Half-disk barriers and logarithm-free tapered windows.** An exponential
   half-disk barrier and frequency-monotonicity bootstrap yield the abstract
   `LocalDisk` spatial estimates. For microscopic square tori, subtracting the
   tangent line of $e^{-\nu u}$ at $T = R/\nu$ yields relative-error short-time
   approximants whose differences sum geometrically across cutoffs $R = k$,
   eliminating all logarithmic losses (`momentum_no_log`, `hard_no_log`,
   `susceptibility_no_log`, `commutator_no_log`).
5. **Reverse propagation and density-only transport criteria.** Downward
   frequency induction propagates upper bounds from any `LongWave` momentum
   path back to the optical axis. Comparing moving density and optical measures
   on $[0, 1]$ proves $A_a(t) - B_a(t) \to 0$; an additive-subgroup argument
   for incommensurable log-dilations and a Laplace Tauberian theorem establish
   `two_three_criterion`, `density_rate_test`, `adjacent_limit`,
   `sampled_ratios`, and moving energy-window laws (`dynamic_band`,
   `hard_window_limit`, `integrated_weight`).
6. **Tilted-state box-charge concentration and additive plateaus.** Smooth
   layer ramps on isolated subsquares and exponential tilting of an exact zero
   eigenvector (bounded via a Schur row-sum estimate on the active remnant
   matrix) produce the $2 e^{-c r^3}$ deviation tail (`square_concentration`),
   while matrix functional calculus proves `additive_plateau`.
7. **Positive Peierls paths, block covariances, and Markov exclusions.**
   Second-order Duhamel expansion rules out elastic current transitions and
   connects Peierls characteristic curvatures to `corr`, proving inverse-square
   anticorrelation tails, divergence of $\sum k \lvert c_k \rvert$, exclusion
   of finite-state uniform $L^2$ Markov mixing, and an abstract random-phase
   realization.

## Repository layout

- [`Challenge.lean`](Challenge.lean) — self-contained Mathlib-only specification of all 110 model definitions and 82 comparison targets (996 lines, 76,815 bytes).
- [`Solution.lean`](Solution.lean) — public proof entry point exposing all 82 verified theorems in `Pinch`.
- [`Pinch/`](Pinch/) — 131 modules (`Pinch/Defs.lean` plus 130 proof modules), all reachable from `Solution.lean`.
- [`Axioms.lean`](Axioms.lean) — axiom audit printing `#print axioms` for all 82 comparison targets.
- [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml), [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) — Palomar Registry configuration, v0.4 metadata, citation metadata, and verbatim Apache-2.0 license.
- [`scripts/`](scripts/) — reproducible single-pass build and audit harness (`verify.sh`, `check.py`, `Interface.lean`), auxiliary downstream client checks (`Downstream.lean`, outside `comparator.json`), and dual-kernel Lake Comparator runner (`compare.sh`).
- [`docs/`](docs/) — mathematical proof guide ([`Proof.md`](docs/Proof.md)), topological module index ([`Modules.md`](docs/Modules.md)), verification report ([`Verification.md`](docs/Verification.md)), and saved verification logs ([`docs/verification/`](docs/verification/)).

## Verification and reproduction

This repository pins Lean `v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
and Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) via
[`lean-toolchain`](lean-toolchain), [`lakefile.toml`](lakefile.toml), and
[`lake-manifest.json`](lake-manifest.json). On a fresh checkout, fetch the
pinned Mathlib cache once and run the single-pass verification suite and
dual-kernel Lake Comparator check:

```sh
python3 -B scripts/check.py --manifest
lake exe cache get
VERIFY_JOBS=2 ./scripts/verify.sh
./scripts/compare.sh
```

`scripts/verify.sh` audits metadata, pins, license text, `module` headers,
file-size and line-count limits, prohibited tokens, and import-graph
reachability; performs a single clean build of `Challenge` and `Solution` (133
modules total: `Challenge`, `Solution`, and 131 `Pinch/` modules) from an empty
build directory; checks `Axioms.lean`, an automatically generated `Restated.lean`
(verifying all 110 definition bodies by `rfl` and all 82 independently restated
theorems from `Solution`), and [`scripts/Downstream.lean`](scripts/Downstream.lean)
in parallel (`VERIFY_JOBS=2`, single-threaded per Lean worker); and executes
[`scripts/Interface.lean`](scripts/Interface.lean) to audit every local kernel
declaration and compare all 110 model definitions and 82 targets.
`scripts/compare.sh` validates that [`comparator.json`](comparator.json) omits
`external_kernels` and runs `lake comparator` with both Lean's default kernel
and `con-ron --jobs=2 --verified` via a temporary configuration. Full measured
timings, resource footprints, dependency closures, and input fingerprints are
recorded in [`docs/Verification.md`](docs/Verification.md).

## Background references

The following references provide physical context for propagation bounds and
imaginary-time density and transport observables. No theorem or numerical value
from any external paper is assumed in the Lean proofs:

* **B. Nachtergaele, R. Sims, and A. Young (2018)**, *Lieb-Robinson bounds, the
  spectral flow, and stability of the spectral gap for lattice fermion systems*,
  Contemporary Mathematics **717**, 93–115
  ([arXiv:1705.08553v3](https://arxiv.org/abs/1705.08553v3), Theorem 3.1(i),
  Eq. (3.9)): background reference for Lieb–Robinson propagation bounds. Here
  finite-speed commutator bounds are proved directly for bounded skew-adjoint
  generators in a $C^\ast$-algebra.
* **T. Dornheim, Z. Moldabekov, P. Tolias, M. Böhme, and J. Vorberger (2023)**,
  *Physical insights from imaginary-time density–density correlation functions*,
  [arXiv:2209.02254v2](https://arxiv.org/abs/2209.02254v2) (Eq. (3)): physical
  context relating imaginary-time density correlators directly to Laplace
  transforms of the dynamical structure factor without analytic continuation.
* **Y. Onishi and L. Fu (2025)**, *Quantum weight: A fundamental property of
  quantum many-body systems*, Phys. Rev. Research **7**, 023158
  ([DOI](https://doi.org/10.1103/PhysRevResearch.7.023158),
  [arXiv:2406.06783v3](https://arxiv.org/abs/2406.06783v3), Section III,
  Eqs. (7)–(9)): physical background linking the long-wavelength static
  structure factor to inverse-frequency moments of optical conductivity via
  charge continuity.
* **R. Mondaini, K. Bouadim, T. Paiva, and R. R. dos Santos (2012)**,
  *Finite-size effects in transport data from Quantum Monte Carlo simulations*,
  Phys. Rev. B **85**, 125127
  ([DOI](https://doi.org/10.1103/PhysRevB.85.125127),
  [arXiv:1107.0230v3](https://arxiv.org/abs/1107.0230v3), Eqs. (8)–(10)):
  physical context contrasting finite-temperature imaginary-time transport
  estimators with exact zero-temperature Matsubara limits.

## Provenance, licensing, and Palomar preflight

This standalone Lean 4.36.0 repository is authored and maintained by Kou Misaki
(Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066))
and released under the [Apache License, Version 2.0](LICENSE). Under the
author's research direction and specification review, OpenAI Codex designed and
implemented the Lean proofs, verification scripts, and documentation. The
independent specification layout and local verification harness were adapted
from the author's companion Apache-2.0 repositories
[`cubic-bose-hubbard-bec-lean`](https://github.com/takkyu2/cubic-bose-hubbard-bec-lean)
and [`mott-cycles-3d-lean`](https://github.com/takkyu2/mott-cycles-3d-lean).
The local checks recorded in [`docs/Verification.md`](docs/Verification.md)
constitute a local self-assessment and do not constitute independent peer
review.

Citation metadata is provided in [`CITATION.cff`](CITATION.cff), and
[`formalization.yaml`](formalization.yaml) follows Palomar's v0.4 layout. The
manual GitHub Actions workflow
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml)
invokes `PalomarRegistry/PalomarSubmission` on `palomar-standard-v1` to run a
mechanical preflight prior to registry submission (which requires the
repository to be public).
