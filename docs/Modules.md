# Proof Module Index

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Verification](Verification.md)

The public entry points are [`Challenge.lean`](../Challenge.lean) and
[`Solution.lean`](../Solution.lean). The table below lists all 131 modules
under [`Pinch/`](../Pinch/) in topological order so that every module's direct
dependencies appear before it. Together they total 14,103 physical
lines, and all 131 modules are reachable from [`Solution.lean`](../Solution.lean)
to prove the 81 comparison targets. Auxiliary verification drivers reside in
[`Axioms.lean`](../Axioms.lean), [`scripts/Interface.lean`](../scripts/Interface.lean),
and [`scripts/Downstream.lean`](../scripts/Downstream.lean).

## Dependency-ordered module summary

| # | Module | Lines | Direct `Pinch` dependencies | Mathematical role |
| ---: | --- | ---: | --- | --- |
| 1 | [Barrier](../Pinch/Barrier.lean) | 140 | *(Mathlib only)* | Exponential half-disk barrier converting real-axis bounds to complex momentum bounds and quadratic variation |
| 2 | [Defs](../Pinch/Defs.lean) | 415 | *(Mathlib only)* | Standalone copy of all 109 public model, observable, and predicate definitions in the Pinch namespace |
| 3 | [UnitForms](../Pinch/UnitForms.lean) | 170 | *(Mathlib only)* | Bounded real linear functionals on the unit interval and polynomial-approximation convergence |
| 4 | [Basic](../Pinch/Basic.lean) | 140 | [Defs](../Pinch/Defs.lean) | Kubo slope kernel J(r), cumulative optical mass bounds, and ultraviolet integrability |
| 5 | [Compactness](../Pinch/Compactness.lean) | 81 | [Defs](../Pinch/Defs.lean) | Schwarz-family equicontinuity and passage to an even analytic disk limit along varying grid points |
| 6 | [Evolution](../Pinch/Evolution.lean) | 74 | [Defs](../Pinch/Defs.lean) | Heisenberg conjugation isometries, ODE identities, and moving-frame commutator derivatives |
| 7 | [Square](../Pinch/Square.lean) | 42 | [Defs](../Pinch/Defs.lean) | Periodic taxicab distance metrics and disjoint-support geometry on the square torus Cell L |
| 8 | [Vertex](../Pinch/Vertex.lean) | 113 | [Defs](../Pinch/Defs.lean) | Analytic plane-wave phases, divided Peierls phases, and complex-momentum derivative bounds |
| 9 | [WeightedBarrier](../Pinch/WeightedBarrier.lean) | 154 | [Barrier](../Pinch/Barrier.lean) | Weighted upper half-disk barrier dividing by ν − i z for logarithm-free momentum variation |
| 10 | [Dyadic](../Pinch/Dyadic.lean) | 132 | [Basic](../Pinch/Basic.lean) | Iterated dyadic optical inequalities equating two-sided J(r) bounds with linear cumulative mass |
| 11 | [Range](../Pinch/Range.lean) | 118 | [Evolution](../Pinch/Evolution.lean) | Distance-weighted Grönwall proof of finite-speed Lieb–Robinson commutator bounds in C*-algebras |
| 12 | [Shells](../Pinch/Shells.lean) | 77 | [Square](../Pinch/Square.lean) | Injective shell encoding and linear planar counting bounds on periodic square tori |
| 13 | [Tensor](../Pinch/Tensor.lean) | 109 | [Square](../Pinch/Square.lean) | Support locality, disjoint-support commutativity, and matrix gluing on tensor-product configurations |
| 14 | [UV](../Pinch/UV.lean) | 52 | [Basic](../Pinch/Basic.lean) | Characterization of Optical μ via finite infrared mass and integrable ultraviolet inverse energy |
| 15 | [Wave](../Pinch/Wave.lean) | 78 | [Square](../Pinch/Square.lean), [Vertex](../Pinch/Vertex.lean) | Allowed torus Fourier wave numbers, downward snapping, and periodic phase-wrapping identities |
| 16 | [Atom](../Pinch/Atom.lean) | 97 | [Dyadic](../Pinch/Dyadic.lean) | Zero-frequency limit F_ν(0) → D and equivalence of BM4 with zero Drude weight and linear mass |
| 17 | [CellNorm](../Pinch/CellNorm.lean) | 74 | [Tensor](../Pinch/Tensor.lean), [Evolution](../Pinch/Evolution.lean), [Shells](../Pinch/Shells.lean) | Uniform operator-norm bounds on site charges and local bond currents under CellTerms |
| 18 | [CellLR](../Pinch/CellLR.lean) | 75 | [CellNorm](../Pinch/CellNorm.lean) | Derivation of finite-speed PairLocal generator embeddings for square-torus CellTerms |
| 19 | [Depth](../Pinch/Depth.lean) | 78 | [CellNorm](../Pinch/CellNorm.lean) | Subsquare depth functions, Lipschitz layer coordinates, and per-layer charge bounds |
| 20 | [Drude](../Pinch/Drude.lean) | 101 | [UV](../Pinch/UV.lean), [Atom](../Pinch/Atom.lean) | Extended-real BM4 equivalence, zero-frequency atom splitting, and weak-limit optical collapse |
| 21 | [Resolvent](../Pinch/Resolvent.lean) | 236 | [Atom](../Pinch/Atom.lean) | Compactification z = 1/(1 + (E/r)²) and polynomial approximation for rescaled resolvent tests |
| 22 | [CellSupport](../Pinch/CellSupport.lean) | 57 | [CellLR](../Pinch/CellLR.lean), [Wave](../Pinch/Wave.lean) | Verification of local charge-conservation support hypotheses for square-torus Fourier densities |
| 23 | [LayerSums](../Pinch/LayerSums.lean) | 82 | [Depth](../Pinch/Depth.lean) | Row-sum norm estimates for transitions moving charge across subsquare depth layers |
| 24 | [Weak](../Pinch/Weak.lean) | 235 | [Resolvent](../Pinch/Resolvent.lean) | Recovery of cumulative mass and compactly supported weak scaling from compactified tests |
| 25 | [Active](../Pinch/Active.lean) | 63 | [LayerSums](../Pinch/LayerSums.lean) | Counting active local terms near a depth layer to bound layer-changing transition rows |
| 26 | [Layer](../Pinch/Layer.lean) | 153 | [Weak](../Pinch/Weak.lean) | Tonelli interchange for nonnegative kernels and Abelian recovery of Matsubara slope limits |
| 27 | [Band](../Pinch/Band.lean) | 124 | [Layer](../Pinch/Layer.lean) | Single-band equivalence for BM4 and fixed-band convergence by geometric scaling |
| 28 | [BoxLayers](../Pinch/BoxLayers.lean) | 82 | [Active](../Pinch/Active.lean) | Construction of the abstract Layers decomposition for square-torus CellTerms |
| 29 | [Fourier](../Pinch/Fourier.lean) | 129 | [Layer](../Pinch/Layer.lean) | Fourier-inversion evaluation of the cosine-to-exponential integral in the Peierls pulse kernel |
| 30 | [Spectral](../Pinch/Spectral.lean) | 128 | [Layer](../Pinch/Layer.lean) | Frequency sum rule ∫ χ dν = π S(p), Ward monotonicity, and high-energy static bounds |
| 31 | [Cauchy](../Pinch/Cauchy.lean) | 62 | [Spectral](../Pinch/Spectral.lean) | Weighted Cauchy–Schwarz inequalities for spectral overlaps and finite static susceptibility |
| 32 | [CutTensor](../Pinch/CutTensor.lean) | 78 | [BoxLayers](../Pinch/BoxLayers.lean) | Factorization and relabeling of tensor-product configurations across subsquare boundaries |
| 33 | [Discrete](../Pinch/Discrete.lean) | 218 | [Band](../Pinch/Band.lean), [UV](../Pinch/UV.lean) | Dyadic and reciprocal-integer quantized atomic optical measures and band/slope behavior |
| 34 | [Kubo](../Pinch/Kubo.lean) | 108 | [Spectral](../Pinch/Spectral.lean), [UV](../Pinch/UV.lean), [Band](../Pinch/Band.lean) | Passivity and optical representation K = staticX j, dλ = π dj/E from pinched current response |
| 35 | [Local](../Pinch/Local.lean) | 125 | [Barrier](../Pinch/Barrier.lean), [Spectral](../Pinch/Spectral.lean) | Combining the half-disk barrier with frequency monotonicity on a scaled momentum disk |
| 36 | [Pulse](../Pinch/Pulse.lean) | 135 | [Fourier](../Pinch/Fourier.lean) | Joint integrability and Fubini proof of the pulse identity pulse μ D t = W μ D t |
| 37 | [Taper](../Pinch/Taper.lean) | 126 | [Spectral](../Pinch/Spectral.lean) | Tangent-subtracted short-time cutoff window h_R(u) with uniform relative spectral error |
| 38 | [Bootstrap](../Pinch/Bootstrap.lean) | 134 | [Local](../Pinch/Local.lean) | Iterative frequency-monotonicity bootstrap proving finite_momentum from LocalDisk |
| 39 | [Cutoff](../Pinch/Cutoff.lean) | 142 | [Pulse](../Pinch/Pulse.lean) | Sharp infrared cutoff comparison $\lvert W(1/r) - (2/\pi) \int_r^\infty F_\nu(0)/\nu^2\thinspace d\nu \rvert \le 2 F_r(0)/r$ |
| 40 | [Probe](../Pinch/Probe.lean) | 83 | [Cauchy](../Pinch/Cauchy.lean) | Positive-energy projected commutator inequality and zero-energy elastic counterexample |
| 41 | [PureAtoms](../Pinch/PureAtoms.lean) | 34 | [Discrete](../Pinch/Discrete.lean) | Countable support and singularity to Lebesgue measure for the dyadic and reciprocal examples |
| 42 | [Retarded](../Pinch/Retarded.lean) | 74 | [Local](../Pinch/Local.lean) | Exponential time decay and geometric shell bounds for retarded commutator channels |
| 43 | [Worldline](../Pinch/Worldline.lean) | 127 | [Pulse](../Pinch/Pulse.lean) | Centered characteristic curvature, interval variance, and polarization for block covariances |
| 44 | [Cone](../Pinch/Cone.lean) | 115 | [Retarded](../Pinch/Retarded.lean) | Summing retarded shell expansions on the cone $\lvert p \rvert \le a \nu$ into analytic functions to prove cone_to_disk |
| 45 | [Frequency](../Pinch/Frequency.lean) | 73 | [Worldline](../Pinch/Worldline.lean) | Spectral amplitude and phase-power measurability for abstract random-phase processes |
| 46 | [Lines](../Pinch/Lines.lean) | 57 | [Probe](../Pinch/Probe.lean) | Finite-volume positive-energy spectral measures and trace identities in an eigenbasis |
| 47 | [Log](../Pinch/Log.lean) | 179 | [Cutoff](../Pinch/Cutoff.lean) | Logarithmic pulse bounds with uniform endpoints, limit envelopes, and strong-limit slopes |
| 48 | [Moment](../Pinch/Moment.lean) | 106 | [Worldline](../Pinch/Worldline.lean), [Band](../Pinch/Band.lean) | Exponentially damped first-moment kernel u exp(−u) for lag-covariance asymptotics |
| 49 | [Winding](../Pinch/Winding.lean) | 103 | [Worldline](../Pinch/Worldline.lean) | Periodic thermal-circle winding identity and free-energy curvature full_circle |
| 50 | [BoxKernel](../Pinch/BoxKernel.lean) | 66 | [Cone](../Pinch/Cone.lean), [Range](../Pinch/Range.lean), [Compactness](../Pinch/Compactness.lean) | Passage from finite-volume short-range generators (BoxLimit) to LocalDisk (operator_disk) |
| 51 | [Dini](../Pinch/Dini.lean) | 123 | [Log](../Pinch/Log.lean) | Exact logarithmic endpoint coefficients under Dini-integrable slope remainders (integrable_envelopes) |
| 52 | [Endpoint](../Pinch/Endpoint.lean) | 254 | [Log](../Pinch/Log.lean), [UV](../Pinch/UV.lean) | Slowly varying density counterexamples with ± log log τ remainders and density_sufficient |
| 53 | [RandomPhase](../Pinch/RandomPhase.lean) | 70 | [Frequency](../Pinch/Frequency.lean) | Haar-phase randomization, second-moment matching, and measure-preserving time shifts |
| 54 | [Structure](../Pinch/Structure.lean) | 157 | [Bootstrap](../Pinch/Bootstrap.lean), [Log](../Pinch/Log.lean) | Integration of χ from p ℓ_p³ upward to prove density_pinch and equal-time lower bounds |
| 55 | [Tail](../Pinch/Tail.lean) | 142 | [Moment](../Pinch/Moment.lean) | Asymptotic inverse-square bounds −c_k ≍ k⁻² and slope-limit coefficient k² c_k → −σ/π |
| 56 | [Ward](../Pinch/Ward.lean) | 84 | [Lines](../Pinch/Lines.lean) | Finite-volume continuity-equation current amplitudes and the longitudinal Ward identity |
| 57 | [Commutator](../Pinch/Commutator.lean) | 106 | [Ward](../Pinch/Ward.lean) | Finite-volume double-commutator f-sum rule and Schur row-sum quadratic form bounds |
| 58 | [Process](../Pinch/Process.lean) | 93 | [RandomPhase](../Pinch/RandomPhase.lean) | Construction of a stationary real increment process realizing any admissible pulse (realize_response) |
| 59 | [Scaling](../Pinch/Scaling.lean) | 80 | [Structure](../Pinch/Structure.lean) | Evaluation of Ward response along power-law rays ν = p^d in the infrared cone |
| 60 | [Static](../Pinch/Static.lean) | 112 | [Structure](../Pinch/Structure.lean) | High-energy static susceptibility bounds and soft-mode lower bounds (static_pinch) |
| 61 | [Sum](../Pinch/Sum.lean) | 150 | [Tail](../Pinch/Tail.lean) | Block-covariance nonpositivity, finite variance sum, sum rule, and first-moment divergence |
| 62 | [Bulk](../Pinch/Bulk.lean) | 59 | [Sum](../Pinch/Sum.lean) | Thermodynamic variance and covariance limits across varying finite-volume probability spaces |
| 63 | [Dynamic](../Pinch/Dynamic.lean) | 108 | [Scaling](../Pinch/Scaling.lean) | Two-ray scaling proof forcing dynamic exponent z = 2 and fixing y Φ(y) (dynamic_exponent) |
| 64 | [Exclusion](../Pinch/Exclusion.lean) | 80 | [Static](../Pinch/Static.lean), [Probe](../Pinch/Probe.lean) | Probe-moment exclusion bound under LocalDisk and BM4 (probe_pinch) |
| 65 | [Moves](../Pinch/Moves.lean) | 68 | [Commutator](../Pinch/Commutator.lean) | Finite-volume first-moment bound m₁ ≤ C R² p² under LocalMoves (local_sum_rule) |
| 66 | [Soft](../Pinch/Soft.lean) | 71 | [Static](../Pinch/Static.lean) | Extended nonnegative static susceptibility splitting and tolerance concentration (susceptibility_scale) |
| 67 | [Tilt](../Pinch/Tilt.lean) | 121 | [Commutator](../Pinch/Commutator.lean) | Exponential tilting of an exact zero eigenvector with a Schur row-sum remnant energy bound |
| 68 | [AllLag](../Pinch/AllLag.lean) | 57 | [Bulk](../Pinch/Bulk.lean) | Monotonicity of −c_k and two-sided k⁻² bounds across all positive lags k ≥ 1 |
| 69 | [Characteristic](../Pinch/Characteristic.lean) | 67 | [Bulk](../Pinch/Bulk.lean) | Real-part centered cosine characteristic function and second-derivative variance identity |
| 70 | [Chernoff](../Pinch/Chernoff.lean) | 93 | [Tilt](../Pinch/Tilt.lean) | Exponential Markov inequality from tilted ground-state expectations for box-charge tails |
| 71 | [Markov](../Pinch/Markov.lean) | 83 | [Bulk](../Pinch/Bulk.lean) | Uniform L² contraction bounds for finite-state stationary Markov edge increments excluding BM4 |
| 72 | [Thermodynamic](../Pinch/Thermodynamic.lean) | 118 | [Moves](../Pinch/Moves.lean) | Fatou and weak-convergence transfer of uniform first-moment bounds (bulk_sum_rule) |
| 73 | [Pressure](../Pinch/Pressure.lean) | 106 | [Chernoff](../Pinch/Chernoff.lean) | Box-charge deviation bounds from one-sided pressure derivatives (coexistence_tails, charge_concentration) |
| 74 | [CutBox](../Pinch/CutBox.lean) | 59 | [Pressure](../Pinch/Pressure.lean) | Separating interior and exterior trial energies across a boundary cut |
| 75 | [Smooth](../Pinch/Smooth.lean) | 136 | [CutBox](../Pinch/CutBox.lean) | Smooth linear layer ramps bridging Layers and SeparatedBoxes to cubic exponential tails |
| 76 | [Penalty](../Pinch/Penalty.lean) | 139 | [Smooth](../Pinch/Smooth.lean) | Hermitian spectral-representation and quadratic-form linearity helpers used by EnergyFloor and MatrixProbe (plus internal plateau lemma) |
| 77 | [EnergyFloor](../Pinch/EnergyFloor.lean) | 90 | [Penalty](../Pinch/Penalty.lean) | Rayleigh-quotient energy minimization and normalized ground-state extraction |
| 78 | [MatrixProbe](../Pinch/MatrixProbe.lean) | 73 | [Penalty](../Pinch/Penalty.lean) | Existence of Eigenbox and finite-volume elastic-subtracted commutator bound (matrix_commutator) |
| 79 | [Lehmann](../Pinch/Lehmann.lean) | 89 | [MatrixProbe](../Pinch/MatrixProbe.lean), [Evolution](../Pinch/Evolution.lean) | Time-dependent matrix expectations in an energy eigenbasis for retarded commutators |
| 80 | [Partition](../Pinch/Partition.lean) | 95 | [CutTensor](../Pinch/CutTensor.lean), [EnergyFloor](../Pinch/EnergyFloor.lean) | Splitting CellTerms into interior, exterior, and O(r) boundary-crossing interaction terms |
| 81 | [Laplace](../Pinch/Laplace.lean) | 95 | [Lehmann](../Pinch/Lehmann.lean) | Evaluation of the retarded current Laplace transform as −χ(iν) (lehmann_transform) |
| 82 | [Separate](../Pinch/Separate.lean) | 76 | [Partition](../Pinch/Partition.lean) | Construction of simultaneous zero-field product trials for separated interior and exterior boxes |
| 83 | [GroundCut](../Pinch/GroundCut.lean) | 71 | [Separate](../Pinch/Separate.lean) | Assembly of SeparatedBoxes and Layers for CellTerms to prove square_concentration |
| 84 | [State](../Pinch/State.lean) | 43 | [Laplace](../Pinch/Laplace.lean) | Bounded linear ground-state expectation functionals on matrix C*-algebras |
| 85 | [Pair](../Pinch/Pair.lean) | 75 | [State](../Pinch/State.lean), [Vertex](../Pinch/Vertex.lean) | Fourier pair expansion of symmetrized retarded current commutators |
| 86 | [Support](../Pinch/Support.lean) | 101 | [Pair](../Pinch/Pair.lean) | Local charge-conservation algebraic reductions for double commutators and phase differences |
| 87 | [Contact](../Pinch/Contact.lean) | 77 | [Support](../Pinch/Support.lean) | Exact identification of the diamagnetic contact term and bond-current double commutators |
| 88 | [Duhamel](../Pinch/Duhamel.lean) | 125 | [Support](../Pinch/Support.lean), [Bulk](../Pinch/Bulk.lean) | Second-order Duhamel expansion of Peierls-twisted matrix exponentials at zero twist |
| 89 | [CellPlanar](../Pinch/CellPlanar.lean) | 77 | [CellSupport](../Pinch/CellSupport.lean), [Contact](../Pinch/Contact.lean) | Planar shell-counting and diamagnetic contact bounds for square-torus CellTerms |
| 90 | [Difference](../Pinch/Difference.lean) | 102 | [Duhamel](../Pinch/Duhamel.lean), [Characteristic](../Pinch/Characteristic.lean) | Second-derivative variance identity relating tilted channel evolution to current amplitudes |
| 91 | [Peierls](../Pinch/Peierls.lean) | 64 | [Contact](../Pinch/Contact.lean) | Finite-volume Peierls response identity contact + retarded current = ward (peierls_response) |
| 92 | [Window](../Pinch/Window.lean) | 67 | [Duhamel](../Pinch/Duhamel.lean) | Continuous bounded even Duhamel pair kernel for finite-time variance integrals |
| 93 | [Passivity](../Pinch/Passivity.lean) | 101 | [Window](../Pinch/Window.lean), [Kubo](../Pinch/Kubo.lean) | Elimination of collapsed zero-energy current atoms in weak limits and Drude nonnegativity |
| 94 | [Planar](../Pinch/Planar.lean) | 80 | [Peierls](../Pinch/Peierls.lean), [BoxKernel](../Pinch/BoxKernel.lean) | Assembly of finite-volume retarded channel expansions from planar shell and pair-locality bounds |
| 95 | [Transition](../Pinch/Transition.lean) | 62 | [Difference](../Pinch/Difference.lean), [Window](../Pinch/Window.lean) | Level-by-level transition formula equating Duhamel window integrals to twisted-evolution curvature |
| 96 | [Grid](../Pinch/Grid.lean) | 65 | [Planar](../Pinch/Planar.lean) | Complex momentum continuation of finite-volume torus responses with uniform disk estimates |
| 97 | [PathBox](../Pinch/PathBox.lean) | 71 | [Transition](../Pinch/Transition.lean), [Passivity](../Pinch/Passivity.lean) | Thermodynamic variance, covariance, and optical limits from finite-volume PathBox laws (peierls_paths) |
| 98 | [Channels](../Pinch/Channels.lean) | 100 | [PathBox](../Pinch/PathBox.lean), [Contact](../Pinch/Contact.lean), [Lines](../Pinch/Lines.lean) | Decomposition of Peierls-twisted square-torus terms into jump channels matching contact and current |
| 99 | [Torus](../Pinch/Torus.lean) | 77 | [Grid](../Pinch/Grid.lean), [Kubo](../Pinch/Kubo.lean), [Thermodynamic](../Pinch/Thermodynamic.lean) | Extension of finite-volume Torus responses into BoxKernel families |
| 100 | [Closed](../Pinch/Closed.lean) | 100 | [Torus](../Pinch/Torus.lean) | Assembly of optical representation, first-moment bounds, and LocalDisk from ClosedSystem |
| 101 | [NoElastic](../Pinch/NoElastic.lean) | 77 | [Channels](../Pinch/Channels.lean) | Elimination of finite-volume zero-energy current transitions via arbitrarily long positive pulses |
| 102 | [CellSpectral](../Pinch/CellSpectral.lean) | 75 | [CellPlanar](../Pinch/CellPlanar.lean), [Closed](../Pinch/Closed.lean) | Reflection symmetry and reduction of SquareBox to finite-volume Torus systems |
| 103 | [WindowWard](../Pinch/WindowWard.lean) | 110 | [Taper](../Pinch/Taper.lean), [Closed](../Pinch/Closed.lean) | Tapered finite-time Ward identity and uniform relative spectral error on finite tori |
| 104 | [ShortTime](../Pinch/ShortTime.lean) | 108 | [WindowWard](../Pinch/WindowWard.lean) | Uniform complex-disk bounds on tapered short-time approximants of torus responses |
| 105 | [SquareLimit](../Pinch/SquareLimit.lean) | 39 | [CellSpectral](../Pinch/CellSpectral.lean) | Thermodynamic reduction of SquareLimit to ClosedSystem (square_to_closed) |
| 106 | [CutBoxResponse](../Pinch/CutBoxResponse.lean) | 69 | [ShortTime](../Pinch/ShortTime.lean) | Uniform window-budget construction for finite-volume tapered torus approximants |
| 107 | [PulsedSquare](../Pinch/PulsedSquare.lean) | 80 | [NoElastic](../Pinch/NoElastic.lean), [SquareLimit](../Pinch/SquareLimit.lean), [AllLag](../Pinch/AllLag.lean) | Combined square-torus spatial and positive-path covariance theorem (square_paths) |
| 108 | [Continuum](../Pinch/Continuum.lean) | 80 | [CutBoxResponse](../Pinch/CutBoxResponse.lean) | First-moment bounds and bulk continuity Y_ν(p) → Y_ν(0) at p = 0 without optical bounds |
| 109 | [Comparison](../Pinch/Comparison.lean) | 121 | [Continuum](../Pinch/Continuum.lean) | Fixed-radius complex-disk approximant families (AxisSystem) for closed and square-torus limits |
| 110 | [Increment](../Pinch/Increment.lean) | 174 | [WeightedBarrier](../Pinch/WeightedBarrier.lean), [Comparison](../Pinch/Comparison.lean) | Summing weighted half-disk increments across cutoffs to prove logarithm-free quadratic momentum control |
| 111 | [Propagation](../Pinch/Propagation.lean) | 181 | [Increment](../Pinch/Increment.lean) | Downward frequency induction propagating upper bounds from moving paths to the optical axis |
| 112 | [Probes](../Pinch/Probes.lean) | 135 | [Propagation](../Pinch/Propagation.lean), [Kubo](../Pinch/Kubo.lean), [SquareLimit](../Pinch/SquareLimit.lean) | Zero Drude weight and optical representation from UpperAt alone (square_upper) |
| 113 | [HardScale](../Pinch/HardScale.lean) | 74 | [Probes](../Pinch/Probes.lean) | Logarithm-free extension of Y_ν(p) ≤ M(ν + p) to all ν > 0 and high-energy decay (hard_no_log) |
| 114 | [Sampling](../Pinch/Sampling.lean) | 197 | [Probes](../Pinch/Probes.lean) | Two-sided filter comparisons between positive tests I_g(p, t) and the Matsubara response |
| 115 | [SharpStatic](../Pinch/SharpStatic.lean) | 101 | [HardScale](../Pinch/HardScale.lean), [Soft](../Pinch/Soft.lean), [Probe](../Pinch/Probe.lean) | Logarithm-free static concentration (susceptibility_no_log) and probe exclusion (commutator_no_log) |
| 116 | [TimeFilters](../Pinch/TimeFilters.lean) | 144 | [Sampling](../Pinch/Sampling.lean) | Instantiation of positive filters for densityRatio and densityRate (density_ratio_bounds) |
| 117 | [MovingTest](../Pinch/MovingTest.lean) | 134 | [TimeFilters](../Pinch/TimeFilters.lean), [UnitForms](../Pinch/UnitForms.lean) | Compactified comparison of moving density weights and zero-momentum optical weights (moving_weak) |
| 118 | [Ballistic](../Pinch/Ballistic.lean) | 231 | [HardScale](../Pinch/HardScale.lean), [MovingTest](../Pinch/MovingTest.lean), [Log](../Pinch/Log.lean) | Uniform high-energy comparison S_p([r, ∞))/p² = W(1/r)/2 + O(1) across 0 < p ≤ r |
| 119 | [HeatTransform](../Pinch/HeatTransform.lean) | 138 | [MovingTest](../Pinch/MovingTest.lean) | Elementary Laplace Tauberian equivalence t L(t) → σ ⇔ F_r(0)/r → σ (optical_laplace) |
| 120 | [Thresholds](../Pinch/Thresholds.lean) | 210 | [MovingTest](../Pinch/MovingTest.lean) | Continuous step-ramp approximations for moving energy windows and inverse-square tails |
| 121 | [EnergyWindows](../Pinch/EnergyWindows.lean) | 136 | [Thresholds](../Pinch/Thresholds.lean) | Moving-window density and inverse-moment limits (dynamic_band, hard_window_limit) |
| 122 | [HeatRate](../Pinch/HeatRate.lean) | 77 | [HeatTransform](../Pinch/HeatTransform.lean) | Fixed-momentum time differentiation and rate-test equivalences (density_derivative, density_rate_test) |
| 123 | [TimeSlope](../Pinch/TimeSlope.lean) | 108 | [HeatRate](../Pinch/HeatRate.lean) | Differentiation H' = L and log-axis mean-value chord bounds for optical pulse ratios |
| 124 | [TwoDilations](../Pinch/TwoDilations.lean) | 132 | [TimeSlope](../Pinch/TimeSlope.lean) | Dense additive subgroup of convergent log-steps proving optical_dilations and irrationality of log 2 / log 3 |
| 125 | [DensityCriterion](../Pinch/DensityCriterion.lean) | 51 | [TwoDilations](../Pinch/TwoDilations.lean) | Combining moving comparisons with two dilations to prove two_time_ratios and two_three_criterion |
| 126 | [DyadTime](../Pinch/DyadTime.lean) | 95 | [DensityCriterion](../Pinch/DensityCriterion.lean), [PureAtoms](../Pinch/PureAtoms.lean) | Exact telescoping of B_2 and divergence of B_3 on the dyadic measure (single_ratio_counterexample) |
| 127 | [TimeMesh](../Pinch/TimeMesh.lean) | 125 | [DensityCriterion](../Pinch/DensityCriterion.lean) | Piecewise comparison of consecutive uniform-mesh differences D_n with t L_p(t) |
| 128 | [Adjacent](../Pinch/Adjacent.lean) | 133 | [TimeMesh](../Pinch/TimeMesh.lean) | Uniform-mesh adjacent-difference criteria for BM4 and slope limits (adjacent_bounds, adjacent_limit) |
| 129 | [FineGrid](../Pinch/FineGrid.lean) | 84 | [Adjacent](../Pinch/Adjacent.lean) | Selection of preceding grid times T_{i(t)} ≤ t with T_{i(t)}/t → 1 for irregular observation grids |
| 130 | [Observables](../Pinch/Observables.lean) | 61 | [Adjacent](../Pinch/Adjacent.lean), [DyadTime](../Pinch/DyadTime.lean), [SharpStatic](../Pinch/SharpStatic.lean), [Ballistic](../Pinch/Ballistic.lean), [EnergyWindows](../Pinch/EnergyWindows.lean) | Assembly of density_filter, moving_weak, and momentum_no_log on SquareLimit |
| 131 | [GridRatios](../Pinch/GridRatios.lean) | 157 | [FineGrid](../Pinch/FineGrid.lean) | Interpolation error bounds and general grid-ratio equivalences (sampled_ratios) |
