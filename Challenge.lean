module

public import Mathlib

/-!
# Master Pinch necessary conditions for two-dimensional U(1) Bose metals

This module specifies the observables and comparison targets along one
longitudinal axis in a zero-temperature thermodynamic limit. Here D denotes
the Drude coefficient (with two-sided delta weight π D), frequencies and
energies share fixed microscopic units, and no optical density is assumed.
-/

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

/-- Admissibility predicate for a regular optical measure μ on (0, ∞) with integrable (1 + E)⁻¹. -/
def Optical (μ : Measure ℝ) : Prop := (∀ᵐ E ∂μ, 0 < E) ∧ Integrable (fun E => 1 / (1 + E)) μ
/-- Cumulative optical weight μ((0, x]) on positive frequencies up to x. -/
def mass (μ : Measure ℝ) (x : ℝ) := μ.real (Ioc 0 x)
/-- Zero-momentum Matsubara response F_ν(0) for regular measure μ and Drude weight D. -/
def F (μ : Measure ℝ) (D ν : ℝ) := D + 2 / π * ∫ E, ν^2 / (E^2 + ν^2) ∂μ
/-- Rectangular Peierls pulse response in continuous imaginary time t ≥ 0. -/
def pulse (μ : Measure ℝ) (D t : ℝ) := 2 / π * ∫ ν in Ioi (0 : ℝ), (1 - cos (ν*t)) * F μ D ν / ν^2
/-- Energy-representation formula for the imaginary-time displacement at t ≥ 0. -/
def W (μ : Measure ℝ) (D t : ℝ) := D*t + 2 / π * ∫ E, (1 - exp (-(t*E))) / E ∂μ
/-- Predicate asserting uniform positive lower and finite upper bounds on f as r ↓ 0. -/
def Pinched (f : ℝ → ℝ) : Prop := ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), c ≤ f r ∧ f r ≤ C
/-- Two-sided positive infrared bounds on the Matsubara ratio F_r(0) / r as r ↓ 0. -/
def BM4 (μ : Measure ℝ) (D : ℝ) := Pinched fun r => F μ D r / r
/-- Mean optical weight per unit frequency on the rescaled band (a r, b r] for 0 ≤ a < b. -/
def Band (μ : Measure ℝ) (a b r : ℝ) := μ.real (Ioc (a*r) (b*r)) / ((b-a)*r)
/-- Asymptotic lower and upper envelope bounds on F_r(0) / r with arbitrary positive slack. -/
def Envelope (μ : Measure ℝ) (l u : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), l - ε ≤ F μ 0 r / r ∧ F μ 0 r / r ≤ u + ε
/-- Upper energy cutoff e⁻² used in the unbounded logarithmic-remainder examples. -/
def edge := Real.exp (-2)
/-- Slowly varying logarithmic correction 1 + a / (-log E) to a constant density on (0, edge]. -/
def slow (a E : ℝ) := 1 + a / (- Real.log E)
/-- Optical measure given by Lebesgue measure weighted by slow a and restricted to (0, edge]. -/
def exampleWeight (a : ℝ) := (volume.restrict (Ioc 0 edge)).withDensity (fun E => ENNReal.ofReal (slow a E))

open ProbabilityTheory
/-- Negative second derivative at zero of the real part of the centered characteristic function of Y. -/
def curvature {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (Y : Ω → ℝ) :=
  -(iteratedDeriv 2 (charFun (ρ.map (fun ω => Y ω - ∫ v, Y v ∂ρ))) 0).re
/-- Square integrability of each X_k together with stationarity of single-interval increment laws. -/
def stationary {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (X : ℕ → Ω → ℝ) :=
  (∀ k, MemLp (X k) 2 ρ) ∧ ∀ k n, IdentDistrib (X (n+k) - X k) (X n - X 0) ρ ρ
/-- Condition that the centered characteristic curvature of each n-block increment equals pulse μ D (n Δ). -/
def matchesPulse {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (X : ℕ → Ω → ℝ) (μ : Measure ℝ) (D Δ : ℝ) :=
  ∀ n : ℕ, curvature ρ (X n - X 0) = pulse μ D (n*Δ)
/-- Covariance between the initial unit-block increment and the increment starting at index k. -/
def blockCov {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (X : ℕ → Ω → ℝ) (k : ℕ) := covariance (X 1 - X 0) (X (k+1) - X k) ρ
/-- Spectral lag-k correlation formula, equal to blockCov whenever a positive path law matches the pulse. -/
def corr (μ : Measure ℝ) (D Δ : ℝ) (k : ℕ) :=
  if k = 0 then W μ D Δ else
    -(1/π * ∫ E, exp (-(↑(k-1)*Δ*E)) * (1-exp (-(Δ*E)))^2 / E ∂μ)
/-- Admissibility predicate for a finite inelastic density measure on (0, ∞) with finite first moment. -/
def Inelastic (s : Measure ℝ) := (∀ᵐ E ∂s, 0 < E) ∧ IsFiniteMeasure s ∧ Integrable (fun E => E) s
/-- Total inelastic spectral weight s(ℝ) of a finite density measure. -/
def S0 (s : Measure ℝ) := s.real univ
/-- Twice the first energy moment of a density spectral measure. -/
def m1 (s : Measure ℝ) := 2 * ∫ E, E ∂s
/-- Real-valued static susceptibility 2 ∫ E⁻¹ ds when E⁻¹ is integrable (see extX for the extended version). -/
def staticX (s : Measure ℝ) := 2 * ∫ E, 1/E ∂s
/-- High-energy static susceptibility contribution from energies E ≥ b for b > 0. -/
def hardX (s : Measure ℝ) (b : ℝ) := 2 * ∫ E in Ici b, 1/E ∂s
/-- Imaginary-frequency density susceptibility 2 ∫ E / (ν² + E²) ds at Matsubara frequency ν. -/
def chi (s : Measure ℝ) (ν : ℝ) := 2 * ∫ E, E/(ν^2+E^2) ∂s
/-- Longitudinal response ν² χ(iν) / p² at nonzero momentum p obtained from charge continuity. -/
def ward (s : Measure ℝ) (p ν : ℝ) := ν^2 * chi s ν / p^2

open scoped ComplexConjugate
/-- Pushforward spectral measure of the squared modulus of A restricted to strictly positive energies. -/
def spectrum {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) (E : Ω → ℝ) (A : Ω → ℂ) :=
  ((m.restrict {x | 0 < E x}).withDensity (fun x => ↑(‖A x‖₊^2))).map E
/-- Twice the imaginary part of the spectral overlap ∫ conj(A) B dm. -/
def comm {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) (A B : Ω → ℂ) := 2 * ∫ x, (conj (A x) * B x).im ∂m
/-- Longitudinal response at signed axial momentum p, equal to F μ 0 ν at p = 0 and ward (s |p|) |p| ν otherwise. -/
def response (μ : Measure ℝ) (s : ℝ → Measure ℝ) (ν p : ℝ) :=
  if p = 0 then F μ 0 ν else ward (s |p|) |p| ν
/-- Infrared logarithmic factor log(e / x) = 1 - log x for positive arguments x. -/
def ell (x : ℝ) := 1 - log x
/-- Condition that s p is an admissible inelastic density measure for every p ∈ (0, 1]. -/
def Densities (s : ℝ → Measure ℝ) := ∀ p ∈ Ioc (0:ℝ) 1, Inelastic (s p)
/-- Existence of an even analytic continuation of response μ s ν on |p| ≤ a ν with O(ν⁻³) growth. -/
def LocalDisk (μ : Measure ℝ) (s : ℝ → Measure ℝ) (a A : ℝ) :=
  ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.closedBall 0 1) ∧ (∀ z, f (-z) = f z) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ A / ν^3) ∧ ∀ x : ℝ, |x| ≤ 1 → f x = ↑(response μ s ν (a*ν*x))

/-- Retarded commutator channel at shell index r with causal decay rate v, inverse speed 8 a, and analytic vertex h. -/
def Channel (C v a : ℝ) (r : ℕ) (j : ℝ → ℂ) (h : ℂ → ℂ) :=
  Measurable j ∧ DifferentiableOn ℂ h (Metric.ball 0 1) ∧ (∀ z : ℂ, ‖z‖ < 1 → ‖h z‖ ≤ C * exp (‖z‖ * r)) ∧
  ∀ t : ℝ, 0 < t → ‖j t‖ ≤ C * min 1 (exp (v * (t - 8*a*r)))
/-- Laplace transform of a retarded commutator function j on (0, ∞) at frequency ν. -/
def retarded (j : ℝ → ℂ) (ν : ℝ) := ∫ t in Ioi (0:ℝ), (↑(exp (-(ν*t))) : ℂ) * j t
/-- Analytic contact term D plus a linearly growing distance-shell expansion of retarded channels. -/
def Conical (μ : Measure ℝ) (s : ℝ → Measure ℝ) (a C v : ℝ) :=
  ∃ (d : ℕ → ℕ) (J : ∀ r, Fin (d r) → ℝ → ℂ)
    (H : ∀ r, Fin (d r) → ℂ → ℂ) (D : ℂ → ℂ), DifferentiableOn ℂ D (Metric.ball 0 1) ∧
    (∀ z : ℂ, ‖z‖ < 1 → ‖D z‖ ≤ C) ∧ (∀ r : ℕ, (d r:ℝ) ≤ C * (r+1)) ∧ (∀ r i, Channel C v a r (J r i) (H r i)) ∧
    ∀ᶠ ν in 𝓝[>] (0:ℝ), ∀ p : ℝ, |p| < 1 → ↑(response μ s ν p) = D p + ∑' r, ∑ i, H r i p * retarded (J r i) ν

open scoped Matrix
/-- Finite-volume Hermitian Hamiltonian H ≥ 0 with unitary eigenbasis U, energies E ≥ 0, and unit ground vector ψ. -/
def Eigenbox {ι : Type*} [Fintype ι] [DecidableEq ι] (H U : Matrix ι ι ℂ)
    (E : ι → ℝ) (ψ : ι → ℂ) :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ H = U * Matrix.diagonal (fun i => (E i : ℂ)) * Uᴴ ∧
    (∀ i, 0 ≤ E i) ∧ H *ᵥ ψ = 0 ∧ ∑ i, ‖ψ i‖^2 = 1
/-- Energy-basis transition amplitudes Uᴴ (q · ψ) of a diagonal operator q acting on ψ. -/
def transition {ι : Type*} [Fintype ι] (U : Matrix ι ι ℂ) (ψ q : ι → ℂ) := Uᴴ *ᵥ (q * ψ)
/-- Energy-basis longitudinal current amplitudes i [H, diag q] ψ / p at nonzero momentum p. -/
def flow {ι : Type*} [Fintype ι] [DecidableEq ι] (H U : Matrix ι ι ℂ)
    (ψ q : ι → ℂ) (p : ℝ) (k : ι) := Complex.I * (Uᴴ *ᵥ ((H * Matrix.diagonal q - Matrix.diagonal q * H) *ᵥ ψ)) k / p
/-- Volume-normalized positive-energy spectral measure symmetrized across two amplitude vectors A and B. -/
def lines {ι : Type*} [Fintype ι] [MeasurableSpace ι] (E : ι → ℝ)
    (V : ℝ) (A B : ι → ℂ) :=
  spectrum (ENNReal.ofReal (1/(2*V)) • Measure.count)
    (fun x : Bool × ι => E x.2) (fun x => if x.1 then A x.2 else B x.2)
/-- Finite-volume positive-energy density spectrum symmetrized over a diagonal probe q and its adjoint. -/
def boxS {ι : Type*} [Fintype ι] [MeasurableSpace ι] (U : Matrix ι ι ℂ)
    (E : ι → ℝ) (V : ℝ) (ψ q : ι → ℂ) := lines E V (transition U ψ q) (transition U ψ (star q))
/-- Finite-volume positive-energy longitudinal current spectrum at nonzero momentum p. -/
def boxJ {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (H U : Matrix ι ι ℂ) (E : ι → ℝ) (V : ℝ) (ψ q : ι → ℂ) (p : ℝ) :=
  lines E V (flow H U ψ q p) (flow H U ψ (star q) p)
/-- Double commutator [diag q*, [H, diag q]] of a diagonal charge with the Hamiltonian. -/
def doubleCharge {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (q : ι → ℂ) :=
  let B := H * Matrix.diagonal q - Matrix.diagonal q * H
  Matrix.diagonal (star q) * B - B * Matrix.diagonal (star q)
/-- Extensive diagonal Fourier charge ∑_y phase(y) n(i, y) evaluated on configuration i. -/
def rho {ι Λ : Type*} [Fintype Λ] (n : ι → Λ → ℝ) (phase : Λ → ℂ) (i : ι) :=
  ∑ y, phase y * n i y

/-- Decomposition of a finite-volume Hamiltonian into charge-conserving operators with bounded row norm and range R. -/
def LocalMoves {ι Λ α : Type*} [Fintype ι] [Fintype Λ] [Fintype α]
    (P : α → Matrix ι ι ℂ) (n : ι → Λ → ℝ) (phase : Λ → ℂ) (p V C R : ℝ) :=
  (∀ i, ∑ e, ∑ j, ‖P e i j‖ ≤ C*V) ∧ ∀ e i j, P e i j ≠ 0 → (∑ y, (n i y - n j y)) = 0 ∧
    ∃ (u : ℂ) (x : Λ → ℝ), ‖u‖ = 1 ∧ (∀ y, n i y ≠ n j y → phase y = u * Complex.exp (Complex.I * ↑(p*x y))) ∧
      ∑ y, |x y| * |n i y - n j y| ≤ R
/-- Regular optical measure (π / E) dj associated with a positive-energy current spectral measure j. -/
def absorption (j : Measure ℝ) := j.withDensity (fun E => ENNReal.ofReal (π/E))
/-- Asymptotic scaling χ(s p, p^d) ~ X Φ(p^d / (a p^z)) along the momentum-frequency path ν = p^d. -/
def PathScale (s : ℝ → Measure ℝ) (Φ : ℝ → ℝ) (X a z d : ℝ) :=
  ∃ r : ℝ → ℝ, Tendsto r (𝓝[>] 0) (𝓝 1) ∧ ∀ᶠ p in 𝓝[>] (0:ℝ), chi (s p) (p^d) = X * Φ (p^d/(a*p^z)) * r p
/-- Squared Euclidean norm ∑_i ‖x i‖² of a finite-dimensional state vector. -/
def sqMass {ι : Type*} [Fintype ι] (x : ι → ℂ) := ∑ i, ‖x i‖^2
/-- Unnormalized expectation value ∑_i Q(i) ‖x i‖² of a diagonal real charge. -/
def meanQ {ι : Type*} [Fintype ι] (Q : ι → ℝ) (x : ι → ℂ) :=
  ∑ i, Q i * ‖x i‖^2
/-- Real part of the unnormalized quadratic form ⟨x, H x⟩. -/
def energyQ {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ) (x : ι → ℂ) := (star x ⬝ᵥ H *ᵥ x).re
/-- Total Born weight of configurations whose box density lies outside the open interval (l - δ, u + δ). -/
def deviation {ι : Type*} [Fintype ι] (ψ : ι → ℂ) (N : ι → ℝ) (R l u δ : ℝ) :=
  ∑ i, if N i / R^2 ≤ l-δ ∨ u+δ ≤ N i / R^2 then ‖ψ i‖^2 else 0

/-- Decomposition H = I + O + W separating an interior box with pressure limit P(t) from the exterior,
with boundary norm O(R), a simultaneous zero-field product trial, and subarea excess G = o(R²). -/
def SeparatedBoxes {ι : ℕ → Type*} [∀ j, Fintype (ι j)]
    (H : ∀ j, Matrix (ι j) (ι j) ℂ) (N : ∀ j, ι j → ℝ) (R : ℕ → ℝ) (P : ℝ → ℝ) :=
  ∃ (I O W : ∀ j, Matrix (ι j) (ι j) ℂ) (e : ℕ → ℝ → ℝ) (o G : ℕ → ℝ) (B : ℝ),
    Tendsto (fun j => G j / R j^2) atTop (𝓝 0) ∧
    (∀ᶠ t in 𝓝 (0:ℝ), Tendsto (fun j => e j t / R j^2) atTop (𝓝 (-P t)) ∧
      ∀ᶠ j in atTop, ∀ x, e j t*sqMass x ≤ energyQ (I j) x - t*meanQ (N j) x) ∧
    ∀ᶠ j in atTop, H j = I j + O j + W j ∧ (W j)ᴴ = W j ∧ (∀ i, ∑ k, ‖W j i k‖ ≤ B*R j) ∧
      (∀ x, o j*sqMass x ≤ energyQ (O j) x) ∧ (∀ x, -(G j)*sqMass x ≤ energyQ (H j) x) ∧
      ∃ y, sqMass y = 1 ∧ energyQ (I j) y + energyQ (O j) y ≤ e j 0 + o j

/-- Layer decomposition of box charge N by depth with bounded layer charges, transition norms, and jumps. -/
def Layers {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ) (N : ι → ℝ) (r : ℕ) (C : ℝ) :=
  ∃ q : ι → Fin (r+1) → ℝ, (∀ i, N i = ∑ k : Fin r, q i k.succ) ∧ (∀ i (k : Fin r), |q i k.succ| ≤ C*r) ∧
    (∀ i (k : Fin r), ∑ j, (if q i k.succ = q j k.succ then 0 else ‖H i j‖) ≤ C*r) ∧
    ∀ i j, H i j ≠ 0 → (∑ k, (q i k - q j k)) = 0 ∧ ∃ y : ℝ, ∑ k, |(k.val:ℝ)-y| * |q i k - q j k| ≤ C
/-- Sum of the functional-calculus absolute values |A_j| of a family of Hermitian constraint matrices. -/
def penalty {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (A : α → Matrix ι ι ℂ) (ha : ∀ j, (A j).IsHermitian) :=
  ∑ j, (ha j).cfc (fun x : ℝ => |x|)
/-- Heisenberg-picture conjugation exp(t G) B exp(-t G) generated by an operator G. -/
def evolve {A : Type*} [CStarAlgebra A] (G B : A) (t : ℝ) := NormedSpace.exp (t • G) * B * NormedSpace.exp (t • (-G))
/-- Algebraic commutator X Y - Y X of two operators. -/
def bracket {A : Type*} [CStarAlgebra A] (X Y : A) := X * Y - Y * X

/-- Short-range assumptions for skew generators X_i of norm ≤ J with at most L neighbors N_i
covering all noncommuting terms in P and distance step at most R toward B. -/
def ShortRange {ι A : Type*} [CStarAlgebra A] (X : ι → A) (B : A)
    (P : Finset ι) (N : ι → Finset ι) (d : ι → ℝ) (J L R : ℝ) :=
  ‖B‖ ≤ J ∧ ∀ i, star (X i) = -X i ∧ ‖X i‖ ≤ J ∧ (0 < d i → X i * B = B * X i) ∧ N i ⊆ P ∧ ((N i).card : ℝ) ≤ L ∧
    (∀ j ∈ P, j ∉ N i → X i * X j = X j * X i) ∧ ∀ j ∈ N i, d i ≤ d j + R
/-- Lieb–Robinson velocity prefactor 2 J L exp(R) in the finite-speed commutator bound. -/
def speed (J L R : ℝ) := 2*J*L*exp R

/-- Finite-volume retarded kernel expansion from short-range C*-algebra generators and analytic vertices. -/
def BoxKernel (a C v : ℝ) (g : ℝ → ℂ → ℂ) :=
  ∃ (ι A : Type) (_ : Fintype ι) (_ : CStarAlgebra A) (X : ι → A)
    (P : Finset ι) (N : ι → Finset ι) (ω : A →L[ℂ] ℂ) (J L R : ℝ)
    (d : ℕ → ℕ) (i : ∀ r, Fin (d r) → ι) (B : ∀ r, Fin (d r) → A)
    (δ : ∀ r, Fin (d r) → ι → ℝ) (H : ∀ r, Fin (d r) → ℂ → ℂ) (D : ℂ → ℂ),
    0 < J ∧ 0 < L ∧ 2*J^2 ≤ C ∧ speed J L R ≤ v ∧ ‖ω‖ ≤ 1 ∧
    DifferentiableOn ℂ D (Metric.ball 0 1) ∧ (∀ z : ℂ, ‖z‖ < 1 → ‖D z‖ ≤ C) ∧
    (∀ᶠ r in atTop, d r = 0) ∧ (∀ r : ℕ, (d r:ℝ) ≤ C * (r+1)) ∧ (∀ r k, ShortRange X (B r k) P N (δ r k) J L R ∧
      8*a*v*r ≤ δ r k (i r k) ∧ DifferentiableOn ℂ (H r k) (Metric.ball 0 1) ∧
      ∀ z : ℂ, ‖z‖ < 1 → ‖H r k z‖ ≤ C * exp (‖z‖ * r)) ∧ ∀ ν z, g ν z = D z + ∑' r, ∑ k, H r k z *
      retarded (fun t => ω (bracket (X (i r k)) (evolve (∑ j ∈ P, X j) (B r k) t))) ν
/-- Thermodynamic limit matching response μ s ν p along sequences of BoxKernel functions and torus momenta. -/
def BoxLimit (μ : Measure ℝ) (s : ℝ → Measure ℝ) (a C v : ℝ) :=
  ∃ g : ℕ → ℝ → ℂ → ℂ, (∀ n, BoxKernel a C v (g n)) ∧ ∀ᶠ ν in 𝓝[>] (0:ℝ), ∀ p : ℝ, |p| ≤ a*ν →
      ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 p) ∧ Tendsto (fun n => g n ν (q n)) atTop (𝓝 (↑(response μ s ν p)))

open scoped Matrix.Norms.L2Operator
/-- Energy-basis transition amplitudes Uᴴ (T ψ) of a matrix observable T acting on ψ. -/
def amp {ι : Type*} [Fintype ι] (U : Matrix ι ι ℂ) (ψ : ι → ℂ) (T : Matrix ι ι ℂ) := Uᴴ *ᵥ (T *ᵥ ψ)
/-- Complex unnormalized expectation value ⟨ψ, T ψ⟩ of a matrix T in vector ψ. -/
def expect {ι : Type*} [Fintype ι] (ψ : ι → ℂ) (T : Matrix ι ι ℂ) := star ψ ⬝ᵥ (T *ᵥ ψ)
/-- Volume-normalized symmetrized retarded current commutator for a matrix T and its adjoint. -/
def currentTime {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ)
    (ψ : ι → ℂ) (V : ℝ) (T : Matrix ι ι ℂ) (t : ℝ) :=
  (expect ψ (bracket (Complex.I • Tᴴ) (evolve (Complex.I • H) T t)) +
   expect ψ (bracket (Complex.I • T) (evolve (Complex.I • H) Tᴴ t))) / (2*↑V)
/-- Analytic plane-wave phase exp(i x z) evaluated at complex momentum z. -/
def plane (x : ℝ) (z : ℂ) := Complex.exp (Complex.I * x * z)
/-- Divided-difference Peierls phase (e^{i x z} - 1) / z, extended continuously by i x at z = 0. -/
def vertex (x : ℝ) := dslope (plane x) 0
/-- Extensive longitudinal current vertex weighted by plane-wave and divided Peierls phases. -/
def axisCurrent {ι γ : Type*} [Fintype γ] (Y : γ → Matrix ι ι ℂ)
    (x u : γ → ℝ) (p : ℝ) :=
  ∑ e, (plane (x e) p * vertex (u e) p) • Y e
/-- Local charge conservation and support conditions linking a Hermitian term T, local charges Q, and density ρ. -/
def Supported {β A : Type*} [Fintype β] [CStarAlgebra A]
    (T : A) (Q : β → A) (ρ : A) (x : ℝ) (u : β → ℝ) (p : ℝ) :=
  star T = T ∧ (∀ b, star (Q b) = Q b) ∧ (∀ b c, Commute (Q b) (Q c)) ∧ (∀ b, Commute (star ρ) (Q b)) ∧
    Commute T (∑ b, Q b) ∧ Commute T (ρ - ∑ b, (plane x p * plane (u b) p) • Q b)
/-- Local current operator i [T, Q] generated by a single Hermitian interaction term T. -/
def localCurrent {A : Type*} [CStarAlgebra A] (T Q : A) := Complex.I • bracket T Q
/-- Family of local bond currents indexed by an interaction anchor and a site in its support. -/
def bonds {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    (T : α → Matrix ι ι ℂ) (Q : α → β → Matrix ι ι ℂ) (e : α × β) := localCurrent (T e.1) (Q e.1 e.2)
/-- Volume-normalized diamagnetic contact expectation weighted by two divided Peierls phases. -/
def contact {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
    (T : α → Matrix ι ι ℂ) (Q : α → β → Matrix ι ι ℂ) (u : α × β → ℝ)
    (ψ : ι → ℂ) (V : ℝ) (z : ℂ) :=
  (∑ a, ∑ b, ∑ c, (-Complex.I * (vertex (u (a,b)) z * vertex (-u (a,c)) z)) *
    expect ψ (bracket (Q a c) (bonds T Q (a,b)))) / ↑V
/-- Uniform support-radius, lifted-displacement, and linear shell-counting bounds on a planar lattice. -/
def Planar {γ : Type*} [Fintype γ] (u : γ → ℝ) (l : γ × γ → ℝ)
    (r : γ × γ → ℕ) (V C : ℝ) :=
  ∃ R : ℝ, 0 ≤ R ∧ (exp R + 1)^2 * exp R ≤ C ∧ (∀ e, |u e| ≤ R) ∧ (∀ e, |l e| ≤ (r e:ℝ) + R) ∧
    ∀ m : ℕ, (↑(Finset.univ.filter (fun e => r e = m)).card : ℝ) ≤ C*V*(m+1)
/-- Short-range generator embedding of a finite-volume Hamiltonian and its bond currents with shell-distance bounds. -/
def PairLocal {ι γ : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ)
    (Y : γ → Matrix ι ι ℂ) (r : γ × γ → ℕ) (a C v : ℝ) :=
  ∃ (κ : Type) (_ : Fintype κ) (X : κ → Matrix ι ι ℂ) (P : Finset κ)
    (N : κ → Finset κ) (i : γ → κ) (d : γ → κ → ℝ) (J L R : ℝ), 0 < J ∧ 0 < L ∧ 2*J^2 ≤ C ∧ speed J L R ≤ v ∧
    ∑ j ∈ P, X j = Complex.I • H ∧ (∀ e, X (i e) = Complex.I • Y e) ∧ (∀ f, ShortRange X (Y f) P N (d f) J L R) ∧
    ∀ e f, 8*a*v*r (e,f) ≤ d f (i e)

/-- Finite-volume torus system with shifted local interactions, eigenbasis, planar shell counts,
pair locality, and allowed momenta G with separately lifted interaction and pair coordinates. -/
def Torus (G : Set ℝ) (s : ℝ → Measure ℝ) (j : Measure ℝ) (K V a C v : ℝ) :=
  ∃ (ι α β : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : MeasurableSpace ι)
    (_ : MeasurableSingletonClass ι) (_ : Fintype α) (_ : Fintype β)
    (T : α → Matrix ι ι ℂ) (Q : α → β → Matrix ι ι ℂ)
    (U : Matrix ι ι ℂ) (E : ι → ℝ) (ψ : ι → ℂ) (q : ℝ → ι → ℂ)
    (x : α → ℝ) (u : α × β → ℝ) (l : (α × β) × (α × β) → ℝ)
    (r : (α × β) × (α × β) → ℕ), 0 < V ∧ 0 ∈ G ∧ Eigenbox (∑ b, T b) U E ψ ∧
    Planar u l r V C ∧ PairLocal (∑ b, T b) (bonds T Q) r a C v ∧
    (∑ b, ∑ i, ∑ k, ‖bracket (Q b k) (bonds T Q (b,i))‖ ≤ C*V) ∧ (↑K : ℂ) = contact T Q u ψ V 0 ∧
    (let Z := axisCurrent (bonds T Q) (fun e => x e.1) u 0
     j = lines E V (amp U ψ Z) (amp U ψ Zᴴ)) ∧ ∀ p ∈ G, s p = boxS U E V ψ (q p) ∧
      (∀ b, Supported (T b) (Q b) (Matrix.diagonal (q p)) (x b) (fun i => u (b,i)) p) ∧
      ∀ e, plane (l e) p = conj (plane (x e.1.1) p) * plane (x e.2.1) p
/-- Weak convergence of spectral measures to a finite measure on [0, ∞) against bounded continuous functions. -/
def SpectralLimit (M : ℕ → Measure ℝ) (m : Measure ℝ) :=
  IsFiniteMeasure m ∧ (∀ᵐ E ∂m, 0 ≤ E) ∧ ∀ f : ℝ → ℝ, Continuous f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
    Tendsto (fun n => ∫ E, f E ∂M n) atTop (𝓝 (∫ E, f E ∂m))
/-- Zero-temperature thermodynamic limit of finite-volume Torus systems without assuming a spectral gap. -/
def ClosedSystem (s : ℝ → Measure ℝ) (j : Measure ℝ) (K a C v : ℝ) :=
  ∃ (G : ℕ → Set ℝ) (S : ℕ → ℝ → Measure ℝ) (J : ℕ → Measure ℝ) (k V : ℕ → ℝ),
    Tendsto V atTop atTop ∧ (∀ n, Torus (G n) (S n) (J n) (k n) (V n) a C v) ∧
    Tendsto k atTop (𝓝 K) ∧ SpectralLimit J j ∧ ∀ p : ℝ, p ≠ 0 → |p| ≤ 1 → ∃ q : ℕ → ℝ, (∀ᶠ n in atTop, q n ∈ G n) ∧
      Tendsto q atTop (𝓝 p) ∧ SpectralLimit (fun n => S n (q n)) (s |p|)
/-- Restriction of a limiting density spectral measure at momentum p to the positive energy half-line (0, ∞). -/
def positiveAxis (s : ℝ → Measure ℝ) (p : ℝ) := (s p).restrict (Ioi 0)
/-- Peierls-twisted channel Hamiltonian ∑_e exp(i d_e θ) B_e at twist parameter θ. -/
def tiltedH {ι α : Type*} [Fintype α] (B : α → Matrix ι ι ℂ) (d : α → ℝ) (θ : ℝ) :=
  ∑ e, plane (d e) θ • B e
/-- Hermitian current operator ∑_e (i d_e) B_e given by the first twist derivative of tiltedH at θ = 0. -/
def jumpJ {ι α : Type*} [Fintype α] (B : α → Matrix ι ι ℂ) (d : α → ℝ) :=
  ∑ e, (Complex.I * d e) • B e
/-- Unnormalized diamagnetic contact expectation -∑_e d_e² Re⟨ψ, B_e ψ⟩ from the second twist derivative. -/
def jumpK {ι α : Type*} [Fintype ι] [Fintype α] (B : α → Matrix ι ι ℂ)
    (d : α → ℝ) (ψ : ι → ℂ) := ∑ e, -(d e)^2 * (expect ψ (B e)).re
/-- Real part of the centered characteristic function E[cos(θ (Y - E[Y]))]. -/
def ctest {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (Y : Ω → ℝ) (θ : ℝ) := ∫ ω, cos (θ*(Y ω-∫ v, Y v ∂ρ)) ∂ρ

/-- Finite-volume positive path law for extensive displacements X matching the tilted channel evolution
near θ = 0, where L evaluates the full current spectral functional including elastic transitions. -/
def PathBox {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (X : ℕ → Ω → ℝ)
    (V Δ K : ℝ) (L : (ℝ → ℝ) → ℝ) :=
  ∃ (ι α : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Fintype α)
    (B : α → Matrix ι ι ℂ) (d : α → ℝ) (U : Matrix ι ι ℂ) (E : ι → ℝ) (ψ : ι → ℂ),
    0 < V ∧ Eigenbox (∑ e, B e) U E ψ ∧ (jumpJ B d)ᴴ = jumpJ B d ∧ K = jumpK B d ψ / V ∧
    (∀ f, L f = (∑ i, ‖amp U ψ (jumpJ B d) i‖^2 * f (E i))/V) ∧ ∀ n : ℕ, ∀ᶠ θ in 𝓝 (0:ℝ), ctest ρ (X n - X 0) θ =
      (expect ψ (NormedSpace.exp (((n:ℝ)*Δ) • (-tiltedH B d θ)))).re
/-- Centered unit-block displacement normalized by 1 / √V. -/
def stepNoise {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (X : ℕ → Ω → ℝ) (V : ℝ) (k : ℕ) (ω : Ω) :=
  (X (k+1) ω - X k ω - ∫ x, X (k+1) x - X k x ∂ρ) / √V

/-- Stationary Markov edge-increment representation with uniform second-moment bound B
and uniform L² contraction C r^k on mean-zero vertex functions. -/
def MixingEdges {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (X : ℕ → Ω → ℝ) (V B C r : ℝ) :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (w : ι → ℝ)
    (P : Matrix ι ι ℝ) (g : ι → ι → ℝ), 0 < V ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i j, 0 ≤ P i j) ∧
    (∀ i, ∑ j, P i j = 1) ∧ (∀ j, ∑ i, w i * P i j = w j) ∧ (∑ i, w i * ∑ j, P i j * g i j) = 0 ∧
    (∑ i, w i * ∑ j, P i j * (g i j)^2) ≤ B ∧ (∀ (k : ℕ) (f : ι → ℝ), (∑ i, w i * f i) = 0 →
      (∑ i, w i * (((P^k) *ᵥ f) i)^2) ≤ (C*r^k)^2 * ∑ i, w i * (f i)^2) ∧
    ∀ (k : ℕ) (u v : ℝ → ℝ), Measurable u → Measurable v →
      (∫ ω, u (stepNoise ρ X V 0 ω) * v (stepNoise ρ X V (k+1) ω) ∂ρ) =
        ∑ i, w i * ∑ j, P i j * u (g i j) *
          ((P^k) *ᵥ (fun l => ∑ m, P l m * v (g l m))) j
/-- Extended nonnegative static susceptibility 2 ∫⁻ E⁻¹ dm, permitting the value ⊤. -/
def extX (m : Measure ℝ) := ENNReal.ofReal 2 * ∫⁻ E, ENNReal.ofReal (1/E) ∂m

/-- Two-dimensional square torus (ℤ / (L + 1)ℤ)² of side length L + 1. -/
abbrev Cell (L : ℕ) := ZMod (L+1) × ZMod (L+1)
/-- Product configuration space of local d-state assignments on the square torus Cell L. -/
abbrev Config (L d : ℕ) := Cell L → Fin d
/-- Periodic taxicab (ℓ¹) distance between two sites on the square torus Cell L. -/
def taxi {L : ℕ} (a b : Cell L) := (b.1-a.1).valMinAbs.natAbs + (b.2-a.2).valMinAbs.natAbs
/-- Diagonal single-site charge operator at site z in the tensor-product configuration basis. -/
def cellQ {L d : ℕ} (n : Cell L → Fin d → ℝ) (z : Cell L) : Matrix (Config L d) (Config L d) ℂ :=
  Matrix.diagonal (fun i => (n z (i z) : ℂ))
/-- Single-site charge operator at the translated offset a + u b from anchor a. -/
def onsite {L N d : ℕ} (n : Cell L → Fin d → ℝ) (u : Fin N → Cell L) (a : Cell L) (b : Fin N) := cellQ n (a+u b)
/-- Uniformly bounded, finite-range, charge-conserving Hermitian interaction terms on the square torus tensor product. -/
def CellTerms {L N d : ℕ} (T : Cell L → Matrix (Config L d) (Config L d) ℂ)
    (n : Cell L → Fin d → ℝ) (u : Fin N → Cell L) (R : ℕ) (J : ℝ) :=
  Function.Injective u ∧ (∀ b, taxi 0 (u b) ≤ R) ∧ (∀ a i, |n a i| ≤ J) ∧
  ∀ a, (T a)ᴴ = T a ∧ ‖T a‖ ≤ J ∧ Commute (T a) (∑ z, cellQ n z) ∧
    ∃ B : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ, ∀ i j, T a i j = (if ∀ z, (∀ b, a+u b ≠ z) → i z = j z then
        B (fun b => i (a+u b)) (fun b => j (a+u b)) else 0)
/-- Allowed axial Fourier wave number 2π j / (L + 1) on a torus of side length L + 1. -/
def harmonic (L : ℕ) (j : ℤ) := (j:ℝ)*(2*π/((L:ℝ)+1))
/-- Largest allowed axial momentum on the torus grid not exceeding p. -/
def snapped (L : ℕ) (p : ℝ) := harmonic L ⌊p / harmonic L 1⌋
/-- Signed minimal-magnitude representative of the longitudinal coordinate in lattice units. -/
def posX {L : ℕ} (z : Cell L) : ℝ := (z.1.valMinAbs:ℝ)
/-- Longitudinal displacement posX (u e.2) from an anchor to a site in its support. -/
def deltaX {L N : ℕ} (u : Fin N → Cell L) (e : Cell L × Fin N) := posX (u e.2)
/-- Diagonal entries of the extensive axial Fourier density operator at wave number p. -/
def waveQ {L d : ℕ} (n : Cell L → Fin d → ℝ) (p : ℝ) :=
  rho (fun (i : Config L d) z => n z (i z)) (fun z => plane (posX z) p)
/-- Finite-volume zero-temperature square-torus model with local terms, eigenbasis, contact, current, and density spectra. -/
def SquareBox (L N d R : ℕ) (J K : ℝ) (s : ℝ → Measure ℝ) (j : Measure ℝ) :=
  ∃ (u : Fin N → Cell L) (n : Cell L → Fin d → ℝ)
    (T : Cell L → Matrix (Config L d) (Config L d) ℂ)
    (U : Matrix (Config L d) (Config L d) ℂ) (E : Config L d → ℝ) (ψ : Config L d → ℂ),
    let V := ((L:ℝ)+1)^2
    let Y := bonds T (onsite n u)
    let Z := axisCurrent Y (fun e => posX e.1) (deltaX u) 0
    CellTerms T n u R J ∧ Eigenbox (∑ z, T z) U E ψ ∧ K = (contact T (onsite n u) (deltaX u) ψ V 0).re ∧
    j = lines E V (amp U ψ Z) (amp U ψ Zᴴ) ∧ ∀ p, s p = boxS U E V ψ (waveQ n p)
/-- Thermodynamic limit of SquareBox models with weak convergence of contact, current, and grid-rounded density spectra. -/
def SquareLimit (s : ℝ → Measure ℝ) (j : Measure ℝ) (K : ℝ) :=
  ∃ (L : ℕ → ℕ) (N d R : ℕ) (B : ℝ) (k : ℕ → ℝ) (S : ℕ → ℝ → Measure ℝ) (J : ℕ → Measure ℝ),
    Tendsto L atTop atTop ∧ 0 < B ∧ (∀ i, SquareBox (L i) N d R B (k i) (S i) (J i)) ∧
    Tendsto k atTop (𝓝 K) ∧ SpectralLimit J j ∧
    ∀ p ∈ Ioc (0:ℝ) 1, SpectralLimit (fun i => S i (snapped (L i) p)) (s p)
/-- Membership predicate for the r × r subsquare with one corner at the origin. -/
def inside {L : ℕ} (r : ℕ) (z : Cell L) : Prop := z.1.val < r ∧ z.2.val < r
/-- Total diagonal charge contained inside the r × r subsquare. -/
def totalIn {L d : ℕ} (r : ℕ) (n : Cell L → Fin d → ℝ) (i : Config L d) :=
  ∑ z, if z.1.val < r ∧ z.2.val < r then n z (i z) else 0
/-- Isolated subsquare Hamiltonian retaining only interaction terms supported entirely within inside r. -/
def openBox {L N d : ℕ} (r : ℕ) (u : Fin N → Cell L)
    (T : Cell L → Matrix (Config L d) (Config L d) ℂ) : Matrix (Config L d) (Config L d) ℂ := by
  classical
  exact ∑ a, if ∀ b, inside r (a+u b) then T a else 0
/-- Minimum Rayleigh-quotient energy over all unit-norm state vectors. -/
def bottomEnergy {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) := sInf {e : ℝ | ∃ x, sqMass x = 1 ∧ energyQ A x = e}
/-- Hamiltonian H shifted by a local chemical-potential perturbation -t N. -/
def biased {ι : Type*} [DecidableEq ι] (H : Matrix ι ι ℂ) (N : ι → ℝ) (t : ℝ) :=
  H - t • Matrix.diagonal (fun i => (N i:ℂ))

/-- Peierls-twisted square-torus Hamiltonian weighting each transition by its lifted longitudinal charge transfer. -/
def fieldH {L N d : ℕ} (T : Cell L → Matrix (Config L d) (Config L d) ℂ)
    (n : Cell L → Fin d → ℝ) (u : Fin N → Cell L) (θ : ℝ) :=
  Matrix.of fun i j => ∑ a, plane (∑ b, posX (u b) * (n (a+u b) (i (a+u b)) -
    n (a+u b) (j (a+u b)))) θ * T a i j
/-- Finite square-torus model paired with a stationary positive path law matching the Peierls-twisted evolution near θ = 0. -/
def PulsedSquare {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (X : ℕ → Ω → ℝ)
    (L N d R : ℕ) (B K Δ : ℝ) (s : ℝ → Measure ℝ) (j : Measure ℝ) :=
  ∃ (u : Fin N → Cell L) (n : Cell L → Fin d → ℝ)
    (T : Cell L → Matrix (Config L d) (Config L d) ℂ)
    (U : Matrix (Config L d) (Config L d) ℂ) (E : Config L d → ℝ) (ψ : Config L d → ℂ),
    let V := ((L:ℝ)+1)^2
    let Z := axisCurrent (bonds T (onsite n u)) (fun e => posX e.1) (deltaX u) 0
    CellTerms T n u R B ∧ Eigenbox (∑ z, T z) U E ψ ∧ K = (contact T (onsite n u) (deltaX u) ψ V 0).re ∧
    j = lines E V (amp U ψ Z) (amp U ψ Zᴴ) ∧ (∀ p, s p = boxS U E V ψ (waveQ n p)) ∧ stationary ρ X ∧
    ∀ m : ℕ, ∀ᶠ θ in 𝓝 (0:ℝ), ctest ρ (X m-X 0) θ = (expect ψ (NormedSpace.exp (((m:ℝ)*Δ) • (-fieldH T n u θ)))).re

/-- Predicate asserting a uniform positive upper bound on f(r) as r ↓ 0. -/
def UpperAt (f : ℝ → ℝ) := ∃ M : ℝ, 0 < M ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), f r ≤ M
/-- Long-wavelength path condition requiring p(t) > 0 eventually and t p(t) → 0 as t → ∞. -/
def LongWave (p : ℝ → ℝ) := (∀ᶠ t in atTop, 0 < p t) ∧ Tendsto (fun t => p t * t) atTop (𝓝 0)
/-- Imaginary-time density correlator ∫ exp(-t E) ds for a fixed density spectral measure s. -/
def densityTime (s : Measure ℝ) (t : ℝ) := ∫ E, exp (-(t*E)) ∂s
/-- Normalized fixed-momentum imaginary-time density difference π [C(p(t), t) - C(p(t), a t)] / (p(t)² log a). -/
def densityRatio (s : ℝ → Measure ℝ) (p : ℝ → ℝ) (a t : ℝ) :=
  π * (densityTime (s (p t)) t - densityTime (s (p t)) (a*t)) / (p t ^ 2 * log a)
/-- Normalized energy-weighted density decay rate π t (∫ E exp(-t E) ds_{p(t)}) / p(t)². -/
def densityRate (s : ℝ → Measure ℝ) (p : ℝ → ℝ) (t : ℝ) := π * t * (∫ E, E * exp (-(t*E)) ∂s (p t)) / p t ^ 2
/-- Normalized optical pulse increment π [W(a t) - W(t)] / (2 log a) at zero Drude weight. -/
def opticalRatio (μ : Measure ℝ) (a t : ℝ) := π * (W μ 0 (a*t) - W μ 0 t) / (2 * log a)
/-- Predicate asserting uniform positive lower and finite upper bounds on f(t) for all sufficiently large t. -/
def LateBounds (f : ℝ → ℝ) := ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t in atTop, c ≤ f t ∧ f t ≤ C
/-- Normalized consecutive-time density difference π n [C(p_n, n Δ) - C(p_n, (n + 1) Δ)] / p_n² at fixed spacing Δ. -/
def adjacent (s : ℝ → Measure ℝ) (p : ℕ → ℝ) (Δ : ℝ) (n : ℕ) :=
  π * n * (densityTime (s (p n)) (n*Δ) - densityTime (s (p n)) ((n+1:ℝ)*Δ)) / p n ^ 2
/-- Normalized energy-weighted test functional π t (∫ E g(t E) ds_{p(t)}) / p(t)² at energy scale 1/t. -/
def densityTest (s : ℝ → Measure ℝ) (p : ℝ → ℝ) (g : ℝ → ℝ) (t : ℝ) := π * t * (∫ E, E * g (t*E) ∂s (p t)) / p t ^ 2

theorem regular_weight {μ : Measure ℝ} : (Optical μ ↔ (∀ᵐ E ∂μ, 0 < E) ∧ μ (Ioc 0 1) < ⊤ ∧
      IntegrableOn (fun E : ℝ => 1/E) (Ici 1) μ) ∧ (Optical μ → μ {0} = 0) := by sorry

theorem optical_bands {μ : Measure ℝ} {D : ℝ} (h : Optical μ) (hd : 0 ≤ D) : Tendsto (F μ D) (𝓝[>] 0) (𝓝 D) ∧
    (BM4 μ D ↔ D = 0 ∧ Pinched (fun r => mass μ r / r)) := by sorry

theorem relative_bands {μ : Measure ℝ} (h : Optical μ) : (BM4 μ 0 ↔ ∃ a b : ℝ, 0 < a ∧ a < b ∧ Pinched (Band μ a b)) ∧
    (BM4 μ 0 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a b : ℝ, 0 ≤ a → a < b → C*a < c*b →
      ∀ᶠ r in 𝓝[>] 0, (c*b-C*a)/(b-a) ≤ Band μ a b r ∧ Band μ a b r ≤ (C*b-c*a)/(b-a)) := by sorry

/-- Convergence on a single fixed positive-width band at all small scales is equivalent to slope convergence, including σ = 0. -/
theorem band_limit {μ : Measure ℝ} {a b σ : ℝ} (h : Optical μ) (ha : 0 ≤ a) (hab : a < b) :
    Tendsto (fun r => F μ 0 r / r) (𝓝[>] 0) (𝓝 σ) ↔ Tendsto (Band μ a b) (𝓝[>] 0) (𝓝 σ) := by sorry

theorem weak_scaling {μ : Measure ℝ} {σ : ℝ} (h : Optical μ) : Tendsto (fun r => F μ 0 r / r) (𝓝[>] 0) (𝓝 σ) ↔
    ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g → Tendsto (fun r => (∫ E, g (E/r) ∂μ) / r) (𝓝[>] 0)
        (𝓝 (σ * ∫ u in Ioi (0 : ℝ), g u)) := by sorry

theorem pulse_response {μ : Measure ℝ} {t : ℝ} (h : Optical μ) (D : ℝ) (ht : 0 ≤ t) :
    IntegrableOn (fun ν => (1-cos (ν*t))*F μ D ν / ν^2) (Ioi (0:ℝ)) volume ∧
    Integrable (fun E => (1-exp (-(t*E)))/E) μ ∧ pulse μ D t = W μ D t := by sorry

theorem pulse_cutoff {μ : Measure ℝ} {r : ℝ} (h : Optical μ) (hr : 0 < r) :
    |W μ 0 r⁻¹ - 2/π * ∫ ν in Ioi r, F μ 0 ν / ν^2| ≤ 2 * (F μ 0 r / r) := by sorry

/-- Uniform infrared bounds yield exact logarithmic endpoint coefficients with bounded remainder, while limit envelopes require arbitrarily small slack. -/
theorem logarithmic {μ : Measure ℝ} {l u : ℝ} (h : Optical μ) :
    ((∀ᶠ r in 𝓝[>] 0, l ≤ F μ 0 r / r ∧ F μ 0 r / r ≤ u) → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
        2*l/π * log t - C ≤ W μ 0 t ∧ W μ 0 t ≤ 2*u/π * log t + C) ∧
    (Envelope μ l u → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      2*(l-ε)/π * log t - C ≤ W μ 0 t ∧ W μ 0 t ≤ 2*(u+ε)/π * log t + C) := by sorry

theorem lower_upper {μ : Measure ℝ} (h : Optical μ) (hb : BM4 μ 0) : 0 < liminf (fun r => F μ 0 r / r) (𝓝[>] 0) ∧
    2 * liminf (fun r => F μ 0 r / r) (𝓝[>] 0) / π ≤ liminf (fun t => W μ 0 t / log t) atTop ∧
    liminf (fun t => W μ 0 t / log t) atTop ≤ limsup (fun t => W μ 0 t / log t) atTop ∧
    limsup (fun t => W μ 0 t / log t) atTop ≤ 2 * limsup (fun r => F μ 0 r / r) (𝓝[>] 0) / π := by sorry

theorem strong_log {μ : Measure ℝ} {σ : ℝ} (h : Optical μ) (hs : Tendsto (fun r => F μ 0 r / r) (𝓝[>] 0) (𝓝 σ)) :
    Tendsto (fun t => W μ 0 t / log t) atTop (𝓝 (2*σ/π)) := by sorry

theorem atomic_gaps : ∃ μ : Measure ℝ, Optical μ ∧ BM4 μ 0 ∧ IsProbabilityMeasure μ ∧
      (∃ t : Set ℝ, t.Countable ∧ μ tᶜ = 0) ∧ (¬ μ ≪ volume) ∧ (∀ n : ℕ, 0 < n → μ.real {(1/2:ℝ)^n} = (1/2:ℝ)^n) ∧
      (∀ n : ℕ, μ (Ioc ((1/2:ℝ)^n) ((3/2)*(1/2:ℝ)^n)) = 0) ∧
      ¬ ∃ σ : ℝ, Tendsto (fun r => F μ 0 r / r) (𝓝[>] 0) (𝓝 σ) := by sorry

theorem atomic_limit : ∃ μ : Measure ℝ, Optical μ ∧ IsProbabilityMeasure μ ∧
      (∃ t : Set ℝ, t.Countable ∧ μ tᶜ = 0) ∧ (¬ μ ≪ volume) ∧
      (∀ n : ℕ, 0 < n → μ.real {1/(n:ℝ)} = 1/(n:ℝ)-1/(n+1:ℝ)) ∧ Tendsto (fun r => F μ 0 r / r) (𝓝[>] 0) (𝓝 1) ∧
      ∀ a b : ℝ, 0 ≤ a → a < b → Tendsto (Band μ a b) (𝓝[>] 0) (𝓝 1) := by sorry

theorem unbounded_error {a : ℝ} (ha : |a| = 1) : Optical (exampleWeight a) ∧ IsFiniteMeasure (exampleWeight a) ∧
    Tendsto (fun r => F (exampleWeight a) 0 r / r) (𝓝[>] 0) (𝓝 1) ∧ (∃ C : ℝ, ∀ᶠ t in atTop,
      |W (exampleWeight a) 0 t - 2/π * (log t+a*log (log t))| ≤ C) ∧
    Tendsto (fun t => a * (W (exampleWeight a) 0 t - 2/π * log t)) atTop atTop := by sorry

theorem pulse_variance {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {X : ℕ → Ω → ℝ} {μ : Measure ℝ} {D Δ : ℝ}
    (ho : Optical μ) (hd : 0 < Δ) (hs : stationary ρ X) (hm : matchesPulse ρ X μ D Δ) :
    (∀ n k : ℕ, ProbabilityTheory.variance (X (n+k) - X k) ρ = W μ D (n*Δ)) ∧ blockCov ρ X = corr μ D Δ := by sorry

/-- Varying finite-volume probability spaces yield thermodynamic variance and covariance limits
when normalized characteristic curvatures converge at every fixed block length. -/
theorem thermodynamic_covariance {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    {ρ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (ρ j)]
    {X : ∀ j, ℕ → Ω j → ℝ} {V : ℕ → ℝ} {μ : Measure ℝ} {D Δ : ℝ}
    (ho : Optical μ) (hd : 0 < Δ) (hs : ∀ j, stationary (ρ j) (X j))
    (hm : ∀ n : ℕ, Tendsto (fun j => curvature (ρ j) (X j n - X j 0) / V j)
      atTop (𝓝 (pulse μ D (n*Δ)))) :
    (∀ n k : ℕ, Tendsto (fun j => ProbabilityTheory.variance (X j (n+k) - X j k) (ρ j) / V j)
      atTop (𝓝 (W μ D (n*Δ)))) ∧ ∀ k, Tendsto (fun j => blockCov (ρ j) (X j) k / V j) atTop (𝓝 (corr μ D Δ k)) := by sorry

theorem anticorrelation {μ : Measure ℝ} {D Δ : ℝ} (ho : Optical μ) (hd : 0 < Δ) : (∀ n, corr μ D Δ (n+1) ≤ 0) ∧
    (∀ n : ℕ, W μ D (n*Δ) = n*corr μ D Δ 0 + 2 * ∑ i ∈ Finset.range n, ((n:ℝ)-(i+1))*corr μ D Δ (i+1)) ∧
    HasSum (fun n => corr μ D Δ (n+1)) ((D*Δ-corr μ D Δ 0)/2) := by sorry

theorem first_moment {μ : Measure ℝ} {D Δ : ℝ} (ho : Optical μ) (hd : 0 < Δ) : ((∀ n, 0 ≤ corr μ D Δ (n+1)) →
      D*Δ = corr μ D Δ 0 ∧ ∀ n : ℕ, W μ D (n*Δ) = n*corr μ D Δ 0) ∧
    (Summable (fun i : ℕ => ((i:ℝ)+1)*|corr μ D Δ (i+1)|) → ∀ n : ℕ, |W μ D (n*Δ) - n*(D*Δ)| ≤
        2 * ∑' i : ℕ, ((i:ℝ)+1)*|corr μ D Δ (i+1)|) := by sorry

theorem inverse_square_tail {μ : Measure ℝ} {Δ : ℝ} (ho : Optical μ) (hd : 0 < Δ) (hb : BM4 μ 0) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ k : ℕ in atTop, c/(k:ℝ)^2 ≤ -corr μ 0 Δ k ∧ -corr μ 0 Δ k ≤ C/(k:ℝ)^2) ∧
    ¬Summable (fun i : ℕ => ((i:ℝ)+1)*|corr μ 0 Δ (i+1)|) := by sorry

theorem inverse_square_limit {μ : Measure ℝ} {Δ σ : ℝ} (ho : Optical μ) (hd : 0 < Δ)
    (hl : Tendsto (fun r => F μ 0 r / r) (𝓝[>] 0) (𝓝 σ)) :
    Tendsto (fun k : ℕ => (k:ℝ)^2 * corr μ 0 Δ k) atTop (𝓝 (-σ/π)) := by sorry

/-- Spectral sum rule, monotonicity, and finite-momentum static inequalities holding without
a propagation-velocity bound; only the final inequality assumes a finite inverse moment. -/
theorem spectral_rules {s : Measure ℝ} {p ν b : ℝ} (h : Inelastic s) (hp : p ≠ 0) (hn : 0 < ν) (hb : 0 < b) :
    (∫ v in Ioi (0:ℝ), chi s v) = π * S0 s ∧ (0 ≤ ward s p ν ∧ ward s p ν ≤ m1 s / p^2) ∧
    (∀ v ≥ ν, ward s p ν ≤ ward s p v) ∧ (0 ≤ hardX s b ∧ hardX s b ≤ p^2*(1/b^2+1/ν^2)*ward s p ν) ∧
    (Integrable (fun E => 1/E) s → 4*(S0 s)^2 ≤ p^2 * ward s p ν * (staticX s + m1 s/ν^2)) := by sorry

theorem commutator {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} {E : Ω → ℝ}
    {A B : Ω → ℂ} {p ν : ℝ} (he : Measurable E) (ha : Measurable A) (hb : Measurable B)
    (hs : Inelastic (spectrum m E A)) (ht : Inelastic (spectrum m E B))
    (hi : Integrable (fun e => 1/e) (spectrum m E B)) (hp : p ≠ 0) (hn : 0 < ν) :
    (comm (m.restrict {x | 0 < E x}) A B)^2 ≤ p^2 * ward (spectrum m E A) p ν *
      (staticX (spectrum m E B) + m1 (spectrum m E B) / ν^2) ∧
    ((∀ x, 0 ≤ E x) → Integrable (fun x => ((starRingEnd ℂ) (A x) * B x).im) m →
      comm m A B - comm (m.restrict {x | E x = 0}) A B = comm (m.restrict {x | 0 < E x}) A B) := by sorry

theorem elastic_counterexample : ∃ (m : Measure Unit) (E : Unit → ℝ) (A B : Unit → ℂ),
      (∀ x, E x = 0) ∧ spectrum m E A = 0 ∧ spectrum m E B = 0 ∧ comm m A B = 2 := by sorry

theorem finite_momentum {μ : Measure ℝ} {s : ℝ → Measure ℝ} {a A C : ℝ}
    (hs : Densities s) (ha : 0 < a) (hA : 0 < A) (hd : LocalDisk μ s a A)
    (hc : 0 < C) (hu : ∀ᶠ ν in 𝓝[>] (0:ℝ), F μ 0 ν / ν ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ ν in 𝓝[>] (0:ℝ), ∀ p : ℝ, |p| ≤ a*ν → |response μ s ν p| ≤ K * ν * ell ν ^ 2 ∧
      |response μ s ν p - F μ 0 ν| ≤ K * p^2 * ell ν ^ 4 / ν := by sorry

/-- Fixed-frequency continuity of the Ward response and extended-real lower limits for the
first moment and equal-time density structure factor, allowing the latter ratio to diverge. -/
theorem density_pinch {μ : Measure ℝ} {s : ℝ → Measure ℝ} {a A : ℝ}
    (hs : Densities s) (ha : 0 < a) (hA : 0 < A) (hd : LocalDisk μ s a A) (hb : BM4 μ 0) :
    (∀ᶠ ν in 𝓝[>] (0 : ℝ), Tendsto (fun p => ward (s p) p ν) (𝓝[>] 0) (𝓝 (F μ 0 ν)) ∧
      0 < F μ 0 ν ∧ (↑(F μ 0 ν) : EReal) ≤ liminf (fun p => (↑(m1 (s p)/p^2) : EReal)) (𝓝[>] (0:ℝ))) ∧
    (↑(liminf (fun ν => F μ 0 ν / ν) (𝓝[>] 0) / π) : EReal) ≤
      liminf (fun p : ℝ => (↑(S0 (s p)/(p^2 * log (1/p))) : EReal)) (𝓝[>] 0) := by sorry

theorem static_pinch {μ : Measure ℝ} {s : ℝ → Measure ℝ} {a A : ℝ}
    (hs : Densities s) (ha : 0 < a) (hA : 0 < A) (hd : LocalDisk μ s a A) (hb : BM4 μ 0) :
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝[>] (0:ℝ), ∀ b : ℝ, 0 < b →
      0 ≤ hardX (s p) b ∧ hardX (s p) b ≤ K*(p^3*ell p^2/b^2+p/ell p^2)) ∧
    ∀ b : ℝ → ℝ, Tendsto (fun p => b p / (p * √p * ell p)) (𝓝[>] 0) atTop →
      Tendsto (fun p => hardX (s p) (b p)) (𝓝[>] 0) (𝓝 0) ∧ ∀ c : ℝ, 0 < c →
        (∀ᶠ p in 𝓝[>] (0:ℝ), Integrable (fun E => 1/E) (s p) ∧ c ≤ staticX (s p)) →
        ∀ᶠ p in 𝓝[>] (0:ℝ), c/2 ≤ 2 * ∫ E in Ioo 0 (b p), 1/E ∂s p := by sorry

theorem probe_pinch {Ω : Type*} [MeasurableSpace Ω] {μ : Measure ℝ}
    {s : ℝ → Measure ℝ} {a A b c : ℝ} (hs : Densities s) (ha : 0 < a)
    (hA : 0 < A) (hd : LocalDisk μ s a A) (hm : BM4 μ 0) (hb : 0 < b) (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ ν in 𝓝[>] (0:ℝ), ∀ p ∈ Ioc (0:ℝ) (b*ν),
      ∀ (m : Measure Ω) (E : Ω → ℝ) (A B : Ω → ℂ), Measurable E → Measurable A →
        Measurable B → spectrum m E A = s p → Inelastic (spectrum m E B) →
        Integrable (fun e => 1/e) (spectrum m E B) → c*p ≤ |comm (m.restrict {x | 0 < E x}) A B| →
        d / (ν*ell ν^2) ≤ staticX (spectrum m E B) + m1 (spectrum m E B)/ν^2 := by sorry

theorem cone_to_disk {μ : Measure ℝ} {s : ℝ → Measure ℝ} {a C v : ℝ}
    (ha : 0 < a) (hC : 0 < C) (hv : 0 < v) (h : Conical μ s a C v) : LocalDisk μ s a (C + 2*C^3/a^2) := by sorry

/-- Finite-volume f-sum rule and Ward identity equating contact minus current response to the longitudinal density response. -/
theorem box_ward {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {H U : Matrix ι ι ℂ} {E : ι → ℝ}
    {ψ : ι → ℂ} {V p ν : ℝ} (h : Eigenbox H U E ψ) (hv : 0 < V)
    (hp : p ≠ 0) (hn : 0 < ν) (q : ι → ℂ) : Inelastic (boxS U E V ψ q) ∧
    star ψ ⬝ᵥ (doubleCharge H q *ᵥ ψ) = (↑(V * m1 (boxS U E V ψ q)) : ℂ) ∧
    m1 (boxS U E V ψ q)/p^2 - chi (boxJ H U E V ψ q p) ν = ward (boxS U E V ψ q) p ν := by sorry

theorem local_sum_rule {ι Λ α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Fintype Λ] [Fintype α] {H U : Matrix ι ι ℂ}
    {E : ι → ℝ} {ψ : ι → ℂ} {P : α → Matrix ι ι ℂ} {n : ι → Λ → ℝ}
    {phase : Λ → ℂ} {V p C R : ℝ} (h : Eigenbox H U E ψ) (hv : 0 < V)
    (hm : LocalMoves P n phase p V C R) (hs : H = ∑ e, P e) : m1 (boxS U E V ψ (rho n phase)) ≤ C*R^2*p^2 := by sorry

/-- Passage of a uniform first-moment bound to the strictly positive-energy restriction of a weak
limit along converging momenta, retaining lines that collapse to zero before restricting. -/
theorem bulk_sum_rule {s : Measure ℝ} [IsFiniteMeasure s] {C p : ℝ}
    (h : ∀ᵐ E ∂s, 0 ≤ E) (hc : 0 ≤ C) {S : ℕ → Measure ℝ} {P : ℕ → ℝ}
    (hf : ∀ᶠ j in atTop, Inelastic (S j) ∧ m1 (S j) ≤ C*(P j)^2)
    (hp : Tendsto P atTop (𝓝 p))
    (hw : ∀ f : ℝ → ℝ, Continuous f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
      Tendsto (fun j => ∫ E, f E ∂S j) atTop (𝓝 (∫ E, f E ∂s))) :
    Inelastic (s.restrict (Ioi 0)) ∧ m1 (s.restrict (Ioi 0)) ≤ C*p^2 := by sorry

/-- Two-sided infrared bounds on (K - χ_j(iν)) / ν force zero Drude weight, finiteness of staticX j, and the optical representation. -/
theorem current_representation {j : Measure ℝ} [IsFiniteMeasure j] {K : ℝ}
    (hj : ∀ᵐ E ∂j, 0 < E) (h : Pinched (fun ν => (K-chi j ν)/ν)) :
    Optical (absorption j) ∧ IsFiniteMeasure (absorption j) ∧
    Integrable (fun E => 1/E) j ∧ K = staticX j ∧ BM4 (absorption j) 0 ∧
    ∀ ν : ℝ, 0 < ν → K-chi j ν = F (absorption j) 0 ν := by sorry

theorem dynamic_exponent {μ : Measure ℝ} {s : ℝ → Measure ℝ} {Φ : ℝ → ℝ}
    {a A X b z d₁ d₂ : ℝ} (hs : Densities s) (ha : 0 < a) (hA : 0 < A)
    (hd : LocalDisk μ s a A) (hm : BM4 μ 0) (hb : 0 < b) (hX : 0 < X)
    (h₀ : 0 < d₁) (h₁ : d₁ < d₂) (h₂ : d₂ < 1) (hz : d₂ < z)
    (h : PathScale s Φ X b z d₁) (h' : PathScale s Φ X b z d₂) :
    z = 2 ∧ ∀ σ : ℝ, Tendsto (fun ν => F μ 0 ν/ν) (𝓝[>] 0) (𝓝 σ) → Tendsto (fun y => y*Φ y) atTop (𝓝 (σ/(b*X))) := by sorry

theorem coexistence_tails {Ω : ℕ → Type*} [∀ j, Fintype (Ω j)]
    {G : ∀ j, Matrix (Ω j) (Ω j) ℂ} {M : ∀ j, Ω j → ℝ} {ψ : ∀ j, Ω j → ℂ}
    {R : ℕ → ℕ} {P : ℝ → ℝ} {l u δ C : ℝ} (hr : Tendsto R atTop atTop) (hc : SeparatedBoxes G M (fun j => (R j:ℝ)) P)
    (hl : Tendsto (fun h => (P 0-P (-h))/h) (𝓝[>] (0:ℝ)) (𝓝 l))
    (hu : Tendsto (fun h => (P h-P 0)/h) (𝓝[>] (0:ℝ)) (𝓝 u))
    (hδ : 0 < δ) (hC : 0 < C) (hg : ∀ᶠ j in atTop, (G j)ᴴ = G j ∧ G j *ᵥ ψ j = 0 ∧ sqMass (ψ j) = 1 ∧
      Layers (G j) (M j) (R j) C) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, deviation (ψ j) (M j) (R j) l u δ ≤
      2 * exp (-(c * (R j:ℝ)^3)) := by sorry

theorem charge_concentration {Ω : ℕ → Type*} [∀ j, Fintype (Ω j)]
    {G : ∀ j, Matrix (Ω j) (Ω j) ℂ} {M : ∀ j, Ω j → ℝ} {ψ : ∀ j, Ω j → ℂ}
    {R : ℕ → ℕ} {P : ℝ → ℝ} {n δ C : ℝ} (hr : Tendsto R atTop atTop) (hc : SeparatedBoxes G M (fun j => (R j:ℝ)) P)
    (hp : HasDerivAt P n 0) (hδ : 0 < δ) (hC : 0 < C)
    (hg : ∀ᶠ j in atTop, (G j)ᴴ = G j ∧ G j *ᵥ ψ j = 0 ∧ sqMass (ψ j) = 1 ∧ Layers (G j) (M j) (R j) C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, deviation (ψ j) (M j) (R j) n n δ ≤ 2 * exp (-(c * (R j:ℝ)^3)) := by sorry

/-- Penalizing exact Hermitian constraints that sum to the centered total charge N opens a neutral ground-space plateau on |t| < ε. -/
theorem additive_plateau {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {H N : Matrix ι ι ℂ} {ψ : ι → ℂ} (hn : sqMass ψ = 1)
    (A : α → Matrix ι ι ℂ) (ha : ∀ j, (A j).IsHermitian)
    (hs : ∑ j, A j = N) (hg : ∀ x, 0 ≤ energyQ H x) (hψ : H *ᵥ ψ = 0)
    (h0 : ∀ j, A j *ᵥ ψ = 0) {ε t : ℝ} (ht : |t| < ε) :
    let L := H + ε • penalty A ha - t • N
    (∃ y, sqMass y = 1 ∧ energyQ L y = 0) ∧ (∀ x, energyQ H x + (ε-|t|)*|energyQ N x| ≤ energyQ L x) ∧
    ∀ x, energyQ L x = 0 → N *ᵥ x = 0 := by sorry

theorem bm4_limits {μ : Measure ℝ} {D : ℝ} : BM4 μ D ↔ 0 < liminf (fun ν => (↑(F μ D ν/ν) : EReal)) (𝓝[>] 0) ∧
      limsup (fun ν => (↑(F μ D ν/ν) : EReal)) (𝓝[>] 0) < ⊤ := by sorry

/-- A one-sided measure on [0, ∞) contributes (2 / π) μ({0}) to the effective Drude weight,
which must vanish together with D under BM4. -/
theorem zero_frequency_atom {μ : Measure ℝ} {D : ℝ}
    (h : ∀ᵐ E ∂μ, 0 ≤ E) (hi : Integrable (fun E => 1/(1+E)) μ) (hd : 0 ≤ D) :
    Optical (μ.restrict (Ioi 0)) ∧ μ {0} < ⊤ ∧
    (∀ ν : ℝ, 0 < ν → F μ D ν = F (μ.restrict (Ioi 0)) (D+2/π*μ.real {0}) ν) ∧
    Tendsto (F μ D) (𝓝[>] 0) (𝓝 (D+2/π*μ.real {0})) ∧
    (BM4 μ D ↔ D = 0 ∧ μ {0} = 0 ∧ Pinched (fun r => mass μ r/r)) := by sorry

theorem optical_collapse {μ : Measure ℝ} [IsFiniteMeasure μ] {ν D : ℝ}
    {S : ℕ → Measure ℝ} [∀ n, IsFiniteMeasure (S n)] {d : ℕ → ℝ} (h : ∀ᵐ E ∂μ, 0 ≤ E)
    (hw : ∀ f : ℝ → ℝ, Continuous f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
      Tendsto (fun j => ∫ E, f E ∂S j) atTop (𝓝 (∫ E, f E ∂μ)))
    (hd : Tendsto d atTop (𝓝 D)) (hn : 0 < ν) : Tendsto (fun j => F (S j) (d j) ν) atTop
      (𝓝 (F (μ.restrict (Ioi 0)) (D+2/π*μ.real {0}) ν)) := by sorry

theorem ground_basis {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    {ψ : ι → ℂ} (hh : H.IsHermitian) (hg : ∀ x, 0 ≤ energyQ H x) (hψ : H *ᵥ ψ = 0) (hn : sqMass ψ = 1) :
    ∃ U E, Eigenbox H U E ψ := by sorry

theorem matrix_commutator {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {H A B U : Matrix ι ι ℂ} {ψ : ι → ℂ}
    {E : ι → ℝ} {p ν : ℝ} (h : Eigenbox H U E ψ) (ha : A.IsHermitian) (hb : B.IsHermitian) (hp : p ≠ 0) (hn : 0 < ν) :
    let a := Uᴴ *ᵥ (A *ᵥ ψ)
    let b := Uᴴ *ᵥ (B *ᵥ ψ)
    let s := spectrum Measure.count E a
    let t := spectrum Measure.count E b
    let z := comm (Measure.count.restrict {i | E i = 0}) a b
    ‖star ψ ⬝ᵥ ((A*B-B*A) *ᵥ ψ) - Complex.I * ↑z‖^2 ≤ p^2 * ward s p ν * (staticX t + m1 t / ν^2) := by sorry

theorem finite_propagation {ι A : Type*} [Fintype ι] [CStarAlgebra A] {X : ι → A} {B : A}
    {P : Finset ι} {N : ι → Finset ι} {d : ι → ℝ} {J L R t : ℝ} (h : ShortRange X B P N d J L R)
    (hJ : 0 < J) (hL : 0 < L) (ht : 0 ≤ t) (i : ι) : ‖bracket (X i) (evolve (∑ j ∈ P, X j) B t)‖ ≤
      2*J^2 * min 1 (exp (speed J L R * t - d i)) := by sorry

theorem operator_disk {μ : Measure ℝ} {s : ℝ → Measure ℝ} {a C v : ℝ}
    (ha : 0 < a) (hC : 0 < C) (hv : 0 < v) (h : BoxLimit μ s a C v) : LocalDisk μ s a (C + 2*C^3/a^2) := by sorry

theorem lehmann_transform {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {H U : Matrix ι ι ℂ} {E : ι → ℝ}
    {ψ : ι → ℂ} {ν V : ℝ} (h : Eigenbox H U E ψ) (T : Matrix ι ι ℂ) (hn : 0 < ν) (hv : 0 < V) :
    IntegrableOn (fun t => (↑(exp (-(ν*t))) : ℂ) * currentTime H ψ V T t) (Ioi 0) volume ∧
    retarded (currentTime H ψ V T) ν = -(↑(chi (lines E V (amp U ψ T) (amp U ψ Tᴴ)) ν) : ℂ) := by sorry

theorem peierls_response {ι α β : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Fintype α] [Fintype β]
    {T : α → Matrix ι ι ℂ} {Q : α → β → Matrix ι ι ℂ}
    {x : α → ℝ} {u : α × β → ℝ} {U : Matrix ι ι ℂ} {E : ι → ℝ}
    {ψ q : ι → ℂ} {p ν V : ℝ} (h : Eigenbox (∑ a, T a) U E ψ) (hv : 0 < V) (hp : p ≠ 0)
    (hc : ∀ a, Supported (T a) (Q a) (Matrix.diagonal q) (x a) (fun b => u (a,b)) p)
    (hn : 0 < ν) :
    let Z := axisCurrent (bonds T Q) (fun e => x e.1) u p
    contact T Q u ψ V p + retarded (currentTime (∑ a, T a) ψ V Z) ν = ↑(ward (boxS U E V ψ q) p ν) := by sorry

/-- Derivation of the optical representation, first-moment bounds, and scaled analytic disk
from ClosedSystem and two-sided infrared bounds, using only real-momentum weak limits
of the contact energy and finite-volume spectral measures. -/
theorem closed_system {s : ℝ → Measure ℝ} {j : Measure ℝ} {K a C v : ℝ}
    (h : ClosedSystem s j K a C v) (ha : 0 < a) (hC : 0 < C) (hv : 0 < v) (hb : Pinched (fun ν => (K-chi j ν)/ν)) :
    let J := j.restrict (Ioi 0)
    let m := absorption J
    Optical m ∧ IsFiniteMeasure m ∧ K = staticX J ∧ BM4 m 0 ∧ (∀ ν : ℝ, 0 < ν → K-chi j ν = F m 0 ν) ∧
    Densities (positiveAxis s) ∧ (∀ p ∈ Ioc (0:ℝ) 1, m1 (positiveAxis s p) ≤ C^2*p^2) ∧
    LocalDisk m (positiveAxis s) a (C^2+2*C^3/a^2) := by sorry

/-- Master Pinch theorem along one axis of a closed two-dimensional system, deriving the
cumulative optical bands, logarithmic pulse bounds, equal-time density lower bound,
hard-susceptibility decay, and strong-limit consequences without assuming an optical
density, compressibility identification, or positive path law. -/
theorem master_pinch {s : ℝ → Measure ℝ} {j : Measure ℝ} {K a C v : ℝ}
    (h : ClosedSystem s j K a C v) (ha : 0 < a) (hC : 0 < C) (hv : 0 < v) (hb : Pinched (fun ν => (K-chi j ν)/ν)) :
    let μ := absorption (j.restrict (Ioi 0))
    let S := positiveAxis s
    let lo := liminf (fun r => F μ 0 r / r) (𝓝[>] 0)
    let hi := limsup (fun r => F μ 0 r / r) (𝓝[>] 0)
    Pinched (fun r => mass μ r / r) ∧ 0 < lo ∧ 2*lo/π ≤ liminf (fun t => W μ 0 t / log t) atTop ∧
    limsup (fun t => W μ 0 t / log t) atTop ≤ 2*hi/π ∧ (↑(lo/π) : EReal) ≤
      liminf (fun p : ℝ => (↑(S0 (S p)/(p^2 * log (1/p))) : EReal)) (𝓝[>] 0) ∧
    (∀ b : ℝ → ℝ, Tendsto (fun p => b p / (p * √p * ell p)) (𝓝[>] 0) atTop →
      Tendsto (fun p => hardX (S p) (b p)) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ σ : ℝ, Tendsto (fun r => F μ 0 r/r) (𝓝[>] 0) (𝓝 σ) →
      (∀ b c : ℝ, 0 ≤ b → b < c → Tendsto (Band μ b c) (𝓝[>] 0) (𝓝 σ)) ∧
      Tendsto (fun t => W μ 0 t/log t) atTop (𝓝 (2*σ/π)) := by sorry

/-- Thermodynamic variance and covariance limits from a sequence of positive Peierls path laws
under fixed-block-count volume limits, ruling out a limiting zero-energy current atom
and establishing nonnegativity of the Drude weight D = K - staticX j. -/
theorem peierls_paths {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {ρ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (ρ n)] {X : ∀ n, ℕ → Ω n → ℝ}
    {V k : ℕ → ℝ} {Δ K : ℝ} {L : ℕ → (ℝ → ℝ) → ℝ} {j : Measure ℝ} [IsFiniteMeasure j]
    (hb : ∀ n, PathBox (ρ n) (X n) (V n) Δ (k n) (L n))
    (hs : ∀ n, stationary (ρ n) (X n)) (hd : 0 < Δ) (hk : Tendsto k atTop (𝓝 K)) (hj : ∀ᵐ E ∂j, 0 ≤ E)
    (hl : ∀ f : ℝ → ℝ, Continuous f → (∃ B : ℝ, ∀ x, |f x| ≤ B) → Tendsto (fun n => L n f) atTop (𝓝 (∫ e, f e ∂j))) :
    let μ := absorption j
    let D := K-staticX j
    j {0} = 0 ∧ Integrable (fun E => 1/E) j ∧ Optical μ ∧ 0 ≤ D ∧ (∀ ν : ℝ, 0 < ν → K-chi j ν = F μ D ν) ∧
    (∀ m k : ℕ, Tendsto (fun n => ProbabilityTheory.variance (X n (m+k)-X n k) (ρ n) / V n)
      atTop (𝓝 (W μ D (m*Δ)))) ∧ ∀ k, Tendsto (fun n => blockCov (ρ n) (X n) k/V n) atTop (𝓝 (corr μ D Δ k)) := by sorry

theorem worldline_pinch {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {X : ℕ → Ω → ℝ} {μ : Measure ℝ} {Δ : ℝ}
    (ho : Optical μ) (hd : 0 < Δ) (hs : stationary ρ X) (hm : matchesPulse ρ X μ 0 Δ) (hb : BM4 μ 0) :
    Antitone (fun n => -blockCov ρ X (n+1)) ∧ (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      c/(k:ℝ)^2 ≤ -blockCov ρ X k ∧ -blockCov ρ X k ≤ C/(k:ℝ)^2) ∧
    ¬Summable (fun i : ℕ => ((i:ℝ)+1)*|blockCov ρ X (i+1)|) ∧
    ∀ σ : ℝ, Tendsto (fun r => F μ 0 r / r) (𝓝[>] 0) (𝓝 σ) →
      Tendsto (fun k : ℕ => (k:ℝ)^2 * blockCov ρ X k) atTop (𝓝 (-σ/π)) := by sorry

theorem uniform_mixing {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ρ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (ρ n)]
    {X : ∀ n, ℕ → Ω n → ℝ} {V : ℕ → ℝ} {μ : Measure ℝ} {D Δ B C r : ℝ}
    (ho : Optical μ) (hd : 0 < Δ) (hD : 0 ≤ D) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hr : r ∈ Ico (0:ℝ) 1) (hm : ∀ᶠ n in atTop, MixingEdges (ρ n) (X n) (V n) B C r)
    (hl : ∀ k, Tendsto (fun n => blockCov (ρ n) (X n) k / V n) atTop (𝓝 (corr μ D Δ k))) :
    (∀ i : ℕ, |corr μ D Δ (i+1)| ≤ B*C*r^i) ∧ Summable (fun i : ℕ => ((i:ℝ)+1)*|corr μ D Δ (i+1)|) ∧ ¬BM4 μ D := by sorry

theorem full_circle {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {L : ℕ} {β : ℝ} {G : ℝ → ℝ}
    {m : Ω → ℕ} {x b d : Ω → ℕ → ℤ} {Y : Ω → ℝ} (hL : 0 < L) (hβ : 0 < β)
    (hp : ∀ ω, x ω (m ω) = x ω 0 ∧ Y ω = ∑ i ∈ Finset.range (m ω), (b ω i:ℝ) ∧
      ∀ i < m ω, d ω i = x ω (i+1) - x ω i + L * b ω i)
    (hy : MemLp Y 2 ρ) (hg : ∀ᶠ φ in 𝓝 0, charFun (ρ.map Y) φ = (↑(exp (-β*(G φ-G 0))) : ℂ)) :
    let X := fun ω => ∑ i ∈ Finset.range (m ω), (d ω i:ℝ)
    X = (fun ω => L * Y ω) ∧ (∫ ω, Y ω ∂ρ) = 0 ∧ HasDerivAt G 0 0 ∧
    HasDerivAt (deriv G) (ProbabilityTheory.variance Y ρ / β) 0 ∧
    ProbabilityTheory.variance X ρ / (L:ℝ)^2 = ProbabilityTheory.variance Y ρ := by sorry

theorem susceptibility_scale {μ : Measure ℝ} {s : ℝ → Measure ℝ} {a A ε : ℝ}
    (hs : Densities s) (ha : 0 < a) (hA : 0 < A) (hd : LocalDisk μ s a A) (hb : BM4 μ 0) (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ p in 𝓝[>] (0:ℝ),
      let b := B * p * √p * ell p
      let Y := extX ((s p).restrict (Ioo 0 b))
      hardX (s p) b < ε ∧ extX (s p) = ENNReal.ofReal (hardX (s p) b) + Y ∧ (extX (s p) = ⊤ → Y = ⊤) ∧
      ∀ c : ℝ, ε < c → ENNReal.ofReal c ≤ extX (s p) → ENNReal.ofReal (c-ε) ≤ Y := by sorry

theorem square_to_closed {s : ℝ → Measure ℝ} {j : Measure ℝ} {K : ℝ} (h : SquareLimit s j K) :
    ∃ a C v, 0 < a ∧ 0 < C ∧ 0 < v ∧ ClosedSystem s j K a C v := by sorry

/-- Concrete microscopic Master Pinch theorem on square-torus tensor products, deriving the
Ward, locality, optical, logarithmic, and density conclusions without assuming a spectral gap. -/
theorem square_pinch {s : ℝ → Measure ℝ} {j : Measure ℝ} {K : ℝ}
    (h : SquareLimit s j K) (hb : Pinched (fun ν => (K-chi j ν)/ν)) :
    let J := j.restrict (Ioi 0)
    let μ := absorption J
    let S := positiveAxis s
    let lo := liminf (fun r => F μ 0 r / r) (𝓝[>] 0)
    let hi := limsup (fun r => F μ 0 r / r) (𝓝[>] 0)
    Optical μ ∧ IsFiniteMeasure μ ∧ K = staticX J ∧ BM4 μ 0 ∧ (∀ ν : ℝ, 0 < ν → K-chi j ν = F μ 0 ν) ∧
    (∃ a B : ℝ, 0 < a ∧ 0 < B ∧ ∀ᶠ ν in 𝓝[>] (0:ℝ), ∀ p : ℝ, |p| ≤ a*ν → |response μ S ν p| ≤ B * ν * ell ν ^ 2 ∧
      |response μ S ν p - F μ 0 ν| ≤ B * p^2 * ell ν ^ 4 / ν) ∧ Pinched (fun r => mass μ r / r) ∧
    0 < lo ∧ 2*lo/π ≤ liminf (fun t => W μ 0 t / log t) atTop ∧ limsup (fun t => W μ 0 t / log t) atTop ≤ 2*hi/π ∧
    (↑(lo/π) : EReal) ≤ liminf (fun p : ℝ => (↑(S0 (S p)/(p^2 * log (1/p))) : EReal)) (𝓝[>] 0) ∧
    (∀ b : ℝ → ℝ, Tendsto (fun p => b p / (p * √p * ell p)) (𝓝[>] 0) atTop →
      Tendsto (fun p => hardX (S p) (b p)) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ σ : ℝ, Tendsto (fun r => F μ 0 r/r) (𝓝[>] 0) (𝓝 σ) →
      (∀ b c : ℝ, 0 ≤ b → b < c → Tendsto (Band μ b c) (𝓝[>] 0) (𝓝 σ)) ∧
      Tendsto (fun t => W μ 0 t/log t) atTop (𝓝 (2*σ/π)) := by sorry

/-- Construction of a stationary real increment process matching pulse μ D (n Δ) with
measure-preserving time shifts, without imposing occupation-number or microscopic jump rules. -/
theorem realize_response {μ : Measure ℝ} {D Δ : ℝ} (ho : Optical μ) (hD : 0 ≤ D) (hd : 0 < Δ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (X : ℕ → Ω → ℝ),
      IsProbabilityMeasure ρ ∧ stationary ρ X ∧ matchesPulse ρ X μ D Δ ∧
      ∀ k : ℕ, ∃ T : Ω → Ω, MeasurePreserving T ρ ρ ∧ ∀ n : ℕ, X (n+k) - X k = (X n-X 0) ∘ T := by sorry

/-- Exact logarithmic endpoint coefficients with bounded remainder whenever the excess of
F_x(0) / x outside [l, u] is integrable against dx / x near zero. -/
theorem integrable_envelopes {μ : Measure ℝ} {s l u : ℝ} {e : ℝ → ℝ}
    (ho : Optical μ) (hs : 0 < s) (hi : IntegrableOn e (Ioc 0 s))
    (h : ∀ x ∈ Ioc (0:ℝ) s, l/x - e x ≤ F μ 0 x/x^2 ∧ F μ 0 x/x^2 ≤ u/x + e x) : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      2*l/π * log t - C ≤ W μ 0 t ∧ W μ 0 t ≤ 2*u/π * log t + C := by sorry

/-- Cubic exponential box-charge concentration tails on square-torus tensor products from
isolated-subsquare pressure limits, permitting a subarea ground-energy excess G = o(r²). -/
theorem square_concentration {N d R : ℕ} [NeZero d] {J l u δ : ℝ}
    {L r : ℕ → ℕ} {P : ℝ → ℝ} {b : ∀ j, Fin N → Cell (L j)}
    {T : ∀ j, Cell (L j) → Matrix (Config (L j) d) (Config (L j) d) ℂ}
    {n : ∀ j, Cell (L j) → Fin d → ℝ} {ψ : ∀ j, Config (L j) d → ℂ} {G : ℕ → ℝ}
    (hJ : 0 < J) (hδ : 0 < δ) (hr : Tendsto r atTop atTop)
    (hh : ∀ᶠ j in atTop, r j ≤ L j+1 ∧ CellTerms (T j) (n j) (b j) R J ∧ (∑ a, T j a) *ᵥ ψ j = 0 ∧ sqMass (ψ j) = 1 ∧
      ∀ x, -(G j)*sqMass x ≤ energyQ (∑ a, T j a) x) (hg : Tendsto (fun j => G j / (r j:ℝ)^2) atTop (𝓝 0))
    (hp : ∀ᶠ t in 𝓝 (0:ℝ), Tendsto (fun j => bottomEnergy
      (biased (openBox (r j) (b j) (T j)) (totalIn (r j) (n j)) t) / (r j:ℝ)^2) atTop (𝓝 (-P t)))
    (hl : Tendsto (fun h => (P 0-P (-h))/h) (𝓝[>] (0:ℝ)) (𝓝 l))
    (hu : Tendsto (fun h => (P h-P 0)/h) (𝓝[>] (0:ℝ)) (𝓝 u)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, deviation (ψ j) (totalIn (r j) (n j)) (r j) l u δ ≤ 2*exp (-(c*(r j:ℝ)^3)) := by sorry

/-- Combined square-torus theorem deriving both SquareLimit and the inverse-square positive-path covariance bounds. -/
theorem square_paths {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] {ρ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (ρ i)] {X : ∀ i, ℕ → Ω i → ℝ} {L : ℕ → ℕ} {N d R : ℕ}
    {B K Δ : ℝ} {k : ℕ → ℝ} {S : ℕ → ℝ → Measure ℝ} {J : ℕ → Measure ℝ}
    {s : ℝ → Measure ℝ} {j : Measure ℝ} (hd : 0 < Δ) (hL : Tendsto L atTop atTop) (hB : 0 < B)
    (hp : ∀ i, PulsedSquare (ρ i) (X i) (L i) N d R B (k i) Δ (S i) (J i))
    (hk : Tendsto k atTop (𝓝 K)) (hj : SpectralLimit J j)
    (hs : ∀ p ∈ Ioc (0:ℝ) 1, SpectralLimit (fun i => S i (snapped (L i) p)) (s p))
    (hb : Pinched (fun ν => (K-chi j ν)/ν)) :
    let V := fun i => ((L i:ℝ)+1)^2
    let μ := absorption j
    SquareLimit s j K ∧ j {0} = 0 ∧ K = staticX j ∧ Optical μ ∧ BM4 μ 0 ∧
    (∀ n l : ℕ, Tendsto (fun i => ProbabilityTheory.variance (X i (n+l)-X i l) (ρ i)/V i)
      atTop (𝓝 (W μ 0 (n*Δ)))) ∧ (∀ l, Tendsto (fun i => blockCov (ρ i) (X i) l/V i) atTop (𝓝 (corr μ 0 Δ l))) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ l : ℕ, 1 ≤ l → c/(l:ℝ)^2 ≤ -corr μ 0 Δ l ∧ -corr μ 0 Δ l ≤ C/(l:ℝ)^2) ∧
    ∀ σ : ℝ, Tendsto (fun ν => (K-chi j ν)/ν) (𝓝[>] 0) (𝓝 σ) →
      Tendsto (fun l : ℕ => (l:ℝ)^2*corr μ 0 Δ l) atTop (𝓝 (-σ/π)) := by sorry

/-- A pointwise right limit of the full infrared optical density implies convergence of the Matsubara slope. -/
theorem density_sufficient {μ : Measure ℝ} {f : ℝ → ℝ} {a σ : ℝ} (ho : Optical μ)
    (ha : 0 < a) (hm : AEStronglyMeasurable f (volume.restrict (Ioc 0 a)))
    (hn : ∀ᵐ E ∂volume.restrict (Ioc 0 a), 0 ≤ f E) (hd : μ.restrict (Ioc 0 a) =
      (volume.restrict (Ioc 0 a)).withDensity (fun E => ENNReal.ofReal (f E)))
    (ht : Tendsto f (𝓝[>] 0) (𝓝 σ)) : Tendsto (fun r => F μ 0 r / r) (𝓝[>] 0) (𝓝 σ) := by sorry

theorem optical_laplace {μ : Measure ℝ} {σ : ℝ} (ho : Optical μ) :
    Tendsto (fun r => F μ 0 r/r) (𝓝[>] 0) (𝓝 σ) ↔
      Tendsto (fun t => t*densityTime μ t) atTop (𝓝 σ) := by sorry

theorem optical_dilations {μ : Measure ℝ} {a b σ τ : ℝ} (ho : Optical μ)
    (ha : 1 < a) (hb : 1 < b) (hi : Irrational (log a/log b)) :
    (Tendsto (opticalRatio μ a) atTop (𝓝 σ) ∧ Tendsto (opticalRatio μ b) atTop (𝓝 τ)) ↔
      σ = τ ∧ Tendsto (fun r => F μ 0 r/r) (𝓝[>] 0) (𝓝 σ) := by sorry

theorem single_ratio_counterexample :
    ∃ μ : Measure ℝ, Optical μ ∧ BM4 μ 0 ∧ IsProbabilityMeasure μ ∧
      (∃ s : Set ℝ, s.Countable ∧ μ sᶜ = 0) ∧ (∀ n : ℕ, 0 < n → μ.real {(1/2:ℝ)^n} = (1/2:ℝ)^n) ∧
      (∀ t > 0, opticalRatio μ 2 t = (1-exp (-t))/log 2) ∧
      Tendsto (opticalRatio μ 2) atTop (𝓝 (1/log 2)) ∧
      (¬ ∃ τ : ℝ, Tendsto (opticalRatio μ 3) atTop (𝓝 τ)) ∧
      ¬ ∃ σ : ℝ, Tendsto (fun r => F μ 0 r/r) (𝓝[>] 0) (𝓝 σ) := by sorry

theorem square_upper {s : ℝ → Measure ℝ} {j : Measure ℝ} {K : ℝ}
    (hs : SquareLimit s j K) (hu : UpperAt (fun ν => (K-chi j ν)/ν)) :
    let m := j.restrict (Ioi 0)
    Optical (absorption m) ∧ IsFiniteMeasure (absorption m) ∧
    Integrable (fun E => 1/E) m ∧ K = staticX m ∧ ∀ ν > 0, K-chi j ν = F (absorption m) 0 ν := by sorry

theorem momentum_no_log {s : ℝ → Measure ℝ} {j : Measure ℝ} {K : ℝ}
    (hs : SquareLimit s j K) (hu : UpperAt (fun ν => (K-chi j ν)/ν)) :
    ∃ d M L : ℝ, 0 < d ∧ 0 < M ∧ 0 < L ∧
      ∀ᶠ ν in 𝓝[>] (0:ℝ), ∀ p ∈ Ioc (0:ℝ) d,
        let Y := ward (positiveAxis s p) p ν
        0 ≤ Y ∧ Y ≤ M*(ν+p) ∧ |Y - (K-chi j ν)| ≤ L*p^2/ν := by sorry

theorem density_filter {s : ℝ → Measure ℝ} {j : Measure ℝ} {K : ℝ} {p g : ℝ → ℝ}
    (hs : SquareLimit s j K) (hp : LongWave p) (hg : Continuous g)
    (ht : Tendsto (fun u => (1+u^2)*g u) atTop (𝓝 0)) (hpos : ∀ x, 0 ≤ x → 0 < g x) :
    LateBounds (densityTest (positiveAxis s) p g) ↔ Pinched (fun r => (K-chi j r)/r) := by sorry

theorem moving_weak {s : ℝ → Measure ℝ} {j : Measure ℝ} {K σ c : ℝ} {p g : ℝ → ℝ}
    (hs : SquareLimit s j K) (hp : LongWave p) (hg : Continuous g)
    (ht : Tendsto (fun u => (1+u^2)*g u) atTop (𝓝 c))
    (h : Tendsto (fun r => (K-chi j r)/r) (𝓝[>] 0) (𝓝 σ)) :
    Tendsto (densityTest (positiveAxis s) p g) atTop (𝓝 (σ * ∫ x in Ioi (0:ℝ), g x)) := by sorry

theorem density_ratio_bounds {s : ℝ → Measure ℝ} {j : Measure ℝ} {K a : ℝ} {p : ℝ → ℝ}
    (hs : SquareLimit s j K) (hp : LongWave p) (ha : 1 < a) :
    LateBounds (densityRatio (positiveAxis s) p a) ↔ Pinched (fun r => (K-chi j r)/r) := by sorry

theorem density_optical_comparison {s : ℝ → Measure ℝ} {j : Measure ℝ} {K a : ℝ} {p : ℝ → ℝ}
    (hs : SquareLimit s j K) (hp : LongWave p) (ha : 1 < a) (hu : UpperAt (fun r => (K-chi j r)/r)) :
    Tendsto (fun t => densityRatio (positiveAxis s) p a t -
      opticalRatio (absorption (j.restrict (Ioi 0))) a t) atTop (𝓝 0) := by sorry

theorem density_ratio_limit {s : ℝ → Measure ℝ} {j : Measure ℝ} {K a σ : ℝ} {p : ℝ → ℝ}
    (hs : SquareLimit s j K) (hp : LongWave p) (ha : 1 < a)
    (h : Tendsto (fun r => (K-chi j r)/r) (𝓝[>] 0) (𝓝 σ)) :
    Tendsto (densityRatio (positiveAxis s) p a) atTop (𝓝 σ) := by sorry

theorem two_time_ratios {s : ℝ → Measure ℝ} {j : Measure ℝ} {K a b σ τ : ℝ} {p q : ℝ → ℝ}
    (hs : SquareLimit s j K) (hp : LongWave p) (hq : LongWave q)
    (ha : 1 < a) (hb : 1 < b) (hi : Irrational (log a/log b))
    (h : Tendsto (densityRatio (positiveAxis s) p a) atTop (𝓝 σ))
    (h' : Tendsto (densityRatio (positiveAxis s) q b) atTop (𝓝 τ)) :
    σ = τ ∧ Tendsto (fun r => (K-chi j r)/r) (𝓝[>] 0) (𝓝 σ) := by sorry

theorem two_three_criterion {s : ℝ → Measure ℝ} {j : Measure ℝ} {K σ : ℝ} {p : ℝ → ℝ}
    (hs : SquareLimit s j K) (hp : LongWave p) :
    Tendsto (fun r => (K-chi j r)/r) (𝓝[>] 0) (𝓝 σ) ↔
      Tendsto (densityRatio (positiveAxis s) p 2) atTop (𝓝 σ) ∧
      Tendsto (densityRatio (positiveAxis s) p 3) atTop (𝓝 σ) := by sorry

theorem density_derivative {s : ℝ → Measure ℝ} {p : ℝ → ℝ} (hs : Densities s) (hp : LongWave p) :
    ∀ᶠ t in atTop, densityRate s p t = -π*t*deriv (densityTime (s (p t))) t / p t^2 := by sorry

theorem density_rate_test {s : ℝ → Measure ℝ} {j : Measure ℝ} {K σ : ℝ} {p : ℝ → ℝ}
    (hs : SquareLimit s j K) (hp : LongWave p) :
    (LateBounds (densityRate (positiveAxis s) p) ↔ Pinched (fun r => (K-chi j r)/r)) ∧
    (Tendsto (fun r => (K-chi j r)/r) (𝓝[>] 0) (𝓝 σ) ↔
      Tendsto (densityRate (positiveAxis s) p) atTop (𝓝 σ)) := by sorry

theorem adjacent_bounds {s : ℝ → Measure ℝ} {j : Measure ℝ} {K Δ : ℝ} {p : ℕ → ℝ}
    (hs : SquareLimit s j K) (hd : 0 < Δ) (hp : ∀ᶠ n in atTop, 0 < p n)
    (ht : Tendsto (fun n : ℕ => p n*n) atTop (𝓝 0)) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop, c ≤ adjacent (positiveAxis s) p Δ n ∧
      adjacent (positiveAxis s) p Δ n ≤ C) ↔ Pinched (fun r => (K-chi j r)/r) := by sorry

theorem adjacent_limit {s : ℝ → Measure ℝ} {j : Measure ℝ} {K Δ σ : ℝ} {p : ℕ → ℝ}
    (hs : SquareLimit s j K) (hd : 0 < Δ) (hp : ∀ᶠ n in atTop, 0 < p n)
    (ht : Tendsto (fun n : ℕ => p n*n) atTop (𝓝 0)) :
    Tendsto (fun r => (K-chi j r)/r) (𝓝[>] 0) (𝓝 σ) ↔
      Tendsto (adjacent (positiveAxis s) p Δ) atTop (𝓝 σ) := by sorry

theorem dynamic_band {s : ℝ → Measure ℝ} {j : Measure ℝ} {K σ u v : ℝ} {p : ℝ → ℝ}
    (hs : SquareLimit s j K) (hp : LongWave p)
    (hg : Tendsto (fun r => (K-chi j r)/r) (𝓝[>] 0) (𝓝 σ)) (hu : 0 < u) (huv : u < v) :
    Tendsto (fun t => (s (p t)).real (Ioc (u/t) (v/t)) / p t^2) atTop (𝓝 (σ/π * log (v/u))) := by sorry

theorem hard_window_limit {s : ℝ → Measure ℝ} {j : Measure ℝ} {K σ u : ℝ} {p : ℝ → ℝ}
    (hs : SquareLimit s j K) (hp : LongWave p)
    (hg : Tendsto (fun r => (K-chi j r)/r) (𝓝[>] 0) (𝓝 σ)) (hu : 0 < u) :
    Tendsto (fun t => t⁻¹ * hardX (s (p t)) (u/t) / p t^2) atTop (𝓝 (2*σ/(π*u))) := by sorry

theorem hard_no_log {s : ℝ → Measure ℝ} {j : Measure ℝ} {K : ℝ}
    (hs : SquareLimit s j K) (hu : UpperAt (fun r => (K-chi j r)/r)) :
    let S := positiveAxis s
    (∃ B : ℝ, 0 < B ∧ ∀ᶠ p in 𝓝[>] (0:ℝ), ∀ b > 0,
      0 ≤ hardX (S p) b ∧ hardX (S p) b ≤ B*(p^2/b + p^3/b^2)) ∧
    ∀ b : ℝ → ℝ, Tendsto (fun p => b p/(p*√p)) (𝓝[>] 0) atTop →
      Tendsto (fun p => hardX (S p) (b p)) (𝓝[>] 0) (𝓝 0) := by sorry

theorem susceptibility_no_log {s : ℝ → Measure ℝ} {j : Measure ℝ} {K ε : ℝ}
    (hs : SquareLimit s j K) (hu : UpperAt (fun r => (K-chi j r)/r)) (he : 0 < ε) :
    let S := positiveAxis s
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ p in 𝓝[>] (0:ℝ),
      let b := B*p*√p
      let Y := extX ((S p).restrict (Ioo 0 b))
      hardX (S p) b < ε ∧ extX (S p) = ENNReal.ofReal (hardX (S p) b) + Y ∧
      (extX (S p) = ⊤ → Y = ⊤) ∧
      ∀ c : ℝ, ε < c → ENNReal.ofReal c ≤ extX (S p) → ENNReal.ofReal (c-ε) ≤ Y := by sorry

theorem commutator_no_log {Ω : Type*} [MeasurableSpace Ω] {s : ℝ → Measure ℝ} {j : Measure ℝ} {K c : ℝ}
    (h : SquareLimit s j K) (hu : UpperAt (fun ν => (K-chi j ν)/ν)) (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ p in 𝓝[>] (0:ℝ), ∀ ν > 0,
      ∀ (m : Measure Ω) (E : Ω → ℝ) (A B : Ω → ℂ), Measurable E → Measurable A →
        Measurable B → spectrum m E A = positiveAxis s p → Inelastic (spectrum m E B) →
        Integrable (fun e => 1/e) (spectrum m E B) → c*p ≤ |comm (m.restrict {x | 0 < E x}) A B| →
        d/(ν+p) ≤ staticX (spectrum m E B) + m1 (spectrum m E B)/ν^2 := by sorry

theorem integrated_weight {s : ℝ → Measure ℝ} {j : Measure ℝ} {K : ℝ}
    (hs : SquareLimit s j K) (hu : UpperAt (fun r => (K-chi j r)/r)) :
    let μ := absorption (j.restrict (Ioi 0))
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ p ∈ Ioc (0:ℝ) r,
      |(s p).real (Ici r)/p^2 - W μ 0 r⁻¹/2| ≤ B := by sorry

theorem integrated_weight_limit {s : ℝ → Measure ℝ} {j : Measure ℝ} {K σ : ℝ} {p : ℝ → ℝ}
    (hs : SquareLimit s j K) (hg : Tendsto (fun r => (K-chi j r)/r) (𝓝[>] 0) (𝓝 σ))
    (hp : ∀ᶠ r in 𝓝[>] (0:ℝ), p r ∈ Ioc (0:ℝ) r) :
    Tendsto (fun r => (s (p r)).real (Ici r)/(p r^2 * log (1/r))) (𝓝[>] 0) (𝓝 (σ/π)) := by sorry

theorem sampled_ratios {s : ℝ → Measure ℝ} {j : Measure ℝ} {K a : ℝ} {T p : ℕ → ℝ}
    (hs : SquareLimit s j K) (ha : 1 < a) (hT : StrictMono T) (hu : Tendsto T atTop atTop)
    (hd : Tendsto (fun n => T (n+1)/T n) atTop (𝓝 1))
    (hp : ∀ᶠ n in atTop, 0 < p n) (ht : Tendsto (fun n => p n*T n) atTop (𝓝 0)) :
    let A := fun b n => densityRatio (positiveAxis s) (fun _ => p n) b (T n)
    ((∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop, c ≤ A a n ∧ A a n ≤ C) ↔ Pinched (fun r => (K-chi j r)/r)) ∧
    ∀ b σ τ : ℝ, 1 < b → Irrational (log a/log b) →
      ((Tendsto (A a) atTop (𝓝 σ) ∧ Tendsto (A b) atTop (𝓝 τ)) ↔
        σ = τ ∧ Tendsto (fun r => (K-chi j r)/r) (𝓝[>] 0) (𝓝 σ)) := by sorry

end Pinch
