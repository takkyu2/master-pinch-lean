module

public import Mathlib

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

end Pinch
