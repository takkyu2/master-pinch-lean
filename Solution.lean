module

public import Pinch.Discrete
public import Pinch.Endpoint
public import Pinch.Bulk
public import Pinch.Exclusion
public import Pinch.Cone
public import Pinch.Thermodynamic
public import Pinch.Kubo
public import Pinch.Dynamic
public import Pinch.Penalty
public import Pinch.Drude
public import Pinch.MatrixProbe
public import Pinch.BoxKernel
public import Pinch.Closed
public import Pinch.PathBox
public import Pinch.AllLag
public import Pinch.Markov
public import Pinch.Winding
public import Pinch.Soft
public import Pinch.SquareLimit
public import Pinch.Dini
public import Pinch.PureAtoms
public import Pinch.Process
public import Pinch.GroundCut
public import Pinch.PulsedSquare
public import Pinch.Observables
public import Pinch.GridRatios

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

theorem regular_weight {μ : Measure ℝ} : (Optical μ ↔ (∀ᵐ E ∂μ, 0 < E) ∧ μ (Ioc 0 1) < ⊤ ∧
      IntegrableOn (fun E : ℝ => 1/E) (Ici 1) μ) ∧ (Optical μ → μ {0} = 0) :=
  ⟨ultraviolet, no_regular_atom⟩

theorem optical_bands {μ : Measure ℝ} {D : ℝ} (h : Optical μ) (hd : 0 ≤ D) : Tendsto (F μ D) (𝓝[>] 0) (𝓝 D) ∧
    (BM4 μ D ↔ D = 0 ∧ Pinched (fun r => mass μ r / r)) :=
  ⟨h.F_limit D, bands_iff h hd⟩

theorem relative_bands {μ : Measure ℝ} (h : Optical μ) : (BM4 μ 0 ↔ ∃ a b : ℝ, 0 < a ∧ a < b ∧ Pinched (Band μ a b)) ∧
    (BM4 μ 0 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a b : ℝ, 0 ≤ a → a < b → C*a < c*b →
      ∀ᶠ r in 𝓝[>] 0, (c*b-C*a)/(b-a) ≤ Band μ a b r ∧ Band μ a b r ≤ (C*b-c*a)/(b-a)) :=
  ⟨fixed_band_iff h, wide_bands h⟩

/-- Convergence on a single fixed positive-width band at all small scales is equivalent to slope convergence, including σ = 0. -/
theorem band_limit {μ : Measure ℝ} {a b σ : ℝ} (h : Optical μ) (ha : 0 ≤ a) (hab : a < b) :
    Tendsto (fun r => F μ 0 r / r) (𝓝[>] 0) (𝓝 σ) ↔ Tendsto (Band μ a b) (𝓝[>] 0) (𝓝 σ) :=
  ⟨fun hs => all_bands h (cumulative_limit h (slope_limit_iff.mp hs)) ha hab,
    fun hs => slope_limit_iff.mpr (abelian h (one_band_limit h ha hab hs))⟩

theorem weak_scaling {μ : Measure ℝ} {σ : ℝ} (h : Optical μ) : Tendsto (fun r => F μ 0 r / r) (𝓝[>] 0) (𝓝 σ) ↔
    ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g → Tendsto (fun r => (∫ E, g (E/r) ∂μ) / r) (𝓝[>] 0)
        (𝓝 (σ * ∫ u in Ioi (0 : ℝ), g u)) :=
  ⟨fun hs _ => weak_compact h hs,
    fun hw => slope_limit_iff.mpr (abelian h (mass_of_weak h hw))⟩

theorem pulse_response {μ : Measure ℝ} {t : ℝ} (h : Optical μ) (D : ℝ) (ht : 0 ≤ t) :
    IntegrableOn (fun ν => (1-cos (ν*t))*F μ D ν / ν^2) (Ioi (0:ℝ)) volume ∧
    Integrable (fun E => (1-exp (-(t*E)))/E) μ ∧ pulse μ D t = W μ D t :=
  ⟨pulse_int h ht D, h.int_w ht, pulse_identity h ht D⟩

theorem pulse_cutoff {μ : Measure ℝ} {r : ℝ} (h : Optical μ) (hr : 0 < r) :
    |W μ 0 r⁻¹ - 2/π * ∫ ν in Ioi r, F μ 0 ν / ν^2| ≤ 2 * (F μ 0 r / r) :=
  cutoff_error h hr

/-- Uniform infrared bounds yield exact logarithmic endpoint coefficients with bounded remainder, while limit envelopes require arbitrarily small slack. -/
theorem logarithmic {μ : Measure ℝ} {l u : ℝ} (h : Optical μ) :
    ((∀ᶠ r in 𝓝[>] 0, l ≤ F μ 0 r / r ∧ F μ 0 r / r ≤ u) → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
        2*l/π * log t - C ≤ W μ 0 t ∧ W μ 0 t ≤ 2*u/π * log t + C) ∧
    (Envelope μ l u → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      2*(l-ε)/π * log t - C ≤ W μ 0 t ∧ W μ 0 t ≤ 2*(u+ε)/π * log t + C) :=
  ⟨log_uniform h, log_envelope h⟩

theorem lower_upper {μ : Measure ℝ} (h : Optical μ) (hb : BM4 μ 0) : 0 < liminf (fun r => F μ 0 r / r) (𝓝[>] 0) ∧
    2 * liminf (fun r => F μ 0 r / r) (𝓝[>] 0) / π ≤ liminf (fun t => W μ 0 t / log t) atTop ∧
    liminf (fun t => W μ 0 t / log t) atTop ≤ limsup (fun t => W μ 0 t / log t) atTop ∧
    limsup (fun t => W μ 0 t / log t) atTop ≤ 2 * limsup (fun r => F μ 0 r / r) (𝓝[>] 0) / π :=
  ⟨hb.limits.1, log_liminf_limsup h hb⟩

theorem strong_log {μ : Measure ℝ} {σ : ℝ} (h : Optical μ) (hs : Tendsto (fun r => F μ 0 r / r) (𝓝[>] 0) (𝓝 σ)) :
    Tendsto (fun t => W μ 0 t / log t) atTop (𝓝 (2*σ/π)) :=
  log_limit h hs

theorem atomic_gaps : ∃ μ : Measure ℝ, Optical μ ∧ BM4 μ 0 ∧ IsProbabilityMeasure μ ∧
      (∃ t : Set ℝ, t.Countable ∧ μ tᶜ = 0) ∧ (¬ μ ≪ volume) ∧ (∀ n : ℕ, 0 < n → μ.real {(1/2:ℝ)^n} = (1/2:ℝ)^n) ∧
      (∀ n : ℕ, μ (Ioc ((1/2:ℝ)^n) ((3/2)*(1/2:ℝ)^n)) = 0) ∧
      ¬ ∃ σ : ℝ, Tendsto (fun r => F μ 0 r / r) (𝓝[>] 0) (𝓝 σ) :=
  ⟨rounded dyad,dyad_regular,dyad_pinch,dyad_atomic.1,dyad_atomic.2.1,
    dyad_atomic.2.2,dyad_size,dyad_gap,dyad_no_slope⟩

theorem atomic_limit : ∃ μ : Measure ℝ, Optical μ ∧ IsProbabilityMeasure μ ∧
      (∃ t : Set ℝ, t.Countable ∧ μ tᶜ = 0) ∧ (¬ μ ≪ volume) ∧
      (∀ n : ℕ, 0 < n → μ.real {1/(n:ℝ)} = 1/(n:ℝ)-1/(n+1:ℝ)) ∧ Tendsto (fun r => F μ 0 r / r) (𝓝[>] 0) (𝓝 1) ∧
      ∀ a b : ℝ, 0 ≤ a → a < b → Tendsto (Band μ a b) (𝓝[>] 0) (𝓝 1) :=
  ⟨rounded recip,recip_regular,recip_atomic.1,recip_atomic.2.1,recip_atomic.2.2,recip_size,
    slope_limit_iff.mpr (abelian recip_regular recip_cum), fun _ _ => all_bands recip_regular recip_cum⟩

theorem unbounded_error {a : ℝ} (ha : |a| = 1) : Optical (exampleWeight a) ∧ IsFiniteMeasure (exampleWeight a) ∧
    Tendsto (fun r => F (exampleWeight a) 0 r / r) (𝓝[>] 0) (𝓝 1) ∧ (∃ C : ℝ, ∀ᶠ t in atTop,
      |W (exampleWeight a) 0 t - 2/π * (log t+a*log (log t))| ≤ C) ∧
    Tendsto (fun t => a * (W (exampleWeight a) 0 t - 2/π * log t)) atTop atTop :=
  ⟨slow_optical ha.le,slow_finite ha.le,slow_slope ha.le,slow_remainder ha.le,endpoint_failure ha⟩

theorem pulse_variance {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {X : ℕ → Ω → ℝ} {μ : Measure ℝ} {D Δ : ℝ}
    (ho : Optical μ) (hd : 0 < Δ) (hs : stationary ρ X) (hm : matchesPulse ρ X μ D Δ) :
    (∀ n k : ℕ, ProbabilityTheory.variance (X (n+k) - X k) ρ = W μ D (n*Δ)) ∧ blockCov ρ X = corr μ D Δ :=
  ⟨fun n k => variance_response ho hd hs hm k n,block_corr ho hd hs hm⟩

/-- Varying finite-volume probability spaces yield thermodynamic variance and covariance limits
when normalized characteristic curvatures converge at every fixed block length. -/
theorem thermodynamic_covariance {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    {ρ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (ρ j)]
    {X : ∀ j, ℕ → Ω j → ℝ} {V : ℕ → ℝ} {μ : Measure ℝ} {D Δ : ℝ}
    (ho : Optical μ) (hd : 0 < Δ) (hs : ∀ j, stationary (ρ j) (X j))
    (hm : ∀ n : ℕ, Tendsto (fun j => curvature (ρ j) (X j n - X j 0) / V j)
      atTop (𝓝 (pulse μ D (n*Δ)))) :
    (∀ n k : ℕ, Tendsto (fun j => ProbabilityTheory.variance (X j (n+k) - X j k) (ρ j) / V j)
      atTop (𝓝 (W μ D (n*Δ)))) ∧ ∀ k, Tendsto (fun j => blockCov (ρ j) (X j) k / V j) atTop (𝓝 (corr μ D Δ k)) :=
  bulk ho hd hs hm

theorem anticorrelation {μ : Measure ℝ} {D Δ : ℝ} (ho : Optical μ) (hd : 0 < Δ) : (∀ n, corr μ D Δ (n+1) ≤ 0) ∧
    (∀ n : ℕ, W μ D (n*Δ) = n*corr μ D Δ 0 + 2 * ∑ i ∈ Finset.range n, ((n:ℝ)-(i+1))*corr μ D Δ (i+1)) ∧
    HasSum (fun n => corr μ D Δ (n+1)) ((D*Δ-corr μ D Δ 0)/2) :=
  let h := corr_agrees μ D Δ
  ⟨h.nonpos ho,h.finite ho hd,h.hasSum ho hd⟩

theorem first_moment {μ : Measure ℝ} {D Δ : ℝ} (ho : Optical μ) (hd : 0 < Δ) : ((∀ n, 0 ≤ corr μ D Δ (n+1)) →
      D*Δ = corr μ D Δ 0 ∧ ∀ n : ℕ, W μ D (n*Δ) = n*corr μ D Δ 0) ∧
    (Summable (fun i : ℕ => ((i:ℝ)+1)*|corr μ D Δ (i+1)|) → ∀ n : ℕ, |W μ D (n*Δ) - n*(D*Δ)| ≤
        2 * ∑' i : ℕ, ((i:ℝ)+1)*|corr μ D Δ (i+1)|) :=
  ⟨(corr_agrees μ D Δ).positive ho hd,(corr_agrees μ D Δ).bounded ho hd⟩

theorem inverse_square_tail {μ : Measure ℝ} {Δ : ℝ} (ho : Optical μ) (hd : 0 < Δ) (hb : BM4 μ 0) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ k : ℕ in atTop, c/(k:ℝ)^2 ≤ -corr μ 0 Δ k ∧ -corr μ 0 Δ k ≤ C/(k:ℝ)^2) ∧
    ¬Summable (fun i : ℕ => ((i:ℝ)+1)*|corr μ 0 Δ (i+1)|) :=
  by
    have h := inverse_square ho hd hb
    refine ⟨h,?_⟩
    obtain ⟨c,C,hc,_,h⟩ := h
    exact bad_moment hc (h.mono fun _ hh => hh.1)

theorem inverse_square_limit {μ : Measure ℝ} {Δ σ : ℝ} (ho : Optical μ) (hd : 0 < Δ)
    (hl : Tendsto (fun r => F μ 0 r / r) (𝓝[>] 0) (𝓝 σ)) :
    Tendsto (fun k : ℕ => (k:ℝ)^2 * corr μ 0 Δ k) atTop (𝓝 (-σ/π)) :=
  cov_limit ho hd hl

/-- Spectral sum rule, monotonicity, and finite-momentum static inequalities holding without
a propagation-velocity bound; only the final inequality assumes a finite inverse moment. -/
theorem spectral_rules {s : Measure ℝ} {p ν b : ℝ} (h : Inelastic s) (hp : p ≠ 0) (hn : 0 < ν) (hb : 0 < b) :
    (∫ v in Ioi (0:ℝ), chi s v) = π * S0 s ∧ (0 ≤ ward s p ν ∧ ward s p ν ≤ m1 s / p^2) ∧
    (∀ v ≥ ν, ward s p ν ≤ ward s p v) ∧ (0 ≤ hardX s b ∧ hardX s b ≤ p^2*(1/b^2+1/ν^2)*ward s p ν) ∧
    (Integrable (fun E => 1/E) s → 4*(S0 s)^2 ≤ p^2 * ward s p ν * (staticX s + m1 s/ν^2)) :=
  ⟨h.sum_rule,h.bounds hp hn,fun _ => h.mono hp hn,hard_bound h hp hn hb,
    fun hi => static_cs h hi hp hn⟩

theorem commutator {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} {E : Ω → ℝ}
    {A B : Ω → ℂ} {p ν : ℝ} (he : Measurable E) (ha : Measurable A) (hb : Measurable B)
    (hs : Inelastic (spectrum m E A)) (ht : Inelastic (spectrum m E B))
    (hi : Integrable (fun e => 1/e) (spectrum m E B)) (hp : p ≠ 0) (hn : 0 < ν) :
    (comm (m.restrict {x | 0 < E x}) A B)^2 ≤ p^2 * ward (spectrum m E A) p ν *
      (staticX (spectrum m E B) + m1 (spectrum m E B) / ν^2) ∧
    ((∀ x, 0 ≤ E x) → Integrable (fun x => ((starRingEnd ℂ) (A x) * B x).im) m →
      comm m A B - comm (m.restrict {x | E x = 0}) A B = comm (m.restrict {x | 0 < E x}) A B) :=
  ⟨probe_estimate he ha hb hs ht hi hp hn,comm_sub_elastic he⟩

theorem elastic_counterexample : ∃ (m : Measure Unit) (E : Unit → ℝ) (A B : Unit → ℂ),
      (∀ x, E x = 0) ∧ spectrum m E A = 0 ∧ spectrum m E B = 0 ∧ comm m A B = 2 :=
  elastic_pair

theorem finite_momentum {μ : Measure ℝ} {s : ℝ → Measure ℝ} {a A C : ℝ}
    (hs : Densities s) (ha : 0 < a) (hA : 0 < A) (hd : LocalDisk μ s a A)
    (hc : 0 < C) (hu : ∀ᶠ ν in 𝓝[>] (0:ℝ), F μ 0 ν / ν ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ ν in 𝓝[>] (0:ℝ), ∀ p : ℝ, |p| ≤ a*ν → |response μ s ν p| ≤ K * ν * ell ν ^ 2 ∧
      |response μ s ν p - F μ 0 ν| ≤ K * p^2 * ell ν ^ 4 / ν :=
  locality hs ha hA hd hc hu

/-- Fixed-frequency continuity of the Ward response and extended-real lower limits for the
first moment and equal-time density structure factor, allowing the latter ratio to diverge. -/
theorem density_pinch {μ : Measure ℝ} {s : ℝ → Measure ℝ} {a A : ℝ}
    (hs : Densities s) (ha : 0 < a) (hA : 0 < A) (hd : LocalDisk μ s a A) (hb : BM4 μ 0) :
    (∀ᶠ ν in 𝓝[>] (0 : ℝ), Tendsto (fun p => ward (s p) p ν) (𝓝[>] 0) (𝓝 (F μ 0 ν)) ∧
      0 < F μ 0 ν ∧ (↑(F μ 0 ν) : EReal) ≤ liminf (fun p => (↑(m1 (s p)/p^2) : EReal)) (𝓝[>] (0:ℝ))) ∧
    (↑(liminf (fun ν => F μ 0 ν / ν) (𝓝[>] 0) / π) : EReal) ≤
      liminf (fun p : ℝ => (↑(S0 (s p)/(p^2 * log (1/p))) : EReal)) (𝓝[>] 0) :=
  by
    obtain ⟨K,hK,h⟩ := spatial_of_BM4 hs ha hA hd hb
    exact ⟨ward_limit hs ha h hb,structure_liminf hs ha hK h hb⟩

theorem static_pinch {μ : Measure ℝ} {s : ℝ → Measure ℝ} {a A : ℝ}
    (hs : Densities s) (ha : 0 < a) (hA : 0 < A) (hd : LocalDisk μ s a A) (hb : BM4 μ 0) :
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝[>] (0:ℝ), ∀ b : ℝ, 0 < b →
      0 ≤ hardX (s p) b ∧ hardX (s p) b ≤ K*(p^3*ell p^2/b^2+p/ell p^2)) ∧
    ∀ b : ℝ → ℝ, Tendsto (fun p => b p / (p * √p * ell p)) (𝓝[>] 0) atTop →
      Tendsto (fun p => hardX (s p) (b p)) (𝓝[>] 0) (𝓝 0) ∧ ∀ c : ℝ, 0 < c →
        (∀ᶠ p in 𝓝[>] (0:ℝ), Integrable (fun E => 1/E) (s p) ∧ c ≤ staticX (s p)) →
        ∀ᶠ p in 𝓝[>] (0:ℝ), c/2 ≤ 2 * ∫ E in Ioo 0 (b p), 1/E ∂s p :=
  by
    obtain ⟨K,hK,h⟩ := spatial_of_BM4 hs ha hA hd hb
    refine ⟨?_,fun _ hh => ⟨hard_zero hs ha hK h hb hh, fun _ => soft_lower hs ha hK h hb hh⟩⟩
    obtain ⟨_,C,_,hC,hb⟩ := hb
    exact ⟨C+K,by positivity,hard_at_width hs ha hK h (hb.mono fun _ hx => hx.2)⟩

theorem probe_pinch {Ω : Type*} [MeasurableSpace Ω] {μ : Measure ℝ}
    {s : ℝ → Measure ℝ} {a A b c : ℝ} (hs : Densities s) (ha : 0 < a)
    (hA : 0 < A) (hd : LocalDisk μ s a A) (hm : BM4 μ 0) (hb : 0 < b) (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ ν in 𝓝[>] (0:ℝ), ∀ p ∈ Ioc (0:ℝ) (b*ν),
      ∀ (m : Measure Ω) (E : Ω → ℝ) (A B : Ω → ℂ), Measurable E → Measurable A →
        Measurable B → spectrum m E A = s p → Inelastic (spectrum m E B) →
        Integrable (fun e => 1/e) (spectrum m E B) → c*p ≤ |comm (m.restrict {x | 0 < E x}) A B| →
        d / (ν*ell ν^2) ≤ staticX (spectrum m E B) + m1 (spectrum m E B)/ν^2 :=
  by
    obtain ⟨K,hK,h⟩ := spatial_of_BM4 hs ha hA hd hm
    exact exclusion hs ha hK h hb hc

theorem cone_to_disk {μ : Measure ℝ} {s : ℝ → Measure ℝ} {a C v : ℝ}
    (ha : 0 < a) (hC : 0 < C) (hv : 0 < v) (h : Conical μ s a C v) : LocalDisk μ s a (C + 2*C^3/a^2) :=
  analytic_disk ha hC hv h

/-- Finite-volume f-sum rule and Ward identity equating contact minus current response to the longitudinal density response. -/
theorem box_ward {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {H U : Matrix ι ι ℂ} {E : ι → ℝ}
    {ψ : ι → ℂ} {V p ν : ℝ} (h : Eigenbox H U E ψ) (hv : 0 < V)
    (hp : p ≠ 0) (hn : 0 < ν) (q : ι → ℂ) : Inelastic (boxS U E V ψ q) ∧
    star ψ ⬝ᵥ (doubleCharge H q *ᵥ ψ) = (↑(V * m1 (boxS U E V ψ q)) : ℂ) ∧
    m1 (boxS U E V ψ q)/p^2 - chi (boxJ H U E V ψ q p) ν = ward (boxS U E V ψ q) p ν :=
  ⟨(lines_regular _ _ _ _).1,fsum_identity h hv q,closed_ward h hp hn hv q⟩

theorem local_sum_rule {ι Λ α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Fintype Λ] [Fintype α] {H U : Matrix ι ι ℂ}
    {E : ι → ℝ} {ψ : ι → ℂ} {P : α → Matrix ι ι ℂ} {n : ι → Λ → ℝ}
    {phase : Λ → ℂ} {V p C R : ℝ} (h : Eigenbox H U E ψ) (hv : 0 < V)
    (hm : LocalMoves P n phase p V C R) (hs : H = ∑ e, P e) : m1 (boxS U E V ψ (rho n phase)) ≤ C*R^2*p^2 :=
  finite_sum_rule h hv hm hs

/-- Passage of a uniform first-moment bound to the strictly positive-energy restriction of a weak
limit along converging momenta, retaining lines that collapse to zero before restricting. -/
theorem bulk_sum_rule {s : Measure ℝ} [IsFiniteMeasure s] {C p : ℝ}
    (h : ∀ᵐ E ∂s, 0 ≤ E) (hc : 0 ≤ C) {S : ℕ → Measure ℝ} {P : ℕ → ℝ}
    (hf : ∀ᶠ j in atTop, Inelastic (S j) ∧ m1 (S j) ≤ C*(P j)^2)
    (hp : Tendsto P atTop (𝓝 p))
    (hw : ∀ f : ℝ → ℝ, Continuous f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
      Tendsto (fun j => ∫ E, f E ∂S j) atTop (𝓝 (∫ E, f E ∂s))) :
    Inelastic (s.restrict (Ioi 0)) ∧ m1 (s.restrict (Ioi 0)) ≤ C*p^2 :=
  energy_weak h hc hf hp hw

/-- Two-sided infrared bounds on (K - χ_j(iν)) / ν force zero Drude weight, finiteness of staticX j, and the optical representation. -/
theorem current_representation {j : Measure ℝ} [IsFiniteMeasure j] {K : ℝ}
    (hj : ∀ᵐ E ∂j, 0 < E) (h : Pinched (fun ν => (K-chi j ν)/ν)) :
    Optical (absorption j) ∧ IsFiniteMeasure (absorption j) ∧
    Integrable (fun E => 1/E) j ∧ K = staticX j ∧ BM4 (absorption j) 0 ∧
    ∀ ν : ℝ, 0 < ν → K-chi j ν = F (absorption j) 0 ν :=
  by
    obtain ⟨ho,hf,hi,he,hb⟩ := kubo_BM hj h
    refine ⟨ho,hf,hi,he,hb,fun ν hn => ?_⟩
    rw [kubo_algebra hj hi K hn,sub_eq_zero.mpr he]

theorem dynamic_exponent {μ : Measure ℝ} {s : ℝ → Measure ℝ} {Φ : ℝ → ℝ}
    {a A X b z d₁ d₂ : ℝ} (hs : Densities s) (ha : 0 < a) (hA : 0 < A)
    (hd : LocalDisk μ s a A) (hm : BM4 μ 0) (hb : 0 < b) (hX : 0 < X)
    (h₀ : 0 < d₁) (h₁ : d₁ < d₂) (h₂ : d₂ < 1) (hz : d₂ < z)
    (h : PathScale s Φ X b z d₁) (h' : PathScale s Φ X b z d₂) :
    z = 2 ∧ ∀ σ : ℝ, Tendsto (fun ν => F μ 0 ν/ν) (𝓝[>] 0) (𝓝 σ) → Tendsto (fun y => y*Φ y) atTop (𝓝 (σ/(b*X))) :=
  by
    obtain ⟨K,_,H⟩ := spatial_of_BM4 hs ha hA hd hm
    have he := exponent_two hb h₁ hz h h' (ray_pinch H ha hm h₀ (h₁.trans h₂))
      (ray_pinch H ha hm (h₀.trans h₁) h₂)
    subst z
    exact ⟨rfl,fun _ hl => scaled_limit hb hX h₂ h' (ray_limit H ha hl (h₀.trans h₁) h₂)⟩

theorem coexistence_tails {Ω : ℕ → Type*} [∀ j, Fintype (Ω j)]
    {G : ∀ j, Matrix (Ω j) (Ω j) ℂ} {M : ∀ j, Ω j → ℝ} {ψ : ∀ j, Ω j → ℂ}
    {R : ℕ → ℕ} {P : ℝ → ℝ} {l u δ C : ℝ} (hr : Tendsto R atTop atTop) (hc : SeparatedBoxes G M (fun j => (R j:ℝ)) P)
    (hl : Tendsto (fun h => (P 0-P (-h))/h) (𝓝[>] (0:ℝ)) (𝓝 l))
    (hu : Tendsto (fun h => (P h-P 0)/h) (𝓝[>] (0:ℝ)) (𝓝 u))
    (hδ : 0 < δ) (hC : 0 < C) (hg : ∀ᶠ j in atTop, (G j)ᴴ = G j ∧ G j *ᵥ ψ j = 0 ∧ sqMass (ψ j) = 1 ∧
      Layers (G j) (M j) (R j) C) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, deviation (ψ j) (M j) (R j) l u δ ≤
      2 * exp (-(c * (R j:ℝ)^3)) :=
  concentration hr hc hl hu hδ hC hg

theorem charge_concentration {Ω : ℕ → Type*} [∀ j, Fintype (Ω j)]
    {G : ∀ j, Matrix (Ω j) (Ω j) ℂ} {M : ∀ j, Ω j → ℝ} {ψ : ∀ j, Ω j → ℂ}
    {R : ℕ → ℕ} {P : ℝ → ℝ} {n δ C : ℝ} (hr : Tendsto R atTop atTop) (hc : SeparatedBoxes G M (fun j => (R j:ℝ)) P)
    (hp : HasDerivAt P n 0) (hδ : 0 < δ) (hC : 0 < C)
    (hg : ∀ᶠ j in atTop, (G j)ᴴ = G j ∧ G j *ᵥ ψ j = 0 ∧ sqMass (ψ j) = 1 ∧ Layers (G j) (M j) (R j) C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, deviation (ψ j) (M j) (R j) n n δ ≤ 2 * exp (-(c * (R j:ℝ)^3)) :=
  concentration hr hc (both_secants hp).1 (both_secants hp).2 hδ hC hg

/-- Penalizing exact Hermitian constraints that sum to the centered total charge N opens a neutral ground-space plateau on |t| < ε. -/
theorem additive_plateau {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {H N : Matrix ι ι ℂ} {ψ : ι → ℂ} (hn : sqMass ψ = 1)
    (A : α → Matrix ι ι ℂ) (ha : ∀ j, (A j).IsHermitian)
    (hs : ∑ j, A j = N) (hg : ∀ x, 0 ≤ energyQ H x) (hψ : H *ᵥ ψ = 0)
    (h0 : ∀ j, A j *ᵥ ψ = 0) {ε t : ℝ} (ht : |t| < ε) :
    let L := H + ε • penalty A ha - t • N
    (∃ y, sqMass y = 1 ∧ energyQ L y = 0) ∧ (∀ x, energyQ H x + (ε-|t|)*|energyQ N x| ≤ energyQ L x) ∧
    ∀ x, energyQ L x = 0 → N *ᵥ x = 0 :=
  by
    obtain ⟨h,hl,hk⟩ := plateau A ha hs hg hψ h0 ht
    exact ⟨⟨ψ,hn,h⟩,hl,hk⟩

theorem bm4_limits {μ : Measure ℝ} {D : ℝ} : BM4 μ D ↔ 0 < liminf (fun ν => (↑(F μ D ν/ν) : EReal)) (𝓝[>] 0) ∧
      limsup (fun ν => (↑(F μ D ν/ν) : EReal)) (𝓝[>] 0) < ⊤ :=
  pinched_iff_ereal _

/-- A one-sided measure on [0, ∞) contributes (2 / π) μ({0}) to the effective Drude weight,
which must vanish together with D under BM4. -/
theorem zero_frequency_atom {μ : Measure ℝ} {D : ℝ}
    (h : ∀ᵐ E ∂μ, 0 ≤ E) (hi : Integrable (fun E => 1/(1+E)) μ) (hd : 0 ≤ D) :
    Optical (μ.restrict (Ioi 0)) ∧ μ {0} < ⊤ ∧
    (∀ ν : ℝ, 0 < ν → F μ D ν = F (μ.restrict (Ioi 0)) (D+2/π*μ.real {0}) ν) ∧
    Tendsto (F μ D) (𝓝[>] 0) (𝓝 (D+2/π*μ.real {0})) ∧
    (BM4 μ D ↔ D = 0 ∧ μ {0} = 0 ∧ Pinched (fun r => mass μ r/r)) :=
  by
    refine ⟨restrict_positive hi,atom_finite hi,fun ν => split_F h hi D,
      ((restrict_positive hi).F_limit _).congr' ?_,atom_bm h hi hd⟩
    filter_upwards [self_mem_nhdsWithin] with ν (hn : 0 < ν)
    exact (split_F h hi D hn).symm

theorem optical_collapse {μ : Measure ℝ} [IsFiniteMeasure μ] {ν D : ℝ}
    {S : ℕ → Measure ℝ} [∀ n, IsFiniteMeasure (S n)] {d : ℕ → ℝ} (h : ∀ᵐ E ∂μ, 0 ≤ E)
    (hw : ∀ f : ℝ → ℝ, Continuous f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
      Tendsto (fun j => ∫ E, f E ∂S j) atTop (𝓝 (∫ E, f E ∂μ)))
    (hd : Tendsto d atTop (𝓝 D)) (hn : 0 < ν) : Tendsto (fun j => F (S j) (d j) ν) atTop
      (𝓝 (F (μ.restrict (Ioi 0)) (D+2/π*μ.real {0}) ν)) :=
  by
    apply weak_optics h _ hw hd hn
    refine Integrable.of_bound (by apply Measurable.aestronglyMeasurable; fun_prop) 1 ?_
    filter_upwards [h] with E he
    rw [Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    linarith

theorem ground_basis {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    {ψ : ι → ℂ} (hh : H.IsHermitian) (hg : ∀ x, 0 ≤ energyQ H x) (hψ : H *ᵥ ψ = 0) (hn : sqMass ψ = 1) :
    ∃ U E, Eigenbox H U E ψ :=
  make_eigenbox hh hg hψ hn

theorem matrix_commutator {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {H A B U : Matrix ι ι ℂ} {ψ : ι → ℂ}
    {E : ι → ℝ} {p ν : ℝ} (h : Eigenbox H U E ψ) (ha : A.IsHermitian) (hb : B.IsHermitian) (hp : p ≠ 0) (hn : 0 < ν) :
    let a := Uᴴ *ᵥ (A *ᵥ ψ)
    let b := Uᴴ *ᵥ (B *ᵥ ψ)
    let s := spectrum Measure.count E a
    let t := spectrum Measure.count E b
    let z := comm (Measure.count.restrict {i | E i = 0}) a b
    ‖star ψ ⬝ᵥ ((A*B-B*A) *ᵥ ψ) - Complex.I * ↑z‖^2 ≤ p^2 * ward s p ν * (staticX t + m1 t / ν^2) :=
  matrix_overlap h ha hb hp hn

theorem finite_propagation {ι A : Type*} [Fintype ι] [CStarAlgebra A] {X : ι → A} {B : A}
    {P : Finset ι} {N : ι → Finset ι} {d : ι → ℝ} {J L R t : ℝ} (h : ShortRange X B P N d J L R)
    (hJ : 0 < J) (hL : 0 < L) (ht : 0 ≤ t) (i : ι) : ‖bracket (X i) (evolve (∑ j ∈ P, X j) B t)‖ ≤
      2*J^2 * min 1 (exp (speed J L R * t - d i)) :=
  by
    classical
    exact h.cone hJ hL ht i

theorem operator_disk {μ : Measure ℝ} {s : ℝ → Measure ℝ} {a C v : ℝ}
    (ha : 0 < a) (hC : 0 < C) (hv : 0 < v) (h : BoxLimit μ s a C v) : LocalDisk μ s a (C + 2*C^3/a^2) :=
  box_disk ha hC hv h

theorem lehmann_transform {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {H U : Matrix ι ι ℂ} {E : ι → ℝ}
    {ψ : ι → ℂ} {ν V : ℝ} (h : Eigenbox H U E ψ) (T : Matrix ι ι ℂ) (hn : 0 < ν) (hv : 0 < V) :
    IntegrableOn (fun t => (↑(exp (-(ν*t))) : ℂ) * currentTime H ψ V T t) (Ioi 0) volume ∧
    retarded (currentTime H ψ V T) ν = -(↑(chi (lines E V (amp U ψ T) (amp U ψ Tᴴ)) ν) : ℂ) :=
  laplace_kubo h T hn hv

theorem peierls_response {ι α β : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Fintype α] [Fintype β]
    {T : α → Matrix ι ι ℂ} {Q : α → β → Matrix ι ι ℂ}
    {x : α → ℝ} {u : α × β → ℝ} {U : Matrix ι ι ℂ} {E : ι → ℝ}
    {ψ q : ι → ℂ} {p ν V : ℝ} (h : Eigenbox (∑ a, T a) U E ψ) (hv : 0 < V) (hp : p ≠ 0)
    (hc : ∀ a, Supported (T a) (Q a) (Matrix.diagonal q) (x a) (fun b => u (a,b)) p)
    (hn : 0 < ν) :
    let Z := axisCurrent (bonds T Q) (fun e => x e.1) u p
    contact T Q u ψ V p + retarded (currentTime (∑ a, T a) ψ V Z) ν = ↑(ward (boxS U E V ψ q) p ν) :=
  peierls_ward h hv hp hc hn

/-- Derivation of the optical representation, first-moment bounds, and scaled analytic disk
from ClosedSystem and two-sided infrared bounds, using only real-momentum weak limits
of the contact energy and finite-volume spectral measures. -/
theorem closed_system {s : ℝ → Measure ℝ} {j : Measure ℝ} {K a C v : ℝ}
    (h : ClosedSystem s j K a C v) (ha : 0 < a) (hC : 0 < C) (hv : 0 < v) (hb : Pinched (fun ν => (K-chi j ν)/ν)) :
    let J := j.restrict (Ioi 0)
    let m := absorption J
    Optical m ∧ IsFiniteMeasure m ∧ K = staticX J ∧ BM4 m 0 ∧ (∀ ν : ℝ, 0 < ν → K-chi j ν = F m 0 ν) ∧
    Densities (positiveAxis s) ∧ (∀ p ∈ Ioc (0:ℝ) 1, m1 (positiveAxis s p) ≤ C^2*p^2) ∧
    LocalDisk m (positiveAxis s) a (C^2+2*C^3/a^2) :=
  from_boxes h ha hC hv hb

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
      Tendsto (fun t => W μ 0 t/log t) atTop (𝓝 (2*σ/π)) :=
  by
    intro μ S lo hi
    obtain ⟨ho,_,_,hm,_,hs,_,hd⟩ := closed_system h ha hC hv hb
    obtain ⟨h₀,h₁,_,h₂⟩ := lower_upper ho hm
    have hA : 0 < C^2+2*C^3/a^2 := by positivity
    exact ⟨((bands_iff ho le_rfl).mp hm).2,h₀,h₁,h₂,(density_pinch hs ha hA hd hm).2,
      fun b h' => ((static_pinch hs ha hA hd hm).2 b h').1,
      fun _ hl => ⟨fun _ _ hp hp' => (band_limit ho hp hp').mp hl,strong_log ho hl⟩⟩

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
      atTop (𝓝 (W μ D (m*Δ)))) ∧ ∀ k, Tendsto (fun n => blockCov (ρ n) (X n) k/V n) atTop (𝓝 (corr μ D Δ k)) :=
  path_spectrum hb hs hd hk hj hl

theorem worldline_pinch {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {X : ℕ → Ω → ℝ} {μ : Measure ℝ} {Δ : ℝ}
    (ho : Optical μ) (hd : 0 < Δ) (hs : stationary ρ X) (hm : matchesPulse ρ X μ 0 Δ) (hb : BM4 μ 0) :
    Antitone (fun n => -blockCov ρ X (n+1)) ∧ (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      c/(k:ℝ)^2 ≤ -blockCov ρ X k ∧ -blockCov ρ X k ≤ C/(k:ℝ)^2) ∧
    ¬Summable (fun i : ℕ => ((i:ℝ)+1)*|blockCov ρ X (i+1)|) ∧
    ∀ σ : ℝ, Tendsto (fun r => F μ 0 r / r) (𝓝[>] 0) (𝓝 σ) →
      Tendsto (fun k : ℕ => (k:ℝ)^2 * blockCov ρ X k) atTop (𝓝 (-σ/π)) :=
  by
    rw [block_corr ho hd hs hm]
    exact ⟨corr_monotone ho hd 0, every_lag ho hd hb, (inverse_square_tail ho hd hb).2,
      fun _ => cov_limit ho hd⟩

theorem uniform_mixing {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ρ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (ρ n)]
    {X : ∀ n, ℕ → Ω n → ℝ} {V : ℕ → ℝ} {μ : Measure ℝ} {D Δ B C r : ℝ}
    (ho : Optical μ) (hd : 0 < Δ) (hD : 0 ≤ D) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hr : r ∈ Ico (0:ℝ) 1) (hm : ∀ᶠ n in atTop, MixingEdges (ρ n) (X n) (V n) B C r)
    (hl : ∀ k, Tendsto (fun n => blockCov (ρ n) (X n) k / V n) atTop (𝓝 (corr μ D Δ k))) :
    (∀ i : ℕ, |corr μ D Δ (i+1)| ≤ B*C*r^i) ∧ Summable (fun i : ℕ => ((i:ℝ)+1)*|corr μ D Δ (i+1)|) ∧ ¬BM4 μ D :=
  by
    obtain ⟨h,hs⟩ := mixing_decay hB hC hr hm hl
    refine ⟨h,hs,fun hb => ?_⟩
    have he := ((optical_bands ho hD).2.mp hb).1
    subst D
    exact (inverse_square_tail ho hd hb).2 hs

theorem full_circle {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {L : ℕ} {β : ℝ} {G : ℝ → ℝ}
    {m : Ω → ℕ} {x b d : Ω → ℕ → ℤ} {Y : Ω → ℝ} (hL : 0 < L) (hβ : 0 < β)
    (hp : ∀ ω, x ω (m ω) = x ω 0 ∧ Y ω = ∑ i ∈ Finset.range (m ω), (b ω i:ℝ) ∧
      ∀ i < m ω, d ω i = x ω (i+1) - x ω i + L * b ω i)
    (hy : MemLp Y 2 ρ) (hg : ∀ᶠ φ in 𝓝 0, charFun (ρ.map Y) φ = (↑(exp (-β*(G φ-G 0))) : ℂ)) :
    let X := fun ω => ∑ i ∈ Finset.range (m ω), (d ω i:ℝ)
    X = (fun ω => L * Y ω) ∧ (∫ ω, Y ω ∂ρ) = 0 ∧ HasDerivAt G 0 0 ∧
    HasDerivAt (deriv G) (ProbabilityTheory.variance Y ρ / β) 0 ∧
    ProbabilityTheory.variance X ρ / (L:ℝ)^2 = ProbabilityTheory.variance Y ρ :=
  thermal_identity hL hβ hp hy hg

theorem susceptibility_scale {μ : Measure ℝ} {s : ℝ → Measure ℝ} {a A ε : ℝ}
    (hs : Densities s) (ha : 0 < a) (hA : 0 < A) (hd : LocalDisk μ s a A) (hb : BM4 μ 0) (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ p in 𝓝[>] (0:ℝ),
      let b := B * p * √p * ell p
      let Y := extX ((s p).restrict (Ioo 0 b))
      hardX (s p) b < ε ∧ extX (s p) = ENNReal.ofReal (hardX (s p) b) + Y ∧ (extX (s p) = ⊤ → Y = ⊤) ∧
      ∀ c : ℝ, ε < c → ENNReal.ofReal c ≤ extX (s p) → ENNReal.ofReal (c-ε) ≤ Y :=
  by
    obtain ⟨K,hK,hu⟩ := (static_pinch hs ha hA hd hb).1
    exact near_zero_weight hs he hK hu

theorem square_to_closed {s : ℝ → Measure ℝ} {j : Measure ℝ} {K : ℝ} (h : SquareLimit s j K) :
    ∃ a C v, 0 < a ∧ 0 < C ∧ 0 < v ∧ ClosedSystem s j K a C v :=
  h.toClosed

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
      Tendsto (fun t => W μ 0 t/log t) atTop (𝓝 (2*σ/π)) :=
  by
    intro J μ S lo hi
    obtain ⟨a,C,v,ha,hC,hv,hx⟩ := h.toClosed
    obtain ⟨ho,hfin,hk,hm,hf,hs,_,hd⟩ := closed_system hx ha hC hv hb
    obtain ⟨B,hB,hB'⟩ := spatial_of_BM4 hs ha (by positivity : 0 < C^2+2*C^3/a^2) hd hm
    exact ⟨ho,hfin,hk,hm,hf,⟨a,B,ha,hB,hB'⟩,master_pinch hx ha hC hv hb⟩

/-- Construction of a stationary real increment process matching pulse μ D (n Δ) with
measure-preserving time shifts, without imposing occupation-number or microscopic jump rules. -/
theorem realize_response {μ : Measure ℝ} {D Δ : ℝ} (ho : Optical μ) (hD : 0 ≤ D) (hd : 0 < Δ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (X : ℕ → Ω → ℝ),
      IsProbabilityMeasure ρ ∧ stationary ρ X ∧ matchesPulse ρ X μ D Δ ∧
      ∀ k : ℕ, ∃ T : Ω → Ω, MeasurePreserving T ρ ρ ∧ ∀ n : ℕ, X (n+k) - X k = (X n-X 0) ∘ T :=
  motion_law ho hD hd

/-- Exact logarithmic endpoint coefficients with bounded remainder whenever the excess of
F_x(0) / x outside [l, u] is integrable against dx / x near zero. -/
theorem integrable_envelopes {μ : Measure ℝ} {s l u : ℝ} {e : ℝ → ℝ}
    (ho : Optical μ) (hs : 0 < s) (hi : IntegrableOn e (Ioc 0 s))
    (h : ∀ x ∈ Ioc (0:ℝ) s, l/x - e x ≤ F μ 0 x/x^2 ∧ F μ 0 x/x^2 ≤ u/x + e x) : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      2*l/π * log t - C ≤ W μ 0 t ∧ W μ 0 t ≤ 2*u/π * log t + C :=
  integrable_bound ho hs hi h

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
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, deviation (ψ j) (totalIn (r j) (n j)) (r j) l u δ ≤ 2*exp (-(c*(r j:ℝ)^3)) :=
  cell_concentration hJ hδ hr hh hg hp hl hu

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
      Tendsto (fun l : ℕ => (l:ℝ)^2*corr μ 0 Δ l) atTop (𝓝 (-σ/π)) :=
  pulsed_limit hd hL hB hp hk hj hs hb

/-- A pointwise right limit of the full infrared optical density implies convergence of the Matsubara slope. -/
theorem density_sufficient {μ : Measure ℝ} {f : ℝ → ℝ} {a σ : ℝ} (ho : Optical μ)
    (ha : 0 < a) (hm : AEStronglyMeasurable f (volume.restrict (Ioc 0 a)))
    (hn : ∀ᵐ E ∂volume.restrict (Ioc 0 a), 0 ≤ f E) (hd : μ.restrict (Ioc 0 a) =
      (volume.restrict (Ioc 0 a)).withDensity (fun E => ENNReal.ofReal (f E)))
    (ht : Tendsto f (𝓝[>] 0) (𝓝 σ)) : Tendsto (fun r => F μ 0 r / r) (𝓝[>] 0) (𝓝 σ) :=
  full_density ho ha hm hn hd ht

theorem optical_laplace {μ : Measure ℝ} {σ : ℝ} (ho : Optical μ) :
    Tendsto (fun r => F μ 0 r/r) (𝓝[>] 0) (𝓝 σ) ↔
      Tendsto (fun t => t*densityTime μ t) atTop (𝓝 σ) :=
  heat_limit_iff ho

theorem optical_dilations {μ : Measure ℝ} {a b σ τ : ℝ} (ho : Optical μ)
    (ha : 1 < a) (hb : 1 < b) (hi : Irrational (log a/log b)) :
    (Tendsto (opticalRatio μ a) atTop (𝓝 σ) ∧ Tendsto (opticalRatio μ b) atTop (𝓝 τ)) ↔
      σ = τ ∧ Tendsto (fun r => F μ 0 r/r) (𝓝[>] 0) (𝓝 σ) :=
  ⟨fun h => ho.two_limits ha hb hi h.1 h.2, by
    rintro ⟨rfl,h⟩
    exact ⟨ho.ratio_limit ha h,ho.ratio_limit hb h⟩⟩

theorem single_ratio_counterexample :
    ∃ μ : Measure ℝ, Optical μ ∧ BM4 μ 0 ∧ IsProbabilityMeasure μ ∧
      (∃ s : Set ℝ, s.Countable ∧ μ sᶜ = 0) ∧ (∀ n : ℕ, 0 < n → μ.real {(1/2:ℝ)^n} = (1/2:ℝ)^n) ∧
      (∀ t > 0, opticalRatio μ 2 t = (1-exp (-t))/log 2) ∧
      Tendsto (opticalRatio μ 2) atTop (𝓝 (1/log 2)) ∧
      (¬ ∃ τ : ℝ, Tendsto (opticalRatio μ 3) atTop (𝓝 τ)) ∧
      ¬ ∃ σ : ℝ, Tendsto (fun r => F μ 0 r/r) (𝓝[>] 0) (𝓝 σ) :=
  ⟨rounded dyad,dyad_regular,dyad_pinch,dyad_atomic.1,dyad_atomic.2.1,dyad_size,
    fun _ ht => dyad_ratio ht,dyad_ratio_limit,dyad_three_fails,dyad_no_slope⟩

theorem square_upper {s : ℝ → Measure ℝ} {j : Measure ℝ} {K : ℝ}
    (hs : SquareLimit s j K) (hu : UpperAt (fun ν => (K-chi j ν)/ν)) :
    let m := j.restrict (Ioi 0)
    Optical (absorption m) ∧ IsFiniteMeasure (absorption m) ∧
    Integrable (fun E => 1/E) m ∧ K = staticX m ∧ ∀ ν > 0, K-chi j ν = F (absorption m) 0 ν :=
  hs.regular hu

theorem momentum_no_log {s : ℝ → Measure ℝ} {j : Measure ℝ} {K : ℝ}
    (hs : SquareLimit s j K) (hu : UpperAt (fun ν => (K-chi j ν)/ν)) :
    ∃ d M L : ℝ, 0 < d ∧ 0 < M ∧ 0 < L ∧
      ∀ᶠ ν in 𝓝[>] (0:ℝ), ∀ p ∈ Ioc (0:ℝ) d,
        let Y := ward (positiveAxis s p) p ν
        0 ≤ Y ∧ Y ≤ M*(ν+p) ∧ |Y - (K-chi j ν)| ≤ L*p^2/ν :=
  hs.uniform hu

theorem density_filter {s : ℝ → Measure ℝ} {j : Measure ℝ} {K : ℝ} {p g : ℝ → ℝ}
    (hs : SquareLimit s j K) (hp : LongWave p) (hg : Continuous g)
    (ht : Tendsto (fun u => (1+u^2)*g u) atTop (𝓝 0)) (hpos : ∀ x, 0 ≤ x → 0 < g x) :
    LateBounds (densityTest (positiveAxis s) p g) ↔ Pinched (fun r => (K-chi j r)/r) :=
  hs.test_bounds hp ⟨hg,ht,hpos⟩

theorem moving_weak {s : ℝ → Measure ℝ} {j : Measure ℝ} {K σ c : ℝ} {p g : ℝ → ℝ}
    (hs : SquareLimit s j K) (hp : LongWave p) (hg : Continuous g)
    (ht : Tendsto (fun u => (1+u^2)*g u) atTop (𝓝 c))
    (h : Tendsto (fun r => (K-chi j r)/r) (𝓝[>] 0) (𝓝 σ)) :
    Tendsto (densityTest (positiveAxis s) p g) atTop (𝓝 (σ * ∫ x in Ioi (0:ℝ), g x)) :=
  hs.test_limit hp h hg ht

theorem density_ratio_bounds {s : ℝ → Measure ℝ} {j : Measure ℝ} {K a : ℝ} {p : ℝ → ℝ}
    (hs : SquareLimit s j K) (hp : LongWave p) (ha : 1 < a) :
    LateBounds (densityRatio (positiveAxis s) p a) ↔ Pinched (fun r => (K-chi j r)/r) :=
  hs.axisSystem.ratio_iff hp ha

theorem density_optical_comparison {s : ℝ → Measure ℝ} {j : Measure ℝ} {K a : ℝ} {p : ℝ → ℝ}
    (hs : SquareLimit s j K) (hp : LongWave p) (ha : 1 < a) (hu : UpperAt (fun r => (K-chi j r)/r)) :
    Tendsto (fun t => densityRatio (positiveAxis s) p a t -
      opticalRatio (absorption (j.restrict (Ioi 0))) a t) atTop (𝓝 0) :=
  hs.ratio_comparison hp ha hu

theorem density_ratio_limit {s : ℝ → Measure ℝ} {j : Measure ℝ} {K a σ : ℝ} {p : ℝ → ℝ}
    (hs : SquareLimit s j K) (hp : LongWave p) (ha : 1 < a)
    (h : Tendsto (fun r => (K-chi j r)/r) (𝓝[>] 0) (𝓝 σ)) :
    Tendsto (densityRatio (positiveAxis s) p a) atTop (𝓝 σ) :=
  hs.single_limit hp ha h

theorem two_time_ratios {s : ℝ → Measure ℝ} {j : Measure ℝ} {K a b σ τ : ℝ} {p q : ℝ → ℝ}
    (hs : SquareLimit s j K) (hp : LongWave p) (hq : LongWave q)
    (ha : 1 < a) (hb : 1 < b) (hi : Irrational (log a/log b))
    (h : Tendsto (densityRatio (positiveAxis s) p a) atTop (𝓝 σ))
    (h' : Tendsto (densityRatio (positiveAxis s) q b) atTop (𝓝 τ)) :
    σ = τ ∧ Tendsto (fun r => (K-chi j r)/r) (𝓝[>] 0) (𝓝 σ) :=
  hs.two_ratios hp hq ha hb hi h h'

theorem two_three_criterion {s : ℝ → Measure ℝ} {j : Measure ℝ} {K σ : ℝ} {p : ℝ → ℝ}
    (hs : SquareLimit s j K) (hp : LongWave p) :
    Tendsto (fun r => (K-chi j r)/r) (𝓝[>] 0) (𝓝 σ) ↔
      Tendsto (densityRatio (positiveAxis s) p 2) atTop (𝓝 σ) ∧
      Tendsto (densityRatio (positiveAxis s) p 3) atTop (𝓝 σ) :=
  hs.two_three hp

theorem density_derivative {s : ℝ → Measure ℝ} {p : ℝ → ℝ} (hs : Densities s) (hp : LongWave p) :
    ∀ᶠ t in atTop, densityRate s p t = -π*t*deriv (densityTime (s (p t))) t / p t^2 :=
  densityRate_deriv hs hp

theorem density_rate_test {s : ℝ → Measure ℝ} {j : Measure ℝ} {K σ : ℝ} {p : ℝ → ℝ}
    (hs : SquareLimit s j K) (hp : LongWave p) :
    (LateBounds (densityRate (positiveAxis s) p) ↔ Pinched (fun r => (K-chi j r)/r)) ∧
    (Tendsto (fun r => (K-chi j r)/r) (𝓝[>] 0) (𝓝 σ) ↔
      Tendsto (densityRate (positiveAxis s) p) atTop (𝓝 σ)) :=
  ⟨hs.axisSystem.rate_iff hp,hs.rate_limit hp⟩

theorem adjacent_bounds {s : ℝ → Measure ℝ} {j : Measure ℝ} {K Δ : ℝ} {p : ℕ → ℝ}
    (hs : SquareLimit s j K) (hd : 0 < Δ) (hp : ∀ᶠ n in atTop, 0 < p n)
    (ht : Tendsto (fun n : ℕ => p n*n) atTop (𝓝 0)) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop, c ≤ adjacent (positiveAxis s) p Δ n ∧
      adjacent (positiveAxis s) p Δ n ≤ C) ↔ Pinched (fun r => (K-chi j r)/r) :=
  hs.axisSystem.adjacent_bounds hd hp ht

theorem adjacent_limit {s : ℝ → Measure ℝ} {j : Measure ℝ} {K Δ σ : ℝ} {p : ℕ → ℝ}
    (hs : SquareLimit s j K) (hd : 0 < Δ) (hp : ∀ᶠ n in atTop, 0 < p n)
    (ht : Tendsto (fun n : ℕ => p n*n) atTop (𝓝 0)) :
    Tendsto (fun r => (K-chi j r)/r) (𝓝[>] 0) (𝓝 σ) ↔
      Tendsto (adjacent (positiveAxis s) p Δ) atTop (𝓝 σ) :=
  hs.adjacent_limit hd hp ht

theorem dynamic_band {s : ℝ → Measure ℝ} {j : Measure ℝ} {K σ u v : ℝ} {p : ℝ → ℝ}
    (hs : SquareLimit s j K) (hp : LongWave p)
    (hg : Tendsto (fun r => (K-chi j r)/r) (𝓝[>] 0) (𝓝 σ)) (hu : 0 < u) (huv : u < v) :
    Tendsto (fun t => (s (p t)).real (Ioc (u/t) (v/t)) / p t^2) atTop (𝓝 (σ/π * log (v/u))) :=
  hs.energy_window hp hg hu huv

theorem hard_window_limit {s : ℝ → Measure ℝ} {j : Measure ℝ} {K σ u : ℝ} {p : ℝ → ℝ}
    (hs : SquareLimit s j K) (hp : LongWave p)
    (hg : Tendsto (fun r => (K-chi j r)/r) (𝓝[>] 0) (𝓝 σ)) (hu : 0 < u) :
    Tendsto (fun t => t⁻¹ * hardX (s (p t)) (u/t) / p t^2) atTop (𝓝 (2*σ/(π*u))) :=
  hs.hard_window hp hg hu

theorem hard_no_log {s : ℝ → Measure ℝ} {j : Measure ℝ} {K : ℝ}
    (hs : SquareLimit s j K) (hu : UpperAt (fun r => (K-chi j r)/r)) :
    let S := positiveAxis s
    (∃ B : ℝ, 0 < B ∧ ∀ᶠ p in 𝓝[>] (0:ℝ), ∀ b > 0,
      0 ≤ hardX (S p) b ∧ hardX (S p) b ≤ B*(p^2/b + p^3/b^2)) ∧
    ∀ b : ℝ → ℝ, Tendsto (fun p => b p/(p*√p)) (𝓝[>] 0) atTop →
      Tendsto (fun p => hardX (S p) (b p)) (𝓝[>] 0) (𝓝 0) :=
  ⟨hs.hard_scale hu,fun _ hb => hs.hard_zero hu hb⟩

theorem susceptibility_no_log {s : ℝ → Measure ℝ} {j : Measure ℝ} {K ε : ℝ}
    (hs : SquareLimit s j K) (hu : UpperAt (fun r => (K-chi j r)/r)) (he : 0 < ε) :
    let S := positiveAxis s
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ p in 𝓝[>] (0:ℝ),
      let b := B*p*√p
      let Y := extX ((S p).restrict (Ioo 0 b))
      hardX (S p) b < ε ∧ extX (S p) = ENNReal.ofReal (hardX (S p) b) + Y ∧
      (extX (S p) = ⊤ → Y = ⊤) ∧
      ∀ c : ℝ, ε < c → ENNReal.ofReal c ≤ extX (S p) → ENNReal.ofReal (c-ε) ≤ Y :=
  hs.static_scale hu he

theorem commutator_no_log {Ω : Type*} [MeasurableSpace Ω] {s : ℝ → Measure ℝ} {j : Measure ℝ} {K c : ℝ}
    (h : SquareLimit s j K) (hu : UpperAt (fun ν => (K-chi j ν)/ν)) (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ p in 𝓝[>] (0:ℝ), ∀ ν > 0,
      ∀ (m : Measure Ω) (E : Ω → ℝ) (A B : Ω → ℂ), Measurable E → Measurable A →
        Measurable B → spectrum m E A = positiveAxis s p → Inelastic (spectrum m E B) →
        Integrable (fun e => 1/e) (spectrum m E B) → c*p ≤ |comm (m.restrict {x | 0 < E x}) A B| →
        d/(ν+p) ≤ staticX (spectrum m E B) + m1 (spectrum m E B)/ν^2 :=
  h.probe hu hc

theorem integrated_weight {s : ℝ → Measure ℝ} {j : Measure ℝ} {K : ℝ}
    (hs : SquareLimit s j K) (hu : UpperAt (fun r => (K-chi j r)/r)) :
    let μ := absorption (j.restrict (Ioi 0))
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ p ∈ Ioc (0:ℝ) r,
      |(s p).real (Ici r)/p^2 - W μ 0 r⁻¹/2| ≤ B :=
  hs.high_weight hu

theorem integrated_weight_limit {s : ℝ → Measure ℝ} {j : Measure ℝ} {K σ : ℝ} {p : ℝ → ℝ}
    (hs : SquareLimit s j K) (hg : Tendsto (fun r => (K-chi j r)/r) (𝓝[>] 0) (𝓝 σ))
    (hp : ∀ᶠ r in 𝓝[>] (0:ℝ), p r ∈ Ioc (0:ℝ) r) :
    Tendsto (fun r => (s (p r)).real (Ici r)/(p r^2 * log (1/r))) (𝓝[>] 0) (𝓝 (σ/π)) :=
  hs.high_weight_limit hg hp

theorem sampled_ratios {s : ℝ → Measure ℝ} {j : Measure ℝ} {K a : ℝ} {T p : ℕ → ℝ}
    (hs : SquareLimit s j K) (ha : 1 < a) (hT : StrictMono T) (hu : Tendsto T atTop atTop)
    (hd : Tendsto (fun n => T (n+1)/T n) atTop (𝓝 1))
    (hp : ∀ᶠ n in atTop, 0 < p n) (ht : Tendsto (fun n => p n*T n) atTop (𝓝 0)) :
    let A := fun b n => densityRatio (positiveAxis s) (fun _ => p n) b (T n)
    ((∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop, c ≤ A a n ∧ A a n ≤ C) ↔ Pinched (fun r => (K-chi j r)/r)) ∧
    ∀ b σ τ : ℝ, 1 < b → Irrational (log a/log b) →
      ((Tendsto (A a) atTop (𝓝 σ) ∧ Tendsto (A b) atTop (𝓝 τ)) ↔
        σ = τ ∧ Tendsto (fun r => (K-chi j r)/r) (𝓝[>] 0) (𝓝 σ)) :=
  hs.grid_ratios hT hu hd hp ht ha

end Pinch
