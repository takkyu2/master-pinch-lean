module

public import Pinch.NoElastic
public import Pinch.SquareLimit
public import Pinch.AllLag

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {L N d R : ℕ} {B K Δ : ℝ} {s : ℝ → Measure ℝ} {j : Measure ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {X : ℕ → Ω → ℝ}

lemma PulsedSquare.resolve (hb : PulsedSquare ρ X L N d R B K Δ s j) (hd : 0 < Δ) :
    SquareBox L N d R B K s j ∧ stationary ρ X ∧
    ∃ A, PathBox ρ X (((L:ℝ)+1)^2) Δ K A ∧ ∀ f : ℝ → ℝ, Measurable f → A f = ∫ e, f e ∂j := by
  obtain ⟨u,n,T,U,E,ψ,hT,he,hK,hj,hs,hX,hp⟩ := hb
  refine ⟨⟨u,n,T,U,E,ψ,hT,he,hK,hj,hs⟩,hX,?_⟩
  let q := fun a b (i : Config L d) => n (a+u b) (i (a+u b))
  let w := travel q (deltaX u)
  let V := ((L:ℝ)+1)^2
  have hv : 0 < V := by unfold V; positivity
  have h : Eigenbox (∑ e, pieces T e) U E ψ := by rwa [sum_pieces]
  have ha := jump_adjoint T q (deltaX u) (fun a => (hT.2.2.2 a).1)
  have hf (θ : ℝ) : fieldH T n u θ = tiltedH (pieces T) w θ := by
    ext i j
    exact (pieces_eq T (fun e => plane (w e) θ) i j).symm
  simp_rw [hf] at hp
  refine ⟨fun f => (∑ i, ‖amp U ψ (jumpJ (pieces T) w) i‖^2 * f (E i))/V,
    ⟨Config L d,_,inferInstance,inferInstance,inferInstance,pieces T,w,U,E,ψ,
      hv,h,ha,hK.trans (kick_contact T q (deltaX u) ψ V),fun _ => rfl,hp⟩,?_⟩
  intro f hfm
  rw [hj]
  exact (mode_eq he.2.2.2.1 hv ha (longitudinal T q (deltaX u) (fun e => posX e.1))
    (no_elastic_line h ha hd hX hp) hfm).symm

/-- Combined square-torus limit theorem deriving both SquareLimit and the inverse-square positive-path covariance bounds. -/
theorem pulsed_limit {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] {ρ : ∀ i, Measure (Ω i)}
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
      atTop (𝓝 (W μ 0 (n*Δ)))) ∧
    (∀ l, Tendsto (fun i => blockCov (ρ i) (X i) l/V i) atTop (𝓝 (corr μ 0 Δ l))) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ l : ℕ, 1 ≤ l →
      c/(l:ℝ)^2 ≤ -corr μ 0 Δ l ∧ -corr μ 0 Δ l ≤ C/(l:ℝ)^2) ∧
    ∀ σ : ℝ, Tendsto (fun ν => (K-chi j ν)/ν) (𝓝[>] 0) (𝓝 σ) →
      Tendsto (fun l : ℕ => (l:ℝ)^2*corr μ 0 Δ l) atTop (𝓝 (-σ/π)) := by
  intro V μ
  have ht := fun i => (hp i).resolve hd
  choose A hA hA' using fun i => (ht i).2.2
  let _ := hj.1
  obtain ⟨hz,_,_,_,_,hv,hc⟩ := path_spectrum hA (fun i => (ht i).2.1) hd hk hj.2.1
    (fun f h hf => (hj.2.2 f h hf).congr' (.of_forall fun i => (hA' i f h.measurable).symm))
  have hn : ∀ᵐ E ∂j, E ≠ 0 := by simpa [ae_iff] using hz
  have hpos : ∀ᵐ E ∂j, 0 < E := hj.2.1.mp (hn.mono fun _ e h => h.lt_of_ne e.symm)
  obtain ⟨ho,_,hi,he,hm⟩ := kubo_BM hpos hb
  have hD := sub_eq_zero.mpr he
  rw [hD] at hv hc
  refine ⟨⟨L,N,d,R,B,k,S,J,hL,hB,fun i => (ht i).1,hk,hj,hs⟩,
    hz,he,ho,hm,hv,hc,every_lag ho hd hm,fun σ hσ => cov_limit ho hd ?_⟩
  apply hσ.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change (K-chi j r)/r = F (absorption j) 0 r / r
  rw [kubo_algebra hpos hi K (show 0 < r from hr),hD]

end Pinch
