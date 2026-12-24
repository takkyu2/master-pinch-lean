module

public import Pinch.Sum

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open ProbabilityTheory

lemma endpoint_curvature {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {X : ℕ → Ω → ℝ} (hs : stationary ρ X) (n : ℕ) :
    2 * blockCov ρ X (n+1) = curvature ρ (X (n+2) - X 0) -
      2 * curvature ρ (X (n+1) - X 0) + curvature ρ (X n - X 0) := by
  unfold blockCov
  rw [endpoint_covariance (hs.1 0) (hs.1 1) (hs.1 (n+1)) (hs.1 (n+1+1)),
    (hs.2 1 (n+1)).variance_eq,(hs.2 1 n).variance_eq,
    curvature_eq ((hs.1 _).sub (hs.1 _)),curvature_eq ((hs.1 _).sub (hs.1 _)),
    curvature_eq ((hs.1 _).sub (hs.1 _))]
  ring

variable {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] {ρ : ∀ j, Measure (Ω j)}
    [∀ j, IsProbabilityMeasure (ρ j)] {X : ∀ j, ℕ → Ω j → ℝ} {V : ℕ → ℝ}
    {μ : Measure ℝ} {D Δ : ℝ}

theorem bulk (ho : Optical μ) (hd : 0 < Δ) (hs : ∀ j, stationary (ρ j) (X j))
    (hm : ∀ n : ℕ, Tendsto (fun j => curvature (ρ j) (X j n - X j 0) / V j)
      atTop (𝓝 (pulse μ D (n*Δ)))) :
    (∀ n k : ℕ, Tendsto (fun j => variance (X j (n+k) - X j k) (ρ j) / V j)
      atTop (𝓝 (W μ D (n*Δ)))) ∧
    ∀ k, Tendsto (fun j => blockCov (ρ j) (X j) k / V j) atTop (𝓝 (corr μ D Δ k)) := by
  have ht (n : ℕ) : Tendsto (fun j => curvature (ρ j) (X j n - X j 0) / V j)
      atTop (𝓝 (W μ D (n*Δ))) := by
    rw [← pulse_identity ho (by positivity) D]
    exact hm n
  constructor
  · intro n k
    refine (ht n).congr' (.of_forall fun j => ?_)
    simp only [((hs j).2 k n).variance_eq,curvature_eq (((hs j).1 n).sub ((hs j).1 0))]
  · rintro (_|n)
    · rw [(corr_agrees μ D Δ).1]
      have h := ht 1
      rw [Nat.cast_one,one_mul] at h
      refine h.congr' (.of_forall fun j => ?_)
      simp [blockCov,covariance_self (((hs j).1 1).sub ((hs j).1 0)).aemeasurable,
        curvature_eq (((hs j).1 1).sub ((hs j).1 0))]
    · have h := (((ht (n+2)).sub ((ht (n+1)).const_mul 2)).add (ht n)).div_const 2
      rw [(corr_agrees μ D Δ).2]
      push_cast at h
      rw [q_W ho hd D n,show (-2*negCov μ Δ n)/2 = -negCov μ Δ n by ring] at h
      refine h.congr' (.of_forall fun j => ?_)
      have he := endpoint_curvature (hs j) n
      dsimp only
      linear_combination -(V j)⁻¹ / 2 * he

end Pinch
