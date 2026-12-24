module

public import Pinch.Transition
public import Pinch.Passivity

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Matrix ProbabilityTheory
open scoped Matrix.Norms.L2Operator

lemma PathBox.identity {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {X : ℕ → Ω → ℝ} {V Δ K : ℝ} {L : (ℝ → ℝ) → ℝ}
    (hb : PathBox ρ X V Δ K L) (hs : stationary ρ X) (hd : 0 < Δ) (n : ℕ) :
    0 < V ∧ curvature ρ (X n-X 0) / V = n*Δ*K - 2*L (window (n*Δ)) := by
  obtain ⟨ι,α,hi,he,hf,B,d,U,E,ψ,hV,h,hj,hk,hl,hp⟩ := hb
  have hy := (hs.1 n).sub (hs.1 0)
  refine ⟨hV,?_⟩
  rw [curvature_eq hy,jump_formula h hj (by positivity) hy (hp n),hk,hl]
  ring

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {ρ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (ρ n)] {X : ∀ n, ℕ → Ω n → ℝ}
    {V k : ℕ → ℝ} {Δ K : ℝ} {L : ℕ → (ℝ → ℝ) → ℝ}
    {j : Measure ℝ} [IsFiniteMeasure j]

omit [IsFiniteMeasure j] in
lemma windows_limit (hb : ∀ n, PathBox (ρ n) (X n) (V n) Δ (k n) (L n))
    (hs : ∀ n, stationary (ρ n) (X n)) (hd : 0 < Δ) (hk : Tendsto k atTop (𝓝 K))
    (hl : ∀ f : ℝ → ℝ, Continuous f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
      Tendsto (fun n => L n f) atTop (𝓝 (∫ e, f e ∂j))) (m : ℕ) :
    2 * (∫ E, window (m*Δ) E ∂j) ≤ m*Δ*K ∧
    Tendsto (fun n => curvature (ρ n) (X n m-X n 0) / V n) atTop
      (𝓝 (m*Δ*K - 2*(∫ E, window (m*Δ) E ∂j))) := by
  have h := hl _ (window_cont (by positivity : 0 ≤ m*Δ)) ⟨(m*Δ)^2/2,fun E => by
    obtain ⟨h₁,h₂⟩ := window_bounds (by positivity : 0 ≤ m*Δ) E
    rwa [abs_of_nonneg h₁]⟩
  have ht := ((hk.const_mul (m*Δ)).sub (h.const_mul 2)).congr'
    (.of_forall fun n => ((hb n).identity (hs n) hd m).2.symm)
  refine ⟨sub_nonneg.mp (ge_of_tendsto' ht fun n => ?_),ht⟩
  rw [curvature_eq (((hs n).1 m).sub ((hs n).1 0))]
  exact div_nonneg (variance_nonneg _ _) ((hb n).identity (hs n) hd m).1.le

theorem path_spectrum (hb : ∀ n, PathBox (ρ n) (X n) (V n) Δ (k n) (L n))
    (hs : ∀ n, stationary (ρ n) (X n)) (hd : 0 < Δ) (hk : Tendsto k atTop (𝓝 K))
    (hj : ∀ᵐ E ∂j, 0 ≤ E)
    (hl : ∀ f : ℝ → ℝ, Continuous f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
      Tendsto (fun n => L n f) atTop (𝓝 (∫ e, f e ∂j))) :
    let μ := absorption j
    let D := K-staticX j
    j {0} = 0 ∧ Integrable (fun E => 1/E) j ∧ Optical μ ∧ 0 ≤ D ∧
    (∀ ν : ℝ, 0 < ν → K-chi j ν = F μ D ν) ∧
    (∀ m k : ℕ, Tendsto (fun n => ProbabilityTheory.variance (X n (m+k)-X n k) (ρ n) / V n)
      atTop (𝓝 (W μ D (m*Δ)))) ∧
    ∀ k, Tendsto (fun n => blockCov (ρ n) (X n) k/V n) atTop (𝓝 (corr μ D Δ k)) := by
  intro μ D
  have h := windows_limit hb hs hd hk hl
  obtain ⟨hz,hp,hi,he⟩ := path_passivity hj hd (fun n => (h n).1)
  have ho := (absorption_regular hp hi).1
  refine ⟨hz,hi,ho,sub_nonneg.mpr he,fun ν => kubo_algebra hp hi K,bulk ho hd hs ?_⟩
  intro m
  have ht := (h m).2
  rw [window_pulse hp hi (by positivity) K] at ht
  rw [pulse_identity ho (by positivity)]
  exact ht

end Pinch
