module

public import Pinch.RandomPhase

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open ProbabilityTheory

attribute [local instance] two_pi_positive
local notation "Φ" => AddCircle (2*π)
local notation "Haar" => (AddCircle.haarAddCircle (T:=2*π))
local notation "law" => frequencies.prod Haar

def motion (μ : Measure ℝ) (D t : ℝ) (ω : ℝ × Φ) :=
  amplitude μ D ω.1 * oscillation (ω.1*t) ω.2

variable {μ : Measure ℝ} {D Δ t : ℝ}

lemma motion_zero (μ : Measure ℝ) (D : ℝ) : motion μ D 0 = 0 := by
  ext ω
  simp [motion,oscillation]

lemma motion_meas (ho : Optical μ) (D t : ℝ) : Measurable (motion μ D t) := by
  exact ((amplitude_meas ho D).comp measurable_fst).mul
    ((cphase_cont.measurable.comp (turn_continuous t).measurable.snd).sub
      (cphase_cont.measurable.comp measurable_snd))

lemma motion_transfer (μ : Measure ℝ) (D t s : ℝ) :
    motion μ D (t+s) - motion μ D s = motion μ D t ∘ turn s := by
  ext ω
  simp only [motion,Pi.sub_apply,Function.comp_apply,oscillation,turn]
  rw [mul_add,AddCircle.coe_add,add_comm (↑(ω.1*t):Φ),← add_assoc]
  ring

lemma phase_energy (μ : Measure ℝ) (D t ν : ℝ) :
    (∫ θ, motion μ D t (ν,θ)^2 ∂Haar) = amplitude μ D ν ^ 2 * (1-cos (ν*t)) := by
  simp only [motion,mul_pow,integral_const_mul,phase_second]

lemma motion_L2 (ho : Optical μ) (hD : 0 ≤ D) (ht : 0 ≤ t) :
    MemLp (motion μ D t) 2 law := by
  have hm := motion_meas ho D t
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable,
    integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable]
  refine ⟨.of_forall fun ν => ?_,?_⟩
  · have hc : Continuous (fun θ => motion μ D t (ν,θ)^2) :=
      ((continuous_const (y:=amplitude μ D ν)).mul (oscillation_cont (ν*t))).pow 2
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · simp only [Real.norm_of_nonneg (sq_nonneg _),phase_energy]
    exact (phase_power ho hD ht).1

lemma motion_mean (ho : Optical μ) (hD : 0 ≤ D) (ht : 0 ≤ t) :
    (∫ ω, motion μ D t ω ∂law) = 0 := by
  rw [integral_prod _ ((motion_L2 ho hD ht).integrable (by norm_num))]
  simp only [motion,integral_const_mul,oscillation_mean,mul_zero,integral_zero]

lemma motion_var (ho : Optical μ) (hD : 0 ≤ D) (ht : 0 ≤ t) :
    variance (motion μ D t) law = pulse μ D t := by
  rw [variance_eq_integral (motion_meas ho D t).aemeasurable, motion_mean ho hD ht]
  simp only [sub_zero]
  rw [integral_prod _ (motion_L2 ho hD ht).integrable_sq]
  simp only [phase_energy]
  exact (phase_power ho hD ht).2

theorem motion_law {μ : Measure ℝ} {D Δ : ℝ} (ho : Optical μ) (hD : 0 ≤ D) (hd : 0 < Δ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (X : ℕ → Ω → ℝ),
      IsProbabilityMeasure ρ ∧ stationary ρ X ∧ matchesPulse ρ X μ D Δ ∧
      ∀ k : ℕ, ∃ T : Ω → Ω, MeasurePreserving T ρ ρ ∧ ∀ n : ℕ,
        X (n+k) - X k = (X n-X 0) ∘ T := by
  let X := fun n : ℕ => motion μ D (n*Δ)
  have h₀ : X 0 = 0 := by simp [X,motion_zero]
  have he (n k : ℕ) : X (n+k) - X k = (X n-X 0) ∘ turn (k*Δ) := by
    rw [h₀,sub_zero]
    dsimp [X]
    rw [Nat.cast_add,add_mul,motion_transfer]
  refine ⟨ℝ × Φ,inferInstance,law,X,inferInstance,⟨fun n => motion_L2 ho hD
    (by positivity : 0 ≤ n*Δ),?_⟩,?_,fun k => ⟨_,turn_preserving (k*Δ),fun n => he n k⟩⟩
  · intro k n
    rw [he n k,h₀,sub_zero]
    have hm : Measurable (X n) := motion_meas ho D _
    have hp := turn_preserving (k*Δ)
    refine ⟨(hm.comp hp.measurable).aemeasurable,hm.aemeasurable,?_⟩
    rw [← Measure.map_map hm hp.measurable,hp.map_eq]
  · intro n
    have ht : 0 ≤ n*Δ := by positivity
    rw [h₀,sub_zero,curvature_eq (motion_L2 ho hD ht)]
    exact motion_var ho hD ht

end Pinch
