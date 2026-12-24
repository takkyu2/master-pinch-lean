module

public import Pinch.Frequency

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

local instance two_pi_positive : Fact (0 < 2*π) := ⟨by positivity⟩
local notation "Φ" => AddCircle (2*π)
local notation "Haar" => (AddCircle.haarAddCircle (T:=2*π))

/-- A random angle with a frequency-dependent phase translation. -/
def turn (t : ℝ) (ω : ℝ × Φ) : ℝ × Φ := (ω.1,ω.2+↑(ω.1*t))

lemma turn_continuous (t : ℝ) : Continuous (turn t) := by
  exact continuous_fst.prodMk (continuous_snd.add
    ((AddCircle.continuous_mk' (2*π)).comp (continuous_fst.mul continuous_const)))

lemma turn_preserving (t : ℝ) :
    MeasurePreserving (turn t) (frequencies.prod Haar) (frequencies.prod Haar) := by
  have hm := (turn_continuous t).measurable
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs,Measure.prod_apply (hm hs),Measure.prod_apply hs]
  apply lintegral_congr
  intro ν
  exact (measurePreserving_add_right Haar (↑(ν*t):Φ)).measure_preimage
    ((measurable_prodMk_left hs).nullMeasurableSet)

def cphase (θ : Φ) : ℝ := Angle.cos θ

def oscillation (x : ℝ) (θ : Φ) := cphase (θ+(↑x : Φ)) - cphase θ

lemma cphase_cont : Continuous cphase := Angle.continuous_cos

lemma oscillation_cont (x : ℝ) : Continuous (oscillation x) :=
  (cphase_cont.comp (continuous_id.add (continuous_const (y:=(x:Φ))))).sub cphase_cont

lemma oscillation_mean (x : ℝ) : (∫ θ, oscillation x θ ∂Haar) = 0 := by
  have hi : Integrable cphase Haar :=
    cphase_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold oscillation
  rw [integral_sub _ hi,integral_add_right_eq_self cphase,sub_self]
  exact (measurePreserving_add_right Haar (↑x:Φ)).integrable_comp_of_integrable hi

lemma trig_pair (x : ℝ) (θ : Angle) :
    (Angle.cos (θ+↑x) - Angle.cos θ)^2 +
    (Angle.cos (θ+↑(π/2)+↑x) - Angle.cos (θ+↑(π/2)))^2 = 2*(1-cos x) := by
  have h := Angle.cos_add (θ+↑x) (-θ)
  rw [add_right_comm θ, add_neg_cancel, zero_add, Angle.cos_coe,Angle.cos_neg,Angle.sin_neg] at h
  rw [add_right_comm θ, Angle.cos_add_pi_div_two,Angle.cos_add_pi_div_two]
  linear_combination Angle.cos_sq_add_sin_sq (θ+↑x) + Angle.cos_sq_add_sin_sq θ + 2*h

lemma quarter_turn (x : ℝ) (θ : Φ) :
    oscillation x θ^2 + oscillation x (θ+↑(π/2))^2 = 2*(1-cos x) := trig_pair x θ

lemma phase_second (x : ℝ) : (∫ θ, oscillation x θ^2 ∂Haar) = 1 - cos x := by
  have hi : Integrable (fun θ => oscillation x θ^2) Haar :=
    ((oscillation_cont x).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh := (measurePreserving_add_right Haar (↑(π/2):Φ)).integrable_comp_of_integrable hi
  have he := integral_add hi hh
  simp only [Function.comp_apply,quarter_turn,integral_const,probReal_univ,one_smul] at he
  rw [integral_add_right_eq_self (fun θ => oscillation x θ^2)] at he
  linarith

end Pinch
