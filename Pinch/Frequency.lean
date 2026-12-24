module

public import Pinch.Worldline

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open scoped NNReal

def rate (ν : ℝ) : ℝ≥0 := ⟨exp (-ν),(exp_pos _).le⟩

def frequencies := half.withDensity (fun ν => (rate ν : ENNReal))

lemma rate_meas : Measurable rate := by
  unfold rate
  fun_prop

instance : IsProbabilityMeasure frequencies := by
  constructor
  rw [frequencies,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hh : (∫ ν, exp (-ν) ∂half) = 1 := integral_exp_neg_Ioi_zero
  have h := ofReal_integral_eq_lintegral_ofReal
    (show Integrable (fun ν => exp (-ν)) half from integrableOn_exp_neg_Ioi 0)
    (.of_forall fun x => (exp_pos _).le)
  rw [hh,ENNReal.ofReal_one] at h
  exact (lintegral_congr_ae (.of_forall fun ν =>
    show (rate ν : ENNReal) = ENNReal.ofReal (exp (-ν)) from
      ENNReal.ofReal_coe_nnreal.symm)).trans h.symm

variable {μ : Measure ℝ} {D t : ℝ}

lemma measurable_F (ho : Optical μ) (D : ℝ) : Measurable (F μ D) := by
  have : IsLocallyFiniteMeasure μ := ho.locallyFinite
  have hm : Measurable (Function.uncurry fun ν E : ℝ => ν^2 / (E^2 + ν^2)) := by
    unfold Function.uncurry
    fun_prop
  exact measurable_const.add (measurable_const.mul
    (hm.stronglyMeasurable.integral_prod_right (ν:=μ)).measurable)

def amplitude (μ : Measure ℝ) (D ν : ℝ) := √(2/π * F μ D ν / ν^2 / exp (-ν))

lemma amplitude_meas (ho : Optical μ) (D : ℝ) : Measurable (amplitude μ D) := by
  unfold amplitude
  have := measurable_F ho D
  fun_prop

lemma power_id (μ : Measure ℝ) (hD : 0 ≤ D) (t ν : ℝ) :
    (rate ν) • (amplitude μ D ν ^ 2 * (1-cos (ν*t))) = 2/π*((1-cos (ν*t))*F μ D ν / ν^2) := by
  have hp : 0 ≤ F μ D ν := add_nonneg hD (mul_nonneg (by positivity)
    (integral_nonneg fun _ => by positivity))
  change exp (-ν) * _ = _
  rw [amplitude,sq_sqrt (by positivity)]
  ring_nf
  field_simp

lemma phase_power (ho : Optical μ) (hD : 0 ≤ D) (ht : 0 ≤ t) :
    Integrable (fun ν => amplitude μ D ν ^ 2 * (1-cos (ν*t))) frequencies ∧
    (∫ ν, amplitude μ D ν ^ 2 * (1-cos (ν*t)) ∂frequencies) = pulse μ D t := by
  constructor
  · rw [frequencies,integrable_withDensity_iff_integrable_smul rate_meas]
    exact ((pulse_int ho ht D).const_mul (2/π)).congr
      (.of_forall fun ν => (power_id μ hD t ν).symm)
  · rw [frequencies,integral_withDensity_eq_integral_toReal_smul
      rate_meas.coe_nnreal_ennreal (.of_forall fun _ => ENNReal.coe_lt_top)]
    unfold pulse
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ν => power_id μ hD t ν)

end Pinch
