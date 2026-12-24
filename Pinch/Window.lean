module

public import Pinch.Duhamel

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

/-- Time-ordered Duhamel pair kernel, extended evenly to negative energies so that it forms
a bounded continuous test function on ℝ at every fixed pulse length. -/
def window (τ E : ℝ) := ∫ t in (0:ℝ)..τ, (τ-t)*exp (-(t*|E|))

variable {τ E : ℝ}

lemma window_cont (ht : 0 ≤ τ) : Continuous (window τ) := by
  unfold window
  simp_rw [intervalIntegral.integral_of_le ht,← integral_Icc_eq_integral_Ioc]
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  unfold Function.uncurry
  fun_prop

lemma window_zero (τ : ℝ) : window τ 0 = τ^2/2 := by
  have hd (x : ℝ) : HasDerivAt (fun t => τ*t - t^2/2) (τ-x) x := by
    have hh := ((hasDerivAt_id' x).const_mul τ).sub (((hasDerivAt_id' x).pow 2).div_const 2)
    convert hh using 1
    norm_num
  simp only [window,abs_zero,mul_zero,neg_zero,exp_zero,mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

lemma window_bounds (ht : 0 ≤ τ) (E : ℝ) : 0 ≤ window τ E ∧ window τ E ≤ τ^2/2 := by
  have hi (y : ℝ) : IntegrableOn (fun t => (τ-t)*exp (-(t*|y|))) (Ioc 0 τ) volume :=
    ((show Continuous (fun t => (τ-t)*exp (-(t*|y|))) from by fun_prop).intervalIntegrable
      0 τ).1
  rw [← window_zero]
  simp only [window,intervalIntegral.integral_of_le ht]
  constructor
  · exact setIntegral_nonneg measurableSet_Ioc (fun t h => mul_nonneg
      (sub_nonneg.mpr h.2) (exp_pos _).le)
  · apply setIntegral_mono_on (hi E) (hi 0) measurableSet_Ioc
    intro t h
    have h₀ := h.1
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h.2)
    simpa using exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg h₀.le (abs_nonneg E)))

lemma window_formula (τ : ℝ) (he : 0 < E) :
    window τ E = τ * (1/E) - w τ E / E := by
  let f := fun t => ((t-τ)/E + 1/E^2) * exp (-(t*E))
  have hd (x : ℝ) : HasDerivAt f ((τ-x)*exp (-(x*E))) x := by
    have hh := ((((hasDerivAt_id' x).sub_const τ).div_const E).add_const (1/E^2)).fun_mul
      (((hasDerivAt_id' x).mul_const E).neg.exp)
    convert hh using 1
    simp only [Pi.neg_apply]
    field_simp
    ring
  unfold window w
  simp only [abs_of_pos he]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [f,zero_mul,neg_zero,exp_zero]
  ring

end Pinch
