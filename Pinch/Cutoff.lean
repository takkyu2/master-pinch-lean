module

public import Pinch.Pulse

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

/-!
This module compares the imaginary-time pulse W(1/r) with a sharp infrared
cutoff in the integral of F_ν(0) / ν²; the discrepancy is bounded by twice
the Matsubara slope at the cutoff frequency.
-/

variable {μ : Measure ℝ} {r E s ν : ℝ}

def R (r E : ℝ) := (2/π * arctan (E/r)) / E
def G (E ν : ℝ) := 2/π / (ν^2+E^2)
def T (μ : Measure ℝ) (r : ℝ) := ∫ ν in Ioi r, F μ 0 ν / ν^2

lemma two_pi_le_one : (2:ℝ) / π ≤ 1 :=
  (div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_three])

lemma R_bounds (hr : 0 < r) (he : 0 < E) :
    0 ≤ R r E ∧ R r E ≤ 1/r ∧ R r E ≤ 1/E := by
  have hp := (arctan_nonneg.mpr (div_nonneg he.le hr.le))
  have hl : 2/π * arctan (E/r) ≤ arctan (E/r) :=
    mul_le_of_le_one_left hp two_pi_le_one
  unfold R
  refine ⟨by positivity, (div_le_iff₀ he).mpr ?_, div_le_div_of_nonneg_right ?_ he.le⟩
  · simpa [div_eq_mul_inv,mul_comm] using hl.trans (arctan_le_self (by positivity))
  · calc
      _ ≤ 2/π * (π/2) := mul_le_mul_of_nonneg_left
        (arctan_lt_pi_div_two _).le (by positivity)
      _ = _ := by field_simp

lemma R_int (ho : Optical μ) (hr : 0 < r) : Integrable (R r) μ := by
  refine ho.int_of_bounds (A := 1/r) ?_ (by positivity) (fun _ he => R_bounds hr he)
  unfold R
  apply Measurable.aestronglyMeasurable
  fun_prop

lemma arctan_tail (hr : 0 < r) (he : 0 < E) :
    π/2 - arctan (r/E) = arctan (E/r) := by
  rw [← arctan_inv_of_pos (div_pos hr he), inv_div]

lemma G_integral (hr : 0 < r) (he : 0 < E) :
    (∫ ν in Ioi r, G E ν) = R r E := by
  have H := integral_comp_mul_left_Ioi' (G E) (r/E) he
  rw [mul_div_cancel₀ _ he.ne', smul_eq_mul, ← integral_const_mul] at H
  rw [← H]
  calc
    _ = ∫ u in Ioi (r/E), 2/π * (1+u^2)⁻¹ / E := by
      apply integral_congr_ae
      filter_upwards with u
      unfold G
      field_simp
      ring
    _ = _ := by
      rw [integral_div, integral_const_mul, integral_Ioi_inv_one_add_sq, arctan_tail hr he, R]

lemma G_int (he : 0 < E) : Integrable (G E) := by
  refine (((kernel_int_vol he).const_mul (2/π)).div_const E).congr ?_
  filter_upwards with ν
  unfold kernel G
  field_simp

lemma G_prod (ho : Optical μ) (hr : 0 < r) :
    Integrable (Function.uncurry G) (μ.prod (volume.restrict (Ioi r))) := by
  refine tonelli_pos (by unfold Function.uncurry G; fun_prop)
    (.of_forall fun E => .of_forall fun ν => by unfold G; positivity)
    (ho.1.mono fun E he => (G_int he).restrict) ?_
  exact (R_int ho hr).congr (ho.1.mono fun _ he => (G_integral hr he).symm)

lemma G_F (μ : Measure ℝ) (hn : 0 < ν) :
    (∫ E, G E ν ∂μ) = F μ 0 ν / ν^2 := by
  rw [F,zero_add,mul_div_assoc,← integral_div,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with E
  unfold G
  rw [add_comm (E^2)]
  field_simp

lemma T_int (ho : Optical μ) (hr : 0 < r) :
    IntegrableOn (fun ν => F μ 0 ν / ν^2) (Ioi r) volume := by
  have : IsLocallyFiniteMeasure μ := ho.locallyFinite
  exact (G_prod ho hr).integral_prod_right.congr
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hν => G_F μ (hr.trans hν))

lemma T_eq (ho : Optical μ) (hr : 0 < r) : T μ r = ∫ E, R r E ∂μ := by
  have : IsLocallyFiniteMeasure μ := ho.locallyFinite
  refine Eq.trans ?_ ((integral_integral_swap (G_prod ho hr)).symm.trans ?_)
  · exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun _ hν =>
      (G_F μ (hr.trans hν)).symm)
  · exact integral_congr_ae (ho.1.mono fun _ he => G_integral hr he)

lemma R_error (hr : 0 < r) (he : 0 < E) :
    |w r⁻¹ E - R r E| ≤ 2 * kernel r E := by
  obtain ⟨h₀,h₁,h₂⟩ := R_bounds hr he
  have hw := w_nonneg (inv_nonneg.mpr hr.le) he
  have hw' : w r⁻¹ E ≤ 1/r := by rw [one_div]; exact w_le (by positivity) he
  unfold kernel
  rcases le_total E r with h | h
  · have hb : 1/r ≤ 2 * (r/(E^2+r^2)) := by
      rw [← mul_div_assoc,div_le_div_iff₀ hr (by positivity)]
      nlinarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hb : r/E/E ≤ 2 * (r/(E^2+r^2)) := by
    rw [← mul_div_assoc,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show r^2 ≤ E^2 by nlinarith) hr.le]
  have hw₁ : 1/E - w r⁻¹ E ≤ r/E/E := by
    unfold w
    rw [← sub_div, sub_sub_cancel, exp_neg, inv_mul_eq_div]
    apply div_le_div_of_nonneg_right _ he.le
    rw [← inv_div E r]
    apply inv_anti₀ (by positivity)
    linarith [Real.add_one_le_exp (E/r)]
  have hR : 1/E - R r E ≤ r/E/E := by
    unfold R
    rw [← sub_div, ← arctan_tail hr he, mul_sub, show 2/π * (π/2) = 1 by field_simp,
      sub_sub_cancel]
    have ha := arctan_nonneg.mpr (div_pos hr he).le
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left ha two_pi_le_one).trans
      (arctan_le_self (by positivity))) he.le
  exact abs_le.mpr ⟨by linarith, by linarith [w_le_invE (t := r⁻¹) he]⟩

theorem cutoff_error (ho : Optical μ) (hr : 0 < r) :
    |W μ 0 r⁻¹ - 2/π * T μ r| ≤ 2 * (F μ 0 r / r) := by
  change |0*r⁻¹ + 2/π * (∫ E, w r⁻¹ E ∂μ) - 2/π * T μ r| ≤ _
  rw [zero_mul, zero_add, T_eq ho hr, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : 0 < 2/π), slope_eq μ hr, mul_left_comm 2 (2/π)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi := ho.int_w (inv_nonneg.mpr hr.le)
  have hj := R_int ho hr
  rw [← integral_sub hi hj, J, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae (hi.sub hj).abs
    ((ho.int_kernel hr).const_mul 2) (ho.1.mono fun _ he => R_error hr he))

end Pinch
