module

public import Pinch.Fourier

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {μ : Measure ℝ} {t E ν D : ℝ}

def P (t E ν : ℝ) := (1-cos (ν*t)) / (ν^2+E^2)

lemma P_nonneg (t E ν : ℝ) : 0 ≤ P t E ν :=
  div_nonneg (sub_nonneg.mpr (cos_le_one _)) (by positivity)

lemma P_bound (t E : ℝ) (hn : 0 < ν) : ‖P t E ν‖ ≤ (t^2+2)*z ν := by
  rw [Real.norm_of_nonneg (P_nonneg ..), P, z, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 1 - cos (ν*t) ≤ (ν*t)^2 / 2 := by
    linarith [one_sub_sq_div_two_le_cos (x := ν*t)]
  have h' : 1 - cos (ν*t) ≤ 2 := by linarith [neg_one_le_cos (ν*t)]
  nlinarith [mul_le_mul_of_nonneg_right h' (sq_nonneg ν),
    mul_nonneg (by positivity : 0 ≤ t^2+2) (sq_nonneg E), sq_nonneg (ν*t)]

lemma P_int (t E : ℝ) : Integrable (P t E) half := by
  refine (show Integrable z half from integrable_inv_one_add_sq.restrict).const_mul
    (t^2+2) |>.mono' (by unfold P; apply Measurable.aestronglyMeasurable; fun_prop) ?_
  exact half_pos.mono fun _ h => P_bound _ _ h

lemma P_integral (ht : 0 ≤ t) (he : 0 < E) :
    (∫ ν, P t E ν ∂half) = π/2 * w t E := by
  have H := integral_comp_mul_left_Ioi' (P t E) 0 he
  rw [mul_zero, smul_eq_mul, ← integral_const_mul] at H
  unfold half
  rw [← H]
  calc
    _ = ∫ x in Ioi (0:ℝ), (z x - cos (x*(t*E)) * z x) / E := by
      apply integral_congr_ae
      filter_upwards with x
      unfold P z
      rw [show E*x*t = x*(t*E) by ring]
      field_simp
      ring
    _ = _ := by
      have hz : Integrable z := integrable_inv_one_add_sq
      have hπ : (∫ x in Ioi (0:ℝ), z x) = π/2 := by
        unfold z
        rw [integral_Ioi_inv_one_add_sq, arctan_zero, sub_zero]
      rw [integral_div, integral_sub hz.integrableOn (cos_int_kernel _).integrableOn, hπ,
        cosine_half (mul_nonneg ht he.le), w]
      ring

lemma w_lower (t : ℝ) (he : 0 < E) : t * exp (-(t*E)) ≤ w t E := by
  unfold w
  rw [le_div_iff₀ he]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t*E))
    (Real.exp_pos (-(t*E))).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h
  linarith

lemma w_limit (ht : 0 ≤ t) : Tendsto (w t) (𝓝[>] 0) (𝓝 t) := by
  have h : Continuous (fun E : ℝ => t*exp (-(t*E))) := by fun_prop
  have h' := h.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  simp only [mul_zero, neg_zero, exp_zero, mul_one] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h' tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with E he
    exact w_lower t he
  · filter_upwards [self_mem_nhdsWithin] with E he
    exact w_le ht he

lemma P_zero (ht : 0 ≤ t) : (∫ ν, P t 0 ν ∂half) = π/2 * t := by
  have h : Tendsto (fun E => ∫ ν, P t E ν ∂half) (𝓝[>] (0:ℝ))
      (𝓝 (∫ ν, P t 0 ν ∂half)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ν => (t^2+2)*z ν)
      (.of_forall fun E => (P_int t E).aestronglyMeasurable)
      (.of_forall fun E => half_pos.mono fun _ h => P_bound _ E h)
      ((show Integrable z half from integrable_inv_one_add_sq.restrict).const_mul _) ?_
    filter_upwards [half_pos] with ν hn
    exact (ContinuousAt.div (f := fun _ : ℝ => 1 - cos (ν*t))
      (g := fun E : ℝ => ν^2+E^2) (by fun_prop) (by fun_prop)
      (by positivity : ν^2+(0:ℝ)^2 ≠ 0)).continuousWithinAt
  refine tendsto_nhds_unique h (((w_limit ht).const_mul (π/2)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with E he
  exact (P_integral ht he).symm

lemma P_prod (ho : Optical μ) (ht : 0 ≤ t) :
    Integrable (Function.uncurry (P t)) (μ.prod half) := by
  refine tonelli_pos (by
    unfold Function.uncurry P
    fun_prop) (.of_forall fun _ => .of_forall fun _ => P_nonneg ..)
    (.of_forall fun _ => P_int ..) ?_
  exact ((ho.int_w ht).const_mul (π/2)).congr
    (ho.1.mono fun _ he => (P_integral ht he).symm)

lemma pulse_split (μ : Measure ℝ) (D t : ℝ) (hn : 0 < ν) :
    (1-cos (ν*t)) * F μ D ν / ν^2 =
    D * P t 0 ν + 2/π * ∫ E, P t E ν ∂μ := by
  unfold F
  rw [mul_add, add_div]
  congr 1
  · simp only [P, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    ring
  rw [mul_left_comm, mul_div_assoc, ← integral_const_mul, ← integral_div]
  congr 1
  apply integral_congr_ae
  filter_upwards with E
  unfold P
  rw [add_comm (E^2)]
  field_simp

lemma pulse_int (ho : Optical μ) (ht : 0 ≤ t) (D : ℝ) :
    Integrable (fun ν => (1-cos (ν*t))*F μ D ν / ν^2) half := by
  have : IsLocallyFiniteMeasure μ := ho.locallyFinite
  have h := (P_prod ho ht).integral_prod_right
  exact (((P_int t 0).const_mul D).add (h.const_mul (2/π))).congr
    (half_pos.mono fun _ hn => (pulse_split μ D t hn).symm)

theorem pulse_identity (ho : Optical μ) (ht : 0 ≤ t) (D : ℝ) : pulse μ D t = W μ D t := by
  have : IsLocallyFiniteMeasure μ := ho.locallyFinite
  have h := P_prod ho ht
  have hi : Integrable (fun ν => ∫ E, P t E ν ∂μ) half := h.integral_prod_right
  have he : (∫ ν, ∫ E, P t E ν ∂μ ∂half) = π/2 * ∫ E, w t E ∂μ := by
    rw [← integral_integral_swap h, ← integral_const_mul]
    exact integral_congr_ae (ho.1.mono fun _ he => P_integral ht he)
  change 2/π * (∫ ν, (1-cos (ν*t))*F μ D ν / ν^2 ∂half) = _
  rw [integral_congr_ae (half_pos.mono fun _ hn => pulse_split μ D t hn),
    integral_add ((P_int t 0).const_mul D) (hi.const_mul (2/π)),
    integral_const_mul, integral_const_mul, P_zero ht, he]
  change _ = D*t + 2/π * ∫ E, w t E ∂μ
  field_simp

end Pinch
