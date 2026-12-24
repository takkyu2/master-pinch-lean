module

public import Pinch.Layer

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open scoped FourierTransform
open Complex (I)

/-- A Fourier inversion proof of the cosine integral in the pulse kernel. -/
def lap (x : ℝ) : ℂ := ↑(Real.exp (-|x|))

lemma lap_int : Integrable lap := by
  suffices h : Integrable (fun x : ℝ => Real.exp (-|x|)) from h.ofReal
  rw [← integrableOn_univ, ← (show Iic (0:ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi)]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_Iic 0).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    rw [abs_of_nonpos hx, neg_neg]
  · refine (integrableOn_exp_neg_Ioi 0).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [abs_of_pos hx]

lemma phase_int {f : ℝ → ℂ} (hi : Integrable f) (t : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (↑(-2*π*x*t) * I) • f x) := by
  refine hi.mono
    ((show Continuous (fun x : ℝ => Complex.exp (↑(-2*π*x*t) * I)) by fun_prop).aestronglyMeasurable.smul hi.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma lap_fourier (u : ℝ) :
    𝓕 lap u = ↑(2 * z (2*π*u) : ℝ) := by
  let k : ℝ := 2*π*u
  let a : ℂ := 1-↑k*I
  let b : ℂ := -1-↑k*I
  have ha : 0 < a.re := by simp [a]
  have hb : b.re < 0 := by simp [b]
  let f (x : ℝ) := Complex.exp (↑(-2*π*x*u) * I) • lap x
  have hf : Integrable f := phase_int lap_int u
  have hl : (∫ x in Iic (0:ℝ), f x) = 1 / a := by
    have H := integral_exp_mul_complex_Iic ha 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at H
    rw [← H]
    apply setIntegral_congr_fun measurableSet_Iic
    intro x hx
    simp only [f, lap, smul_eq_mul, Complex.ofReal_exp, abs_of_nonpos hx, neg_neg,
      ← Complex.exp_add]
    congr 1
    unfold a k
    push_cast
    ring
  have hr : (∫ x in Ioi (0:ℝ), f x) = -1 / b := by
    have H := integral_exp_mul_complex_Ioi hb 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at H
    rw [← H]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [f, lap, smul_eq_mul, Complex.ofReal_exp, abs_of_pos hx, ← Complex.exp_add]
    congr 1
    unfold b k
    push_cast
    ring
  rw [Real.fourier_real_eq_integral_exp_smul, ← intervalIntegral.integral_Iic_add_Ioi
    (b := 0) hf.integrableOn hf.integrableOn, hl, hr]
  have hprod : a*b = -↑(1+k^2 : ℝ) := by
    unfold a b
    push_cast
    linear_combination - (k:ℂ)^2 * Complex.I_sq.symm
  have hn : (↑(1+k^2:ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (1+k^2:ℝ) ≠ 0 by positivity)
  have hp : a*b ≠ 0 := by rw [hprod]; exact neg_ne_zero.mpr hn
  change 1/a + -1/b = ↑(2 * (1+k^2)⁻¹ : ℝ)
  rw [div_add_div _ _ (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp), hprod,
    show 1*b + a*(-1) = -(2:ℂ) by unfold a b; ring, neg_div_neg_eq,
    Complex.ofReal_mul, Complex.ofReal_inv]
  norm_num [div_eq_mul_inv]

lemma lap_fourier_int : Integrable (𝓕 lap) := by
  have h : Integrable (fun x : ℝ => 2 * z (2*π*x)) :=
    (integrable_inv_one_add_mul_sq (b := 2*π) (by positivity)).const_mul _
  exact h.ofReal.congr (.of_forall fun x => (lap_fourier x).symm)

lemma cosine_int (t : ℝ) :
    (∫ x : ℝ, Real.cos (x*t) * z x) = π * Real.exp (-|t|) := by
  have h := lap_int.fourierInv_fourier_eq lap_fourier_int (v := t)
    (show Continuous lap by unfold lap; fun_prop).continuousAt
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at h
  have H := integral_re (phase_int lap_fourier_int (-t))
  rw [h] at H
  let g (x : ℝ) := Real.cos (x*t) * z x
  have h' : (∫ x : ℝ, g (2*π*x)) * 2 = Real.exp (-|t|) := by
    rw [← integral_mul_const]
    refine Eq.trans ?_ H
    apply integral_congr_ae
    filter_upwards with x
    rw [lap_fourier, smul_eq_mul, RCLike.re_to_complex, Complex.mul_re,
      Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      show -2*π*x*(-t) = 2*π*x*t by ring]
    unfold g
    ring
  rw [Measure.integral_comp_mul_left g (2*π), abs_of_pos (by positivity), smul_eq_mul] at h'
  change (∫ x : ℝ, g x) = _
  rw [← h']
  field_simp

lemma cos_int_kernel (t : ℝ) : Integrable (fun x : ℝ => cos (x*t) * z x) := by
  refine integrable_inv_one_add_sq.mono' (by
    exact ((show Continuous (fun x : ℝ => cos (x*t)) by fun_prop).mul z_cont).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (z_pos x).le]
  exact mul_le_of_le_one_left (z_pos x).le (abs_cos_le_one _)

lemma even_integral {f : ℝ → ℝ} (hi : Integrable f) (he : ∀ x, f (-x) = f x) :
    (∫ x in Ioi (0:ℝ), f x) = (∫ x : ℝ, f x) / 2 := by
  have H := integral_comp_neg_Ioi 0 f
  simp only [he, neg_zero] at H
  have h := intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn
  linarith

lemma cosine_half {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in Ioi (0:ℝ), cos (x*t) * z x) = π/2 * exp (-t) := by
  rw [even_integral (cos_int_kernel t) (fun x => by simp [z,neg_mul]), cosine_int, abs_of_nonneg ht]
  ring

end Pinch
