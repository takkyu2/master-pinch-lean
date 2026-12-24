module

public import Pinch.Defs

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {μ : Measure ℝ} {r x t D : ℝ}

/-- The Kubo optical response kernel after division by the Matsubara frequency. -/
def kernel (r E : ℝ) := r / (E^2 + r^2)
def J (μ : Measure ℝ) (r : ℝ) := ∫ E, kernel r E ∂μ
def w (t E : ℝ) := (1 - exp (-(t*E))) / E

lemma kernel_pos (hr : 0 < r) (E : ℝ) : 0 < kernel r E := by
  unfold kernel
  positivity

lemma kernel_le_inv (hr : 0 < r) (E : ℝ) : kernel r E ≤ 1/r := by
  unfold kernel
  rw [div_le_div_iff₀ (by positivity) hr]
  nlinarith [sq_nonneg E]

lemma kernel_le_invE (hr : 0 < r) {E : ℝ} (he : 0 < E) : kernel r E ≤ 1/E := by
  unfold kernel
  rw [div_le_div_iff₀ (by positivity) he]
  nlinarith [sq_nonneg (r - E)]

lemma w_nonneg (ht : 0 ≤ t) {E : ℝ} (he : 0 < E) : 0 ≤ w t E := by
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) he.le

lemma w_le (_ht : 0 ≤ t) {E : ℝ} (he : 0 < E) : w t E ≤ t := by
  exact (div_le_iff₀ he).mpr (by linarith [Real.add_one_le_exp (-(t*E))])

lemma w_le_invE {E : ℝ} (he : 0 < E) : w t E ≤ 1/E :=
  div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(t*E))]) he.le

lemma Optical.int_of_bounds (h : Optical μ) {f : ℝ → ℝ} {A : ℝ}
    (hf : AEStronglyMeasurable f μ) (_ha : 0 ≤ A)
    (hb : ∀ E, 0 < E → 0 ≤ f E ∧ f E ≤ A ∧ f E ≤ 1/E) :
    Integrable f μ := by
  refine (h.2.const_mul (A+1)).mono' hf ?_
  filter_upwards [h.1] with E he
  obtain ⟨h₀, h₁, h₂⟩ := hb E he
  rw [Real.norm_of_nonneg h₀, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  linarith [(le_div_iff₀ he).mp h₂]

lemma Optical.int_kernel (h : Optical μ) (hr : 0 < r) : Integrable (kernel r) μ := by
  refine h.int_of_bounds (A := 1/r) ?_ (by positivity)
    (fun E he => ⟨(kernel_pos hr E).le, kernel_le_inv hr E, kernel_le_invE hr he⟩)
  unfold kernel
  apply Measurable.aestronglyMeasurable
  fun_prop

lemma Optical.int_w (h : Optical μ) (ht : 0 ≤ t) : Integrable (w t) μ := by
  refine h.int_of_bounds (A := t) ?_ ht
    (fun E he => ⟨w_nonneg ht he, w_le ht he, w_le_invE he⟩)
  unfold w
  apply Measurable.aestronglyMeasurable
  fun_prop

lemma Optical.indicator_int (h : Optical μ) (hx : 0 ≤ x) :
    Integrable ((Ioc (0 : ℝ) x).indicator fun _ => (1 : ℝ)) μ := by
  refine (h.2.const_mul (1+x)).mono' (aestronglyMeasurable_const.indicator measurableSet_Ioc) ?_
  filter_upwards [h.1] with E he
  rw [← mul_div_assoc, mul_one]
  by_cases hEx : E ≤ x
  · rw [indicator_of_mem (mem_Ioc.mpr ⟨he,hEx⟩), norm_one, le_div_iff₀ (by positivity)]
    linarith
  · rw [indicator_of_notMem (mt (fun h' : E ∈ Ioc 0 x => h'.2) hEx), norm_zero]
    positivity

lemma Optical.finite (h : Optical μ) (x : ℝ) : μ (Ioc 0 x) ≠ ⊤ := by
  by_cases hx : 0 ≤ x
  · have H := (integrable_indicator_iff measurableSet_Ioc).mp (h.indicator_int hx)
    have h' := (integrableOn_const_iff (C := (1:ℝ))).mp H
    simpa [lt_top_iff_ne_top] using h'
  · simp [Ioc_eq_empty (not_lt.mpr (le_of_not_ge hx))]

lemma Optical.locallyFinite (h : Optical μ) : IsLocallyFiniteMeasure μ := by
  constructor
  intro x
  refine ⟨Iio (x+1), Iio_mem_nhds (by linarith), lt_of_le_of_lt ?_
    (lt_top_iff_ne_top.mpr (h.finite (x+1)))⟩
  apply measure_mono_ae
  filter_upwards [h.1] with E he
  exact fun hx => mem_Ioc.mpr ⟨he,le_of_lt hx⟩

lemma mass_eq (μ : Measure ℝ) (x : ℝ) :
    mass μ x = ∫ E, (Ioc 0 x).indicator (fun _ => (1 : ℝ)) E ∂μ := by
  simp [mass, integral_indicator measurableSet_Ioc]

lemma mass_nonneg (μ : Measure ℝ) (x : ℝ) : 0 ≤ mass μ x := measureReal_nonneg

lemma mass_mono (h : Optical μ) : Monotone (mass μ) := by
  intro a b hab
  exact measureReal_mono (Ioc_subset_Ioc_right hab) (h.finite b)

lemma slope_eq (μ : Measure ℝ) (hr : 0 < r) :
    F μ 0 r / r = 2 / π * J μ r := by
  unfold F J kernel
  rw [zero_add, mul_div_assoc, ← integral_div]
  congr 1
  apply integral_congr_ae
  filter_upwards with E
  field_simp

lemma J_nonneg (μ : Measure ℝ) (hr : 0 < r) : 0 ≤ J μ r :=
  integral_nonneg fun E => (kernel_pos hr E).le

lemma mass_le (h : Optical μ) (hr : 0 < r) :
    mass μ r / r ≤ 2 * J μ r := by
  rw [mass_eq, ← integral_div, J, ← integral_const_mul]
  refine integral_mono_ae ((h.indicator_int hr.le).div_const _)
    ((h.int_kernel hr).const_mul _) ?_
  filter_upwards [h.1] with E he
  by_cases hEr : E ≤ r
  · rw [indicator_of_mem (mem_Ioc.mpr ⟨he,hEr⟩), kernel, ← mul_div_assoc,
      div_le_div_iff₀ hr (by positivity)]
    nlinarith
  · rw [indicator_of_notMem (mt (fun h' : E ∈ Ioc 0 r => h'.2) hEr), zero_div]
    exact mul_nonneg (by norm_num) (kernel_pos hr E).le

lemma mass_uv (h : Optical μ) (hr : 0 < r) :
    mass μ r ≤ (1+r) * ∫ E, 1/(1+E) ∂μ := by
  rw [mass_eq, ← integral_const_mul]
  refine integral_mono_ae (h.indicator_int hr.le) (h.2.const_mul _) ?_
  filter_upwards [h.1] with E he
  rw [← mul_div_assoc, mul_one]
  by_cases hEr : E ≤ r
  · rw [indicator_of_mem (mem_Ioc.mpr ⟨he,hEr⟩), le_div_iff₀ (by positivity)]
    linarith
  · rw [indicator_of_notMem (mt (fun h' : E ∈ Ioc 0 r => h'.2) hEr)]
    positivity

end Pinch
