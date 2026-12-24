module

public import Pinch.HeatRate

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {μ : Measure ℝ} {t x y a b σ : ℝ}

def potential (μ : Measure ℝ) (t : ℝ) := ∫ E, w t E ∂μ

lemma ratio_increment (μ : Measure ℝ) (a t : ℝ) :
    opticalRatio μ a t = (potential μ (a*t) - potential μ t)/log a := by
  simp only [opticalRatio,W,zero_mul,zero_add,potential,w]
  rw [← mul_sub,← mul_assoc,show π*(2/π) = 2 by field_simp]
  exact mul_div_mul_left _ _ (by norm_num)

lemma Optical.potential_deriv (ho : Optical μ) (ht : 0 < t) :
    HasDerivAt (potential μ) (densityTime μ t) t := by
  have ht' : 0 < t/2 := by positivity
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=w)
    (F':=fun t E => exp (-(t*E))) (Ioi_mem_nhds (show t/2 < t by linarith))
    (Eventually.of_forall fun _ => by unfold w; apply Measurable.aestronglyMeasurable; fun_prop)
    (ho.int_w ht.le) (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
    (ho.heat_int ht') ?_).2
  · filter_upwards [ho.1] with E he
    intro x hx
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (mem_Ioi.mp hx).le he.le)
  filter_upwards [ho.1] with E he
  intro x _
  have h := (((((hasDerivAt_id' x).mul_const E).neg).exp).const_sub 1).div_const E
  convert h using 1
  · rfl
  simp
  field_simp

lemma Optical.heat_anti (ho : Optical μ) (hx : 0 < x) (hxy : x ≤ y) :
    densityTime μ y ≤ densityTime μ x := by
  refine integral_mono_ae (ho.heat_int (hx.trans_le hxy)) (ho.heat_int hx) ?_
  filter_upwards [ho.1] with E he
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hxy he.le))

lemma Optical.chord (ho : Optical μ) (hx : 0 < x) (hxy : x < y) :
    densityTime μ y ≤ (potential μ y - potential μ x)/(y-x) ∧
      (potential μ y - potential μ x)/(y-x) ≤ densityTime μ x := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (potential μ) (densityTime μ) hxy
    (fun _ h => (ho.potential_deriv (hx.trans_le h.1)).continuousAt.continuousWithinAt)
    (fun _ h => ho.potential_deriv (hx.trans h.1))
  rw [← he]
  exact ⟨ho.heat_anti (hx.trans hz.1) hz.2.le,ho.heat_anti hx hz.1.le⟩

lemma Optical.rate_witness (ho : Optical μ) (ha : 1 < a) (ht : 0 < t) :
    ∃ u : ℝ, t < u ∧ u < a*t ∧ opticalRatio μ a t = u*densityTime μ u := by
  have hl : t < a*t := lt_mul_of_one_lt_left ht ha
  have h₁ (x : ℝ) : HasDerivAt (fun s => potential μ (exp s))
      (exp x * densityTime μ (exp x)) x := by
    rw [mul_comm]
    exact (ho.potential_deriv (exp_pos x)).comp x (hasDerivAt_exp x)
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (fun s => potential μ (exp s))
    (fun s => exp s * densityTime μ (exp s)) (log_lt_log ht hl)
    (fun s _ => (h₁ s).continuousAt.continuousWithinAt) (fun s _ => h₁ s)
  have ha' := one_pos.trans ha
  have hx₁ := exp_lt_exp.mpr hx.1
  have hx₂ := exp_lt_exp.mpr hx.2
  rw [exp_log ht] at hx₁
  rw [exp_log (mul_pos ha' ht)] at hx₂
  rw [exp_log (mul_pos ha' ht),exp_log ht,log_mul ha'.ne' ht.ne',add_sub_cancel_right] at he
  exact ⟨exp x,hx₁,hx₂,(ratio_increment μ _ _).trans he.symm⟩

theorem Optical.ratio_limit (ho : Optical μ) (ha : 1 < a)
    (h : Tendsto (fun r => F μ 0 r/r) (𝓝[>] 0) (𝓝 σ)) :
    Tendsto (opticalRatio μ a) atTop (𝓝 σ) := by
  have ht := (heat_limit_iff ho).mp h
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨T,hT⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp ht ε he)
  filter_upwards [eventually_ge_atTop T,eventually_gt_atTop (0:ℝ)] with t ht' ht''
  obtain ⟨u,hu,_,he⟩ := ho.rate_witness ha ht''
  rw [he]
  exact hT u (ht'.trans hu.le)

def chordRatio (μ : Measure ℝ) (a t : ℝ) :=
  (potential μ (a*t) - potential μ t)/(a-1)

lemma Optical.chord_ratio (ho : Optical μ) (ha : 1 < a) (ht : 0 < t) :
    t*densityTime μ (a*t) ≤ chordRatio μ a t ∧
      chordRatio μ a t ≤ t*densityTime μ t := by
  have hl : t < a*t := lt_mul_of_one_lt_left ht ha
  have he : chordRatio μ a t = t * ((potential μ (a*t) - potential μ t)/(a*t-t)) := by
    rw [chordRatio,show a*t-t = (a-1)*t by ring]
    field_simp
  obtain ⟨h₁,h₂⟩ := ho.chord ht hl
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_left h₁ ht.le,mul_le_mul_of_nonneg_left h₂ ht.le⟩

lemma Optical.chord_shift (ho : Optical μ) (ha : 1 < a) (ht : 0 < t) :
    t*densityTime μ t ≤ a*chordRatio μ a (a⁻¹*t) := by
  have ha' := one_pos.trans ha
  have h := mul_le_mul_of_nonneg_left
    (ho.chord_ratio ha (by positivity : 0 < a⁻¹*t)).1 ha'.le
  rwa [mul_inv_cancel_left₀ ha'.ne',← mul_assoc a,mul_inv_cancel_left₀ ha'.ne'] at h

end Pinch
