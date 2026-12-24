module

public import Pinch.Dyadic

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {μ : Measure ℝ} {r D σ : ℝ}

lemma F_eq (μ : Measure ℝ) (D : ℝ) (hr : 0 < r) :
    F μ D r = D + (2 / π * J μ r) * r := by
  rw [← slope_eq μ hr, div_mul_cancel₀ _ hr.ne']
  simp [F]

lemma D_le (μ : Measure ℝ) (D : ℝ) (hr : 0 < r) : D ≤ F μ D r := by
  rw [F_eq μ D hr]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by positivity)
    (J_nonneg μ hr)) hr.le)

lemma Optical.F_limit (h : Optical μ) (D : ℝ) :
    Tendsto (F μ D) (𝓝[>] 0) (𝓝 D) := by
  have t : Tendsto (fun r : ℝ => ∫ E, r^2 / (E^2 + r^2) ∂μ) (𝓝[>] 0) (𝓝 0) := by
    conv_rhs => rw [← integral_zero ℝ ℝ (μ := μ)]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun E => 2 * (1 / (1+E))) (.of_forall (fun _ => by apply Measurable.aestronglyMeasurable; fun_prop)) ?_
      (h.2.const_mul 2) ?_
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))]
        with r hr hr₁
      change 0 < r at hr
      change r < 1 at hr₁
      filter_upwards [h.1] with E he
      rw [Real.norm_of_nonneg (by positivity), ← mul_div_assoc, mul_one,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h' : r^2 ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h' (sq_nonneg E), sq_nonneg (r*E-r)]
    · filter_upwards [h.1] with E he
      have t : ContinuousAt (fun r : ℝ => r^2/(E^2+r^2)) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
      simpa using t.continuousWithinAt (s := Ioi 0) |>.tendsto
  unfold F
  simpa using! (tendsto_const_nhds (x := D)).add (t.const_mul (2/π))

lemma BM4.noAtom (h : BM4 μ D) (hd : 0 ≤ D) : D = 0 := by
  obtain ⟨_,C,_,_,h'⟩ := h
  have t : Tendsto (fun r => C*r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
      Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).const_mul C
  refine le_antisymm (ge_of_tendsto t ?_) hd
  filter_upwards [h', self_mem_nhdsWithin] with r hu hr
  exact (D_le μ D hr).trans ((div_le_iff₀ hr).mp hu.2)

lemma bm4_iff_J : BM4 μ 0 ↔ Pinched (J μ) := by
  have hp := Real.pi_pos
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    refine ⟨a/(2/π),b/(2/π),by positivity,by positivity,?_⟩
    filter_upwards [h, self_mem_nhdsWithin] with r h' hr
    simp only [slope_eq μ (show 0 < r from hr)] at h'
    rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity), mul_comm]
    exact h'
  · rintro ⟨a,b,ha,hb,h⟩
    refine ⟨2/π*a,2/π*b,by positivity,by positivity,?_⟩
    filter_upwards [h, self_mem_nhdsWithin] with r h' hr
    rw [slope_eq μ hr]
    exact ⟨mul_le_mul_of_nonneg_left h'.1 (by positivity),
      mul_le_mul_of_nonneg_left h'.2 (by positivity)⟩

theorem bands_iff (h : Optical μ) (hd : 0 ≤ D) :
    BM4 μ D ↔ D = 0 ∧ Pinched (fun r => mass μ r / r) := by
  constructor
  · intro hb
    obtain rfl := hb.noAtom hd
    exact ⟨rfl, (pinch_J_iff h).mp (bm4_iff_J.mp hb)⟩
  · rintro ⟨rfl,hb⟩
    exact bm4_iff_J.mpr ((pinch_J_iff h).mpr hb)

lemma slope_limit_iff :
    Tendsto (fun r => F μ 0 r / r) (𝓝[>] 0) (𝓝 σ) ↔
    Tendsto (J μ) (𝓝[>] 0) (𝓝 (σ*(π/2))) := by
  constructor
  · intro h
    refine (h.mul_const (π/2)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [slope_eq μ hr]
    field_simp
  · intro h
    have H := h.const_mul (2/π)
    rw [show 2/π * (σ*(π/2)) = σ by field_simp] at H
    exact H.congr' (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (slope_eq μ hr).symm)

end Pinch
