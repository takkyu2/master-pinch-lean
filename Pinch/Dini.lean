module

public import Pinch.Log

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {μ : Measure ℝ} {r s t l u : ℝ} {e : ℝ → ℝ}

lemma half_slope (ho : Optical μ) (hr : 0 < r) :
    F μ 0 r / r / 2 * log 2 ≤ T μ r - T μ (2*r) := by
  have he (x : ℝ) (hx : x ∈ Ioc r (2*r)) :
      F μ 0 r/r/2 ≤ F μ 0 x/x ∧ F μ 0 x/x ≤ 2*(F μ 0 r/r) := by
    have hx' := hr.trans hx.1
    have hl : J μ r ≤ 2 * J μ x := by
      rw [J,J,← integral_const_mul]
      refine integral_mono_ae (ho.int_kernel hr) ((ho.int_kernel hx').const_mul _) ?_
      filter_upwards with E
      rw [kernel,kernel,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hx.2 (mul_pos hr hx').le,
        mul_le_mul_of_nonneg_right (show r ≤ 2*x by linarith [hx.1]) (sq_nonneg E)]
    have hu : J μ x ≤ 2 * J μ r := by
      rw [J,J,← integral_const_mul]
      refine integral_mono_ae (ho.int_kernel hx') ((ho.int_kernel hr).const_mul _) ?_
      filter_upwards with E
      unfold kernel
      exact (div_le_div_of_nonneg_left hx'.le (by positivity) (by gcongr; exact hx.1.le)).trans
        ((div_le_div_of_nonneg_right hx.2 (by positivity)).trans_eq (mul_div_assoc _ _ _))
    rw [slope_eq μ hr,slope_eq μ hx']
    constructor <;> linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2/π),
      mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2/π)]
  simpa [log_mul (by norm_num : (2:ℝ) ≠ 0) hr.ne'] using
    (T_log ho hr (by linarith : r ≤ 2*r) he).1

lemma T_remainder (ho : Optical μ) (hr : 0 < r) (hrs : r ≤ t) (hts : t ≤ s)
    (hi : IntegrableOn e (Ioc 0 s))
    (h : ∀ x ∈ Ioc (0:ℝ) s, l/x - e x ≤ F μ 0 x/x^2 ∧ F μ 0 x/x^2 ≤ u/x + e x) :
    let M := ∫ x in Ioc 0 s, |e x|
    l * (log t - log r) - M ≤ T μ r - T μ t ∧ T μ r - T μ t ≤ u * (log t - log r) + M := by
  have hz : (0:ℝ) ∉ uIcc r t := by simp [uIcc_of_le hrs, not_le.mpr hr]
  have hc (c : ℝ) : IntegrableOn (fun x => c * (1/x)) (Ioc r t) volume := by
    have h' : ContinuousOn (fun x : ℝ => 1/x) (Icc r t) :=
      continuousOn_const.div continuousOn_id (fun _ hx => (hr.trans_le hx.1).ne')
    exact (h'.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _
  have hf := (T_int ho hr).mono_set (show Ioc r t ⊆ Ioi r from Ioc_subset_Ioi_self)
  have hsub : Ioc r t ⊆ Ioc 0 s := Ioc_subset_Ioc hr.le hts
  have he := (hi.mono_set hsub).abs
  have hm := setIntegral_mono_set hi.abs (ae_of_all _ fun x => abs_nonneg _) (ae_of_all _ hsub)
  dsimp only
  rw [T,T,intervalIntegral.integral_Ioi_sub_Ioi (T_int ho hr) hrs,
    ← log_div (hr.trans_le hrs).ne' hr.ne',← integral_one_div hz,
    intervalIntegral.integral_of_le hrs,intervalIntegral.integral_of_le hrs,
    ← integral_const_mul,← integral_const_mul]
  constructor
  · refine le_trans (sub_le_sub_left hm _) ?_
    rw [← integral_sub (hc l) he]
    refine setIntegral_mono_on ((hc l).sub he) hf measurableSet_Ioc (fun x hx => ?_)
    simp only [mul_one_div]
    exact (sub_le_sub_left (le_abs_self _) _).trans (h x (hsub hx)).1
  · refine le_trans ?_ (add_le_add le_rfl hm)
    rw [← integral_add (hc u) he]
    refine setIntegral_mono_on hf ((hc u).add he) measurableSet_Ioc fun x hx => ?_
    simp only [mul_one_div]
    exact (h x (hsub hx)).2.trans (add_le_add le_rfl (le_abs_self _))

theorem integrable_bound {μ : Measure ℝ} {s l u : ℝ} {e : ℝ → ℝ}
    (ho : Optical μ) (hs : 0 < s) (hi : IntegrableOn e (Ioc 0 s))
    (h : ∀ x ∈ Ioc (0:ℝ) s, l/x - e x ≤ F μ 0 x/x^2 ∧ F μ 0 x/x^2 ≤ u/x + e x) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      2*l/π * log t - C ≤ W μ 0 t ∧ W μ 0 t ≤ 2*u/π * log t + C := by
  let M := ∫ x in Ioc 0 s, |e x|
  let U := 2*(u * log 2 + M)/log 2
  let A := 2/π*(l*log s + T μ s - M) - 2*U
  let B := 2/π*(u*log s + T μ s + M) + 2*U
  let K := |2*l/π| * |log (s/2)⁻¹| + |2*u/π| * |log (s/2)⁻¹| + |W μ 0 (s/2)⁻¹|
  let C := |A| + |B| + K + 1
  have hK : 0 ≤ K := by unfold K; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,fun t ht => ?_⟩
  have ht' : 0 < t := by linarith
  rcases le_total (s/2)⁻¹ t with hst | hst
  · have hr := inv_pos.mpr ht'
    have hrs := (inv_le_comm₀ (by positivity : 0 < s/2) ht').mp hst
    have h₂ := (T_remainder ho hr (by linarith : t⁻¹ ≤ 2*t⁻¹) (by linarith) hi h).2
    rw [log_mul (by norm_num : (2:ℝ) ≠ 0) hr.ne', add_sub_cancel_right] at h₂
    have hf : F μ 0 t⁻¹/t⁻¹ ≤ U := by
      unfold U
      rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
      change T μ t⁻¹ - T μ (2*t⁻¹) ≤ u * log 2 + M at h₂
      linarith [half_slope ho hr]
    have h₁ := T_remainder ho hr (by linarith : t⁻¹ ≤ s) le_rfl hi h
    change l*(log s - log t⁻¹) - M ≤ T μ t⁻¹ - T μ s ∧
      T μ t⁻¹ - T μ s ≤ u*(log s - log t⁻¹)+M at h₁
    rw [log_inv] at h₁
    have h₃ := cutoff_error ho hr
    rw [inv_inv] at h₃
    have he := abs_le.mp (h₃.trans (mul_le_mul_of_nonneg_left hf (by norm_num)))
    have hl : 2*l/π*log t + A ≤ W μ 0 t := by
      unfold A
      linear_combination mul_le_mul_of_nonneg_left h₁.1 (by positivity : 0 ≤ 2/π) + he.1
    have hu : W μ 0 t ≤ 2*u/π*log t + B := by
      unfold B
      linear_combination mul_le_mul_of_nonneg_left h₁.2 (by positivity : 0 ≤ 2/π) + he.2
    unfold C
    constructor <;> linarith [neg_le_abs A,le_abs_self B,abs_nonneg A,abs_nonneg B]
  have h₁ : |log t| ≤ |log (s/2)⁻¹| := by
    rw [abs_of_nonneg (log_nonneg (by linarith : 1 ≤ t))]
    exact (Real.log_le_log ht' hst).trans (le_abs_self _)
  have h₂ (a : ℝ) : |a*log t| ≤ |a| * |log (s/2)⁻¹| := by
    rw [abs_mul]; gcongr
  have h₃ := W_nonneg ho ht'.le
  have h₄ := (W_mono ho ht'.le hst).trans (le_abs_self _)
  unfold C K
  have hl := (abs_le.mp (h₂ (2*l/π))).2
  have hu := (abs_le.mp (h₂ (2*u/π))).1
  have hp (x : ℝ) : 0 ≤ |2*x/π| * |log (s/2)⁻¹| := by positivity
  constructor <;> linarith [abs_nonneg A, abs_nonneg B, hp l, hp u]

end Pinch
