module

public import Pinch.Worldline
public import Pinch.Band

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

/-- Exponentially damped first-moment kernel u exp(-u) used to control lag covariances. -/
def gm (u : ℝ) := u * exp (-u)
def moment (μ : Measure ℝ) (r : ℝ) := (∫ E, gm (E/r) ∂μ) / r

variable {μ : Measure ℝ} {σ r Δ E : ℝ}

lemma gm_vol : (∫ u in Ioi (0:ℝ), gm u) = 1 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show (0:ℝ) < 2 by norm_num) (show (0:ℝ) < 1 from one_pos)
  norm_num [gm,Gamma_two] at h
  exact h

lemma gm_limit : Tendsto (fun u => (1+u^2) * gm u) atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero 3)
  rw [zero_add] at h
  exact h.congr' (.of_forall fun _ => by unfold gm; ring)

lemma gm_cont : Continuous gm := by unfold gm; fun_prop

lemma moment_int (ho : Optical μ) (hr : 0 < r) :
    Integrable (fun E => gm (E/r)/r) μ := by
  exact (A_int hr (ho.int_kernel hr) (continuous_lift gm_cont gm_limit)).congr
    (ho.1.mono fun _ he => lift_integrand gm hr he)

lemma moment_pos (ho : Optical μ) (hr : 0 < r) : 0 ≤ moment μ r := by
  unfold moment
  apply div_nonneg _ hr.le
  exact integral_nonneg_of_ae (ho.1.mono fun _ he => by unfold gm; positivity)

lemma moment_limit (ho : Optical μ)
    (h : Tendsto (fun r => F μ 0 r / r) (𝓝[>] 0) (𝓝 σ)) :
    Tendsto (moment μ) (𝓝[>] 0) (𝓝 σ) := by
  have hl := weak_limit ho (slope_limit_iff.mp h) gm_cont gm_limit
  rw [gm_vol,mul_one] at hl
  exact hl

lemma moment_upper (ho : Optical μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → moment μ r ≤ C * J μ r := by
  have hc := continuous_lift gm_cont gm_limit
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨|C|+1,by positivity,fun r hr => ?_⟩
  change (∫ E, gm (E/r) ∂μ) / r ≤ _
  rw [← A_lift ho.1 gm hr,J,← integral_const_mul]
  refine integral_mono_ae (A_int hr (ho.int_kernel hr) hc) ((ho.int_kernel hr).const_mul _) ?_
  filter_upwards with E
  rw [mul_comm (|C|+1)]
  have hb := hC _ (z_mem (E/r))
  apply mul_le_mul_of_nonneg_left _ (kernel_pos hr E).le
  rw [Real.norm_eq_abs] at hb
  exact (le_abs_self _).trans (hb.trans (by linarith [le_abs_self C]))

lemma moment_lower (ho : Optical μ) (hr : 0 < r) {b : ℝ} (hb : 1 < b) :
    exp (-b) * (mass μ (b*r) - mass μ r) / r ≤ moment μ r := by
  have hm : Integrable ((Ioc r (b*r)).indicator fun _ => (1:ℝ)) μ :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const ((measure_mono (Ioc_subset_Ioc_left hr.le)).trans_lt
        (lt_top_iff_ne_top.mpr (ho.finite _))).ne)
  have hd := band_diff ho zero_le_one hb hr
  rw [one_mul] at hd
  rw [← hd, ← integral_indicator_one measurableSet_Ioc, ← integral_const_mul, ← integral_div,
    moment,← integral_div]
  refine integral_mono_ae ((hm.const_mul _).div_const _) (moment_int ho hr) ?_
  filter_upwards [ho.1] with E he
  apply div_le_div_of_nonneg_right _ hr.le
  unfold gm
  by_cases h : E ∈ Ioc r (b*r)
  · rw [indicator_of_mem h,Pi.one_apply,mul_one]
    exact (exp_le_exp.mpr (neg_le_neg ((div_le_iff₀ hr).mpr h.2))).trans
      (le_mul_of_one_le_left (exp_pos _).le ((one_le_div hr).mpr h.1.le))
  rw [indicator_of_notMem h,mul_zero]
  positivity

lemma moment_pinch (ho : Optical μ) (hb : BM4 μ 0) : Pinched (moment μ) := by
  obtain ⟨c,C,hc,hC,H⟩ := (pinch_J_iff ho).mp (bm4_iff_J.mp hb)
  obtain ⟨_,U,_,hU,h⟩ := bm4_iff_J.mp hb
  obtain ⟨K,hK,hk⟩ := moment_upper ho
  let b := C/c + 1
  have h1 : 1 < b := lt_add_of_pos_left _ (by positivity)
  have h2 : c*b-C = c := by unfold b; field_simp; ring
  refine ⟨exp (-b)*c,K*U,by positivity,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin, H,h,(T_mul (zero_lt_one.trans h1)).eventually H]
    with r hr hr' hu hr''
  change 0 < r at hr
  refine ⟨le_trans ?_ (moment_lower ho hr h1), (hk r hr).trans
    (mul_le_mul_of_nonneg_left hu.2 hK.le)⟩
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [le_div_iff₀ hr]
  have h₁ := (le_div_iff₀ (mul_pos (zero_lt_one.trans h1) hr)).mp hr''.1
  have h₂ := (div_le_iff₀ hr).mp hr'.2
  linarith [congrArg (fun x : ℝ => x*r) h2]

end Pinch
