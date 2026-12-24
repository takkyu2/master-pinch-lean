module

public import Pinch.Log
public import Pinch.UV

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

/-!
This module constructs a finite positive optical density with a prescribed
log-log pulse correction, showing that sharp endpoint constants with a
bounded additive remainder do not follow from a Matsubara slope limit alone.
-/

variable {μ : Measure ℝ} {a x r E : ℝ}

lemma edge_pos : 0 < edge := Real.exp_pos _
lemma edge_log : log edge = -2 := log_exp _

lemma slow_bounds (ha : |a| ≤ 1) (hx : x ∈ Ioc 0 edge) :
    0 ≤ slow a x ∧ slow a x ≤ 2 := by
  have h := log_le_log hx.1 hx.2
  rw [edge_log] at h
  have h' : 0 < -log x := by linarith
  obtain ⟨hl,hu⟩ := abs_le.mp ha
  have h₁ : -1 ≤ a / (-log x) := (le_div_iff₀ h').mpr (by linarith)
  have h₂ : a / (-log x) ≤ 1 := (div_le_iff₀ h').mpr (by linarith)
  unfold slow
  constructor <;> linarith

lemma slow_meas (a : ℝ) : Measurable (slow a) := by unfold slow; fun_prop

lemma slow_finite (ha : |a| ≤ 1) : IsFiniteMeasure (exampleWeight a) := by
  constructor
  unfold exampleWeight
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine lt_of_le_of_lt (b := ∫⁻ _ in Ioc (0:ℝ) edge, (ENNReal.ofReal 2))
    (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact ENNReal.ofReal_le_ofReal (slow_bounds ha hx).2
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioc_lt_top

lemma slow_optical (ha : |a| ≤ 1) : Optical (exampleWeight a) := by
  have := slow_finite ha
  apply optical_of_finite
  exact (withDensity_absolutelyContinuous _ _).ae_le
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx => hx.1)

lemma example_integral (ha : |a| ≤ 1) (f : ℝ → ℝ) :
    (∫ E, f E ∂exampleWeight a) = ∫ E in Ioc (0:ℝ) edge, slow a E * f E := by
  unfold exampleWeight
  rw [integral_withDensity_eq_integral_toReal_smul
    (slow_meas a).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  dsimp only
  rw [ENNReal.toReal_ofReal (slow_bounds ha hx).1,smul_eq_mul]

lemma slow_mass (ha : |a| ≤ 1) (hr : r ≤ edge) :
    mass (exampleWeight a) r = ∫ E in Ioc 0 r, slow a E := by
  rw [mass_eq,example_integral ha]
  simp_rw [← Set.indicator_mul_right (Ioc 0 r) (slow a), mul_one]
  rw [integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hr)]

lemma mean_mass {f : ℝ → ℝ} {σ : ℝ} (ha : 0 < a)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioc 0 a)))
    (ht : Tendsto f (𝓝[>] 0) (𝓝 σ))
    (heq : ∀ r, 0 < r → r ≤ a → mass μ r = ∫ E in Ioc 0 r, f E) :
    Tendsto (fun r => mass μ r / r) (𝓝[>] 0) (𝓝 σ) := by
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  obtain ⟨d,hd,hd'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (Metric.tendsto_nhds.mp ht (ε/2) (by positivity))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)] with r hr hr' hr''
  change 0 < r at hr
  change r < d at hr'
  change r < a at hr''
  have hI : IsFiniteMeasure (volume.restrict (Ioc 0 r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hu : ∀ᵐ E ∂volume.restrict (Ioc 0 r), ‖f E - σ‖ ≤ ε/2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with E hE
    have hh : dist (f E) σ < ε/2 := hd' (mem_Ioo.mpr ⟨hE.1,hE.2.trans_lt hr'⟩)
    rw [dist_eq_norm] at hh
    exact hh.le
  have hf : IntegrableOn f (Ioc 0 r) volume := by
    refine Integrable.of_bound (hm.mono_measure (Measure.restrict_mono_set _
      (Ioc_subset_Ioc_right hr''.le))) (ε/2 + ‖σ‖) ?_
    filter_upwards [hu] with E hE
    exact le_trans (norm_le_norm_sub_add (f E) σ) (add_le_add_left hE _)
  have hb : ‖∫ E in Ioc 0 r, f E - σ‖ ≤ ε/2 * (volume.restrict (Ioc 0 r)).real univ :=
    norm_integral_le_of_norm_le_const hu
  rw [integral_sub hf (integrable_const _),integral_const,smul_eq_mul,
    measureReal_restrict_apply MeasurableSet.univ, univ_inter, Real.volume_real_Ioc,sub_zero,
    max_eq_left hr.le,Real.norm_eq_abs] at hb
  rw [heq r hr hr''.le, Real.dist_eq,div_sub' hr.ne',abs_div,abs_of_pos hr,div_lt_iff₀ hr]
  exact hb.trans_lt (by nlinarith)

/-- A pointwise right limit of the full infrared optical density implies convergence of the Matsubara slope. -/
theorem full_density {μ : Measure ℝ} {f : ℝ → ℝ} {a σ : ℝ} (ho : Optical μ)
    (ha : 0 < a) (hm : AEStronglyMeasurable f (volume.restrict (Ioc 0 a)))
    (hn : ∀ᵐ E ∂volume.restrict (Ioc 0 a), 0 ≤ f E)
    (hd : μ.restrict (Ioc 0 a) =
      (volume.restrict (Ioc 0 a)).withDensity (fun E => ENNReal.ofReal (f E)))
    (ht : Tendsto f (𝓝[>] 0) (𝓝 σ)) :
    Tendsto (fun r => F μ 0 r / r) (𝓝[>] 0) (𝓝 σ) := by
  apply slope_limit_iff.mpr
  apply abelian ho
  refine mean_mass ha hm ht fun r _ hr => ?_
  have hs : Ioc 0 r ⊆ Ioc 0 a := Ioc_subset_Ioc_right hr
  have hμ := congrArg (fun ν : Measure ℝ => ν (Ioc 0 r)) hd
  rw [Measure.restrict_apply measurableSet_Ioc,inter_eq_self_of_subset_left hs,
    withDensity_apply _ measurableSet_Ioc,Measure.restrict_restrict_of_subset hs] at hμ
  have hle := Measure.restrict_mono_set volume hs
  rw [mass,measureReal_def,hμ,integral_eq_lintegral_of_nonneg_ae (ae_mono hle hn)
    (hm.mono_measure hle)]

lemma slow_cum (ha : |a| ≤ 1) :
    Tendsto (fun r => mass (exampleWeight a) r / r) (𝓝[>] 0) (𝓝 1) := by
  have ht : Tendsto (slow a) (𝓝[>] 0) (𝓝 1) := by
    have hl := tendsto_inv_atTop_zero.comp (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
    unfold slow
    simpa [div_eq_mul_inv,Function.comp_def] using!
      (hl.const_mul a).const_add (1:ℝ)
  exact mean_mass edge_pos (slow_meas _).aestronglyMeasurable ht fun _ _ => slow_mass ha

lemma slow_slope (ha : |a| ≤ 1) :
    Tendsto (fun r => F (exampleWeight a) 0 r / r) (𝓝[>] 0) (𝓝 1) :=
  slope_limit_iff.mpr (abelian (slow_optical ha) (slow_cum ha))

def hard (r : ℝ) := (Ioi r).indicator (fun E : ℝ => 1/E)

lemma hard_error (hr : 0 < r) (he : 0 < E) :
    |w r⁻¹ E - hard r E| ≤ 2*kernel r E := by
  unfold hard kernel
  rcases le_or_gt E r with h|h
  · rw [indicator_of_notMem (not_lt.mpr h : E ∉ Ioi r),sub_zero,
      abs_of_nonneg (w_nonneg (by positivity) he)]
    refine (w_le (by positivity : 0 ≤ r⁻¹) he).trans ?_
    rw [← one_div,← mul_div_assoc,div_le_div_iff₀ hr (by positivity)]
    nlinarith
  · rw [indicator_of_mem (show E ∈ Ioi r from h),abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (w_le_invE he))]
    have hb : r/E/E ≤ 2 * (r/(E^2+r^2)) := by
      rw [← mul_div_assoc,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (show r^2 ≤ E^2 by nlinarith) hr.le]
    refine le_trans ?_ hb
    unfold w
    rw [← sub_div,sub_sub_cancel,exp_neg,inv_mul_eq_div]
    apply div_le_div_of_nonneg_right _ he.le
    rw [← inv_div E r]
    apply inv_anti₀ (by positivity)
    linarith [Real.add_one_le_exp (E/r)]

lemma hard_cutoff (ho : Optical μ) (hr : 0 < r) :
    |W μ 0 r⁻¹ - 2/π * ∫ E, hard r E ∂μ| ≤ 2*(F μ 0 r / r) := by
  have hi : Integrable (hard r) μ := by
    refine ho.int_of_bounds (A := 1/r) (by
      unfold hard
      exact (show Measurable (fun E : ℝ => 1 / E) by fun_prop).aestronglyMeasurable.indicator
        measurableSet_Ioi) (by positivity) ?_
    intro E he
    unfold hard
    rcases le_or_gt E r with h|h
    · rw [indicator_of_notMem (not_lt.mpr h : E ∉ Ioi r)]
      exact ⟨le_rfl,by positivity,by positivity⟩
    rw [indicator_of_mem (show E ∈ Ioi r from h)]
    exact ⟨by positivity,one_div_le_one_div_of_le hr h.le,le_rfl⟩
  change |0*r⁻¹ + 2/π * (∫ E, w r⁻¹ E ∂μ) - 2/π * ∫ E, hard r E ∂μ| ≤ _
  rw [zero_mul, zero_add, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2/π),
    slope_eq μ hr, mul_left_comm 2 (2/π)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hw := ho.int_w (inv_nonneg.mpr hr.le)
  rw [← integral_sub hw hi,J,← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae (hw.sub hi).abs
    ((ho.int_kernel hr).const_mul 2) (ho.1.mono fun _ he => hard_error hr he))

lemma slow_primitive (a : ℝ) (hx : x ∈ Ioc 0 edge) :
    HasDerivAt (fun t => log t - a * log (-log t)) (slow a x * (1/x)) x := by
  have h := log_le_log hx.1 hx.2
  rw [edge_log] at h
  have ht := Real.hasDerivAt_log hx.1.ne'
  have hn : (-log x) ≠ 0 := by linarith
  convert ht.sub (((ht.neg).log hn).const_mul a) using 1
  unfold slow
  simp only [Pi.neg_apply,one_div]
  ring

lemma slow_hard (ha : |a| ≤ 1) (hr : 0 < r) (hr' : r ≤ edge) :
    (∫ E, hard r E ∂exampleWeight a) =
      (-2-a*log 2) - (log r-a*log (-log r)) := by
  rw [example_integral ha]
  unfold hard
  simp_rw [← Set.indicator_mul_right (Ioi r) (slow a)]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_comm,Ioc_inter_Ioi,max_eq_right hr.le, ← intervalIntegral.integral_of_le hr']
  have hc : ContinuousOn (fun x => slow a x * (1/x)) (uIcc r edge) := by
    rw [uIcc_of_le hr']
    have hx : ∀ x ∈ Icc r edge, 0 < x := fun _ h => hr.trans_le h.1
    have hl : ∀ x ∈ Icc r edge, -log x ≠ 0 := by
      intro x h
      have h' := log_le_log (hx x h) h.2
      rw [edge_log] at h'
      linarith
    unfold slow
    fun_prop (disch := intros; first | apply hl _ (by assumption) | exact (hx _ (by assumption)).ne')
  have hd : ∀ x ∈ uIcc r edge, x ∈ Ioc 0 edge := by
    rw [uIcc_of_le hr']
    exact fun _ h => ⟨hr.trans_le h.1,h.2⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x h => slow_primitive a (hd x h)) hc.intervalIntegrable, edge_log,neg_neg]

lemma slow_remainder (ha : |a| ≤ 1) :
    ∃ C : ℝ, ∀ᶠ t in atTop,
      |W (exampleWeight a) 0 t - 2/π * (log t+a*log (log t))| ≤ C := by
  have hh := slow_slope ha
  let K := 2/π * (-2-a*log 2)
  refine ⟨4+|K|,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),
    tendsto_inv_atTop_nhdsGT_zero.eventually (hh.eventually_lt_const (by norm_num : (1:ℝ) < 2)),
    tendsto_inv_atTop_zero.eventually_lt_const edge_pos] with t ht hs he
  have h := hard_cutoff (slow_optical ha) (inv_pos.mpr ht)
  rw [inv_inv, slow_hard ha (inv_pos.mpr ht) he.le,log_inv,neg_neg] at h
  have h' : |W (exampleWeight a) 0 t - 2/π * (log t+a*log (log t)) - K| ≤ 4 := by
    unfold K
    rw [show W (exampleWeight a) 0 t - 2/π * (log t+a*log (log t)) -
      2/π * (-2-a*log 2) = W (exampleWeight a) 0 t -
      2/π * ((-2-a*log 2) - (-log t-a*log (log t))) by ring]
    exact h.trans (by linarith)
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp h').1,(abs_le.mp h').2,le_abs_self K,neg_le_abs K]

theorem endpoint_failure (ha : |a| = 1) :
    Tendsto (fun t => a * (W (exampleWeight a) 0 t - 2/π * log t)) atTop atTop := by
  obtain ⟨C,h⟩ := slow_remainder ha.le
  have h₂ : a^2 = 1 := by rw [← sq_abs,ha,one_pow]
  have ht := tendsto_log_atTop.comp tendsto_log_atTop
  refine tendsto_atTop.2 (fun b => ?_)
  filter_upwards [h,ht.eventually (eventually_ge_atTop ((b+C)/(2/π)))] with t hh hb
  have h' : b+C ≤ log (log t)*(2/π) := (div_le_iff₀ (by positivity)).mp hb
  have hu := neg_le_of_abs_le (show |a * (W (exampleWeight a) 0 t -
      2/π * (log t+a*log (log t)))| ≤ C by rw [abs_mul,ha,one_mul]; exact hh)
  have he : a * (W (exampleWeight a) 0 t - 2/π * (log t+a*log (log t))) =
      a * (W (exampleWeight a) 0 t - 2/π * log t) - log (log t)*(2/π) := by
    linear_combination -(2/π * log (log t)) * h₂
  rw [he] at hu
  linarith

end Pinch
