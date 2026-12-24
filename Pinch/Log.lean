module

public import Pinch.Cutoff

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {μ : Measure ℝ} {r s t l u σ : ℝ}

lemma W_nonneg (ho : Optical μ) (ht : 0 ≤ t) : 0 ≤ W μ 0 t := by
  rw [W,zero_mul,zero_add]
  exact mul_nonneg (by positivity)
    (integral_nonneg_of_ae (ho.1.mono fun _ he => w_nonneg ht he))

lemma W_mono (ho : Optical μ) (ht : 0 ≤ t) (hs : t ≤ s) : W μ 0 t ≤ W μ 0 s := by
  unfold W
  simp only [zero_mul,zero_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine integral_mono_ae (ho.int_w ht) (ho.int_w (ht.trans hs)) ?_
  filter_upwards [ho.1] with E he
  gcongr

lemma T_log (ho : Optical μ) (hr : 0 < r) (hrs : r ≤ s)
    (h : ∀ x ∈ Ioc r s, l ≤ F μ 0 x / x ∧ F μ 0 x / x ≤ u) :
    l * (log s - log r) ≤ T μ r - T μ s ∧ T μ r - T μ s ≤ u * (log s - log r) := by
  have hz : (0:ℝ) ∉ uIcc r s := by simp [uIcc_of_le hrs, not_le.mpr hr]
  have hi (c : ℝ) : IntegrableOn (fun x => c * (1/x)) (Ioc r s) volume := by
    have h' : ContinuousOn (fun x : ℝ => 1/x) (Icc r s) :=
      continuousOn_const.div continuousOn_id (fun _ hx => (hr.trans_le hx.1).ne')
    exact (h'.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _
  have hf := (T_int ho hr).mono_set (show Ioc r s ⊆ Ioi r from Ioc_subset_Ioi_self)
  rw [T,T, intervalIntegral.integral_Ioi_sub_Ioi (T_int ho hr) hrs,
    ← log_div (hr.trans_le hrs).ne' hr.ne', ← integral_one_div hz,
    intervalIntegral.integral_of_le hrs,intervalIntegral.integral_of_le hrs,
    ← integral_const_mul, ← integral_const_mul]
  constructor
  · apply setIntegral_mono_on (hi _) hf measurableSet_Ioc
    intro x hx
    have hx' := hr.trans hx.1
    rw [mul_one_div, sq, ← div_div]
    exact div_le_div_of_nonneg_right (h _ hx).1 hx'.le
  · apply setIntegral_mono_on hf (hi _) measurableSet_Ioc
    intro x hx
    have hx' := hr.trans hx.1
    rw [mul_one_div, sq, ← div_div]
    exact div_le_div_of_nonneg_right (h _ hx).2 hx'.le

lemma log_comparison (ho : Optical μ) (hs : 0 < s)
    (h : ∀ x ∈ Ioc (0:ℝ) s, l ≤ F μ 0 x / x ∧ F μ 0 x / x ≤ u)
    (ht : 0 < t) (hst : s⁻¹ ≤ t) :
    2*l/π * log t + (2/π*(l*log s + T μ s) - 2*u) ≤ W μ 0 t ∧
    W μ 0 t ≤ 2*u/π * log t + (2/π*(u*log s + T μ s) + 2*u) := by
  have hr := inv_pos.mpr ht
  have hrs := (inv_le_comm₀ hs ht).mp hst
  obtain ⟨h₁,h₂⟩ := T_log (l := l) (u := u) ho hr hrs
    (fun x hx => h x ⟨hr.trans hx.1,hx.2⟩)
  rw [log_inv] at h₁ h₂
  have h₃ := cutoff_error ho hr
  rw [inv_inv] at h₃
  have herr := abs_le.mp (h₃.trans (mul_le_mul_of_nonneg_left
    (h _ ⟨hr,hrs⟩).2 (by norm_num)))
  have h₄ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2/π)
  have h₅ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2/π)
  constructor
  · linear_combination h₄ + herr.1
  · linear_combination h₅ + herr.2

/-- Logarithmic bounds with exact endpoint coefficients and bounded remainder under uniform
infrared bounds on a punctured neighborhood of zero. -/
theorem log_uniform (ho : Optical μ)
    (h : ∀ᶠ r in 𝓝[>] 0, l ≤ F μ 0 r / r ∧ F μ 0 r / r ≤ u) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      2*l/π * log t - C ≤ W μ 0 t ∧ W μ 0 t ≤ 2*u/π * log t + C := by
  obtain ⟨δ,hδ,hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  change 0 < δ at hδ
  let s := δ/2
  have hs : 0 < s := by unfold s; positivity
  have h' : ∀ x ∈ Ioc (0:ℝ) s, l ≤ F μ 0 x / x ∧ F μ 0 x / x ≤ u :=
    fun _ hx => hδ' (mem_Ioo.mpr ⟨hx.1,lt_of_le_of_lt hx.2 (by unfold s; linarith)⟩)
  let A := 2/π * (l*log s + T μ s) - 2*u
  let B := 2/π * (u*log s + T μ s) + 2*u
  let K := |2*l/π| * |log s⁻¹| + |2*u/π| * |log s⁻¹| + |W μ 0 s⁻¹|
  let C := |A| + |B| + K + 1
  have hK : 0 ≤ K := by unfold K; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,fun t ht => ?_⟩
  have ht' : 0 < t := by linarith
  rcases le_total s⁻¹ t with hst | hst
  · have hab := log_comparison ho hs h' ht' hst
    change 2*l/π * log t + A ≤ W μ 0 t ∧ W μ 0 t ≤ 2*u/π * log t + B at hab
    unfold C
    constructor <;> linarith [neg_le_abs A,le_abs_self B,abs_nonneg A,abs_nonneg B]
  have h₁ : |log t| ≤ |log s⁻¹| := by
    rw [abs_of_nonneg (log_nonneg (by linarith : 1 ≤ t))]
    exact (Real.log_le_log ht' hst).trans (le_abs_self _)
  have h₂ (a : ℝ) : |a*log t| ≤ |a| * |log s⁻¹| := by
    rw [abs_mul]; gcongr
  have h₃ := W_nonneg ho ht'.le
  have h₄ := (W_mono ho ht'.le hst).trans (le_abs_self _)
  unfold C K
  have hl := (abs_le.mp (h₂ (2*l/π))).2
  have hu := (abs_le.mp (h₂ (2*u/π))).1
  have hp (x : ℝ) : 0 ≤ |2*x/π| * |log s⁻¹| := by positivity
  constructor <;> linarith [abs_nonneg A, abs_nonneg B, hp l, hp u]

theorem log_envelope (ho : Optical μ) (h : Envelope μ l u) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      2*(l-ε)/π * log t - C ≤ W μ 0 t ∧ W μ 0 t ≤ 2*(u+ε)/π * log t + C :=
  fun ε hε => log_uniform ho (h ε hε)

theorem log_coefficients (ho : Optical μ) (h : Envelope μ l u) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
      2*l/π - ε < W μ 0 t / log t ∧ W μ 0 t / log t < 2*u/π + ε := by
  intro ε he
  obtain ⟨C,hc,H⟩ := log_envelope ho h (ε*π/4) (by positivity)
  filter_upwards [eventually_ge_atTop 2, tendsto_log_atTop.eventually (eventually_gt_atTop (2*C/ε))]
    with t ht ht'
  have hl := log_pos (show 1 < t by linarith)
  have hc' := (div_lt_iff₀ he).mp ht'
  have hh := H t ht
  rw [show 2*(l-ε*π/4)/π = 2*l/π-ε/2 by field_simp; ring,
    show 2*(u+ε*π/4)/π = 2*u/π+ε/2 by field_simp; ring] at hh
  rw [lt_div_iff₀ hl, div_lt_iff₀ hl]
  constructor <;> linarith

theorem log_limit (ho : Optical μ)
    (hs : Tendsto (fun r => F μ 0 r / r) (𝓝[>] 0) (𝓝 σ)) :
    Tendsto (fun t => W μ 0 t / log t) atTop (𝓝 (2*σ/π)) := by
  have H : Envelope μ σ σ := by
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp hs ε he] with x hx
    rw [Real.dist_eq,abs_lt] at hx
    constructor <;> linarith
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  filter_upwards [log_coefficients ho H ε he] with t ht
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma BM4.limits {D : ℝ} (h : BM4 μ D) :
    0 < liminf (fun r => F μ D r / r) (𝓝[>] 0) ∧
    liminf (fun r => F μ D r / r) (𝓝[>] 0) ≤ limsup (fun r => F μ D r / r) (𝓝[>] 0) ∧
    IsBoundedUnder (· ≤ ·) (𝓝[>] (0:ℝ)) (fun r => F μ D r / r) ∧
    IsBoundedUnder (· ≥ ·) (𝓝[>] (0:ℝ)) (fun r => F μ D r / r) := by
  obtain ⟨a,b,ha,_,H⟩ := h
  have hl : ∀ᶠ r in 𝓝[>] 0, a ≤ F μ D r / r := H.mono fun _ hh => hh.1
  have hu : ∀ᶠ r in 𝓝[>] 0, F μ D r / r ≤ b := H.mono fun _ hh => hh.2
  have hb := isBoundedUnder_of_eventually_le hu
  have hc := isBoundedUnder_of_eventually_ge hl
  exact ⟨ha.trans_le (le_liminf_of_le hb.isCoboundedUnder_ge hl),
    liminf_le_limsup hb hc,hb,hc⟩

lemma BM4.envelope (h : BM4 μ 0) :
    Envelope μ (liminf (fun r => F μ 0 r / r) (𝓝[>] 0))
      (limsup (fun r => F μ 0 r / r) (𝓝[>] 0)) := by
  obtain ⟨_,_,hb,hc⟩ := h.limits
  intro ε he
  filter_upwards [eventually_lt_of_lt_liminf (sub_lt_self _ he) hc,
    eventually_lt_of_limsup_lt (lt_add_of_pos_right _ he) hb] with r hl hu
  exact ⟨hl.le,hu.le⟩

theorem log_liminf_limsup (ho : Optical μ) (h : BM4 μ 0) :
    2 * liminf (fun r => F μ 0 r / r) (𝓝[>] 0) / π ≤
      liminf (fun t => W μ 0 t / log t) atTop ∧
    liminf (fun t => W μ 0 t / log t) atTop ≤ limsup (fun t => W μ 0 t / log t) atTop ∧
    limsup (fun t => W μ 0 t / log t) atTop ≤
      2 * limsup (fun r => F μ 0 r / r) (𝓝[>] 0) / π := by
  have H := log_coefficients ho h.envelope
  have hb := isBoundedUnder_of_eventually_le ((H 1 one_pos).mono fun t ht => ht.2.le)
  have hc := isBoundedUnder_of_eventually_ge ((H 1 one_pos).mono fun t ht => ht.1.le)
  refine ⟨le_of_forall_sub_le fun ε he => ?_, liminf_le_limsup hb hc,
    le_of_forall_pos_le_add fun ε he => ?_⟩
  · exact le_liminf_of_le hb.isCoboundedUnder_ge ((H ε he).mono fun t ht => ht.1.le)
  · exact limsup_le_of_le hc.isCoboundedUnder_le ((H ε he).mono fun t ht => ht.2.le)

end Pinch
