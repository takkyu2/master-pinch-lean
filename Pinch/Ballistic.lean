module

public import Pinch.HardScale
public import Pinch.MovingTest
public import Pinch.Log

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

/-!
At the scale r ≥ p, a pointwise comparison of the zero-momentum and
finite-momentum slopes need not be small, yet integrating the quadratic
change above r still costs only O(1). Weight below r remains uncontrolled
by this high-energy comparison.
-/

variable {s : ℝ → Measure ℝ} {μ m j : Measure ℝ} {K r E ν p B L δ σ : ℝ}

lemma majorize_inv_sq (hr : 0 < r) (hle : r ≤ ν) (hB : 0 ≤ B) :
    B/ν^2 ≤ (2*B/r)*kernel r ν := by
  have hν := hr.trans_le hle
  unfold kernel
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hle 2) hB]

lemma cutoff_difference (hm : Optical m) (ho : Optical μ)
    (hr : 0 < r) (hp : 0 < p) (hpr : p ≤ r)
    (hd : 0 < δ) (hB : 0 < B) (hl : 0 < L)
    (h₁ : ∀ ν, 0 < ν → |F m 0 ν - F μ 0 ν| ≤ B)
    (h₂ : ∀ ν ∈ Ioo (0:ℝ) δ, |F m 0 ν - F μ 0 ν| ≤ L*p^2/ν) :
    |T m r - T μ r| ≤ (2*L+2*B/δ)*(π/2) := by
  let g := fun ν => 2*L*kernel r ν + 2*B/δ*kernel δ ν
  have hg : Integrable g half := ((kernel_int_half hr).const_mul _).add
    ((kernel_int_half hd).const_mul _)
  have he : (∫ ν, g ν ∂half) = (2*L+2*B/δ)*(π/2) := by
    unfold g
    rw [integral_add ((kernel_int_half hr).const_mul _) ((kernel_int_half hd).const_mul _),
      integral_const_mul,integral_const_mul,add_mul]
    rw [show (∫ ν, kernel r ν ∂half) = _ from J_half hr,
      show (∫ ν, kernel δ ν ∂half) = _ from J_half hd]
  have hsub : Ioi r ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi hr.le
  rw [← he,T,T,← integral_sub (T_int hm hr) (T_int ho hr)]
  refine abs_integral_le_integral_abs.trans ?_
  have hg' : IntegrableOn g (Ioi r) volume := IntegrableOn.mono_set hg hsub
  refine le_trans ?_ (integral_mono_measure (Measure.restrict_mono hsub (le_refl volume))
    (Eventually.of_forall fun x => add_nonneg
      (mul_nonneg (by positivity) (kernel_pos hr x).le)
      (mul_nonneg (by positivity) (kernel_pos hd x).le)) hg)
  refine integral_mono_ae ((T_int hm hr).sub (T_int ho hr)).abs hg' ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ν hν
  have hν' := hr.trans hν
  simp only [g,← sub_div,abs_div,abs_of_nonneg (sq_nonneg ν)]
  rcases lt_or_ge ν δ with h|h
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (kernel_pos hd _).le)
    have hb : L*p^2/ν ≤ L*r := by
      rw [div_le_iff₀ hν',mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by rw [sq]; exact mul_le_mul hpr (hpr.trans hν.le) hp.le hr.le) hl.le
    refine (div_le_div_of_nonneg_right ((h₂ ν ⟨hν',h⟩).trans hb) (sq_nonneg _)).trans ?_
    simpa only [← mul_assoc,mul_div_cancel_right₀ _ hr.ne'] using
      majorize_inv_sq hr hν.le (mul_pos hl hr).le
  exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (kernel_pos hr _).le)
    ((div_le_div_of_nonneg_right (h₁ ν hν') (sq_nonneg _)).trans (majorize_inv_sq hd h hB.le))

lemma F_ceiling [IsFiniteMeasure μ] (h : Optical μ) (hv : 0 < ν) :
    F μ 0 ν ≤ 2/π * μ.real univ := by
  have hh : J μ ν ≤ μ.real univ * (1/ν) := by
    exact (integral_mono (h.int_kernel hv) (integrable_const (1/ν))
      (fun E => kernel_le_inv hv E)).trans_eq (by rw [integral_const,smul_eq_mul])
  rw [F_eq μ 0 hv,zero_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_mul_of_nonneg_right hh hv.le).trans_eq (by field_simp)

def highPart (r : ℝ) := (Ici r).indicator (fun E : ℝ => 1/E)

lemma high_est (hr : 0 < r) (he : 0 < E) :
    0 ≤ highPart r E ∧ highPart r E ≤ 1/r ∧ highPart r E ≤ 1/E := by
  by_cases h : E ∈ Ici r
  · rw [highPart,indicator_of_mem h]
    exact ⟨by positivity,one_div_le_one_div_of_le hr h,le_rfl⟩
  rw [highPart,indicator_of_notMem h]
  exact ⟨le_rfl,by positivity,by positivity⟩

lemma high_int (ho : Optical μ) (hr : 0 < r) : Integrable (highPart r) μ :=
  ho.int_of_bounds (A:=1/r) (by
    unfold highPart
    exact (Measurable.indicator (by fun_prop) measurableSet_Ici).aestronglyMeasurable)
    (by positivity) (fun _ he => high_est hr he)

lemma high_error (hr : 0 < r) (he : 0 < E) :
    |highPart r E - R r E| ≤ 2 * kernel r E := by
  obtain ⟨h₀,h₁,h₂⟩ := R_bounds hr he
  unfold kernel
  rcases lt_or_ge E r with h|h
  · rw [highPart,indicator_of_notMem (notMem_Ici.mpr h),zero_sub,abs_neg,abs_of_nonneg h₀]
    apply h₁.trans
    rw [← mul_div_assoc,div_le_div_iff₀ hr (by positivity)]
    nlinarith
  rw [highPart,indicator_of_mem (mem_Ici.mpr h),abs_of_nonneg (sub_nonneg.mpr h₂)]
  have hb : r/E/E ≤ 2 * (r/(E^2+r^2)) := by
    rw [← mul_div_assoc,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show r^2 ≤ E^2 by nlinarith) hr.le]
  refine le_trans ?_ hb
  unfold R
  rw [← sub_div, ← arctan_tail hr he, mul_sub, show 2/π * (π/2) = 1 by field_simp,
    sub_sub_cancel]
  have ha := arctan_nonneg.mpr (div_pos hr he).le
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left ha two_pi_le_one).trans
    (arctan_le_self (by positivity))) he.le

lemma high_integral (hm : Inelastic m) (hp : 0 < p) (hr : 0 < r) :
    (∫ E, highPart r E ∂atMomentum m p) = π * (m.real (Ici r)/p^2) := by
  rw [hm.convert hp,← integral_indicator_one measurableSet_Ici,← integral_div,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with E
  by_cases h : E ∈ Ici r
  · have he := hr.trans_le (mem_Ici.mp h)
    rw [highPart,indicator_of_mem h,indicator_of_mem h,Pi.one_apply]
    field_simp
  rw [highPart,indicator_of_notMem h,indicator_of_notMem h]
  simp

lemma high_compare (hm : Inelastic m) (hp : 0 < p) (hr : 0 < r) :
    |m.real (Ici r)/p^2 - T (atMomentum m p) r/π| ≤ ward m p r/r := by
  have ho := (hm.optics hp).1
  have h : |π*(m.real (Ici r)/p^2) - T (atMomentum m p) r| ≤ 2*J (atMomentum m p) r := by
    rw [← high_integral hm hp hr,T_eq ho hr,← integral_sub (high_int ho hr) (R_int ho hr),
      J,← integral_const_mul]
    exact abs_integral_le_integral_abs.trans
      (integral_mono_ae ((high_int ho hr).sub (R_int ho hr)).abs
        ((ho.int_kernel hr).const_mul 2) (ho.1.mono fun _ he => high_error hr he))
  rw [← hm.ward_F hp,slope_eq _ hr,show (2:ℝ)/π*J (atMomentum m p) r =
    2*J (atMomentum m p) r/π by ring,le_div_iff₀ pi_pos,← abs_of_pos pi_pos,← abs_mul]
  rw [abs_of_pos pi_pos,mul_comm _ π,mul_sub,mul_div_cancel₀ _ pi_pos.ne']
  exact h

theorem SquareLimit.high_weight (hs : SquareLimit s j K)
    (hu : UpperAt (fun r => (K-chi j r)/r)) :
    let μ := absorption (j.restrict (Ioi 0))
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ p ∈ Ioc (0:ℝ) r,
      |(s p).real (Ici r)/p^2 - W μ 0 r⁻¹/2| ≤ B := by
  intro μ
  obtain ⟨ho,hf,_,_,he⟩ := hs.regular hu
  change Optical μ at ho
  change IsFiniteMeasure μ at hf
  change ∀ r, 0 < r → K - chi j r = F μ 0 r at he
  obtain ⟨d,M,L,hd,hd',hm,hl,hh⟩ := hs.axisSystem.from_optics hu
  obtain ⟨_,C,_,ha,hC,hv,h⟩ := hs.toClosed
  have hmo := h.moment ha hC hv
  obtain ⟨δ,hδ,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  change 0 < δ at hδ
  let B := C^2 + 2/π * μ.real univ
  have hb : 0 < B := by unfold B; positivity
  let D := (2*L+2*B/δ)*(π/2)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨3*M+D/π,by positivity,?_⟩
  filter_upwards [hh,Ioo_mem_nhdsGT hd] with r hr hrd
  intro p hp
  have hr₀ := hrd.1
  have hp₀ := hp.1
  have hpd : p ≤ d := hp.2.trans hrd.2.le
  let m := positiveAxis s p
  let mp := atMomentum m p
  obtain ⟨hi,h₁⟩ := hmo p ⟨hp.1,hpd.trans hd'⟩
  have hf' (ν) : F mp 0 ν = ward m p ν := hi.ward_F hp₀ ν
  have h₂ (ν : ℝ) (hn : 0 < ν) : |F mp 0 ν - F μ 0 ν| ≤ B := by
    rw [hf']
    have hx := hi.bounds hp₀.ne' hn
    have hy := (div_le_iff₀ (sq_pos_of_ne_zero hp₀.ne')).mpr h₁
    have h₀ := D_le μ 0 hn
    have h₃ := F_ceiling ho hn
    unfold B
    unfold m
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h₃ (ν : ℝ) (hn : ν ∈ Ioo (0:ℝ) δ) : |F mp 0 ν - F μ 0 ν| ≤ L*p^2/ν := by
    have hy := (hsmall hn p ⟨hp₀.le,hpd⟩).2.2
    rw [bulk_pos _ _ _ hp₀,bulk_zero,he ν hn.1] at hy
    rw [hf']
    exact hy
  have hcut : |T mp r/π - T μ r/π| ≤ D/π := by
    rw [← sub_div,abs_div,abs_of_pos pi_pos]
    exact div_le_div_of_nonneg_right (cutoff_difference (hi.optics hp₀).1 ho hr₀ hp₀
        hp.2 hδ hb hl h₂ h₃) pi_pos.le
  have hx := (hr p ⟨hp₀.le,hpd⟩).2.1
  rw [bulk_pos _ _ _ hp₀] at hx
  have hpw : ward m p r/r ≤ 2*M := by
    rw [div_le_iff₀ hr₀]
    exact hx.trans (by nlinarith [hp.2])
  have hhigh : |(s p).real (Ici r)/p^2 - T mp r/π| ≤ 2*M := by
    have h' := (high_compare hi hp₀ hr₀).trans hpw
    rw [Measure.real,positiveAxis,Measure.restrict_apply measurableSet_Ici,
      inter_eq_left.mpr (show Ici r ⊆ Ioi 0 from fun _ hx => hr₀.trans_le hx)] at h'
    exact h'
  have hx₀ := (hr 0 ⟨le_rfl,hd.le⟩).2.1
  rw [bulk_zero,he r hr₀,add_zero] at hx₀
  have herr := (cutoff_error ho hr₀).trans
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ hr₀).mpr hx₀) (by norm_num))
  rw [show (2:ℝ)/π*T μ r = 2*(T μ r/π) by ring] at herr
  rw [abs_le] at hhigh hcut herr ⊢
  constructor <;> linarith only [hhigh.1,hhigh.2,hcut.1,hcut.2,herr.1,herr.2]

theorem SquareLimit.high_weight_limit (hs : SquareLimit s j K)
    (hg : Tendsto (fun r => (K-chi j r)/r) (𝓝[>] 0) (𝓝 σ))
    {P : ℝ → ℝ} (hp : ∀ᶠ r in 𝓝[>] (0:ℝ), P r ∈ Ioc (0:ℝ) r) :
    Tendsto (fun r => (s (P r)).real (Ici r)/(P r^2 * log (1/r))) (𝓝[>] 0) (𝓝 (σ/π)) := by
  have hu := bounded_of_limit hg
  let μ := absorption (j.restrict (Ioi 0))
  obtain ⟨B,hB,hh⟩ := hs.high_weight hu
  have hw := ((log_limit (hs.regular hu).1 (hs.strong hg)).comp tendsto_inv_nhdsGT_zero).div_const 2
  rw [show 2*σ/π/2 = σ/π by ring] at hw
  have ht := (tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).const_div_atTop B
  have hc : Tendsto (fun r => ((s (P r)).real (Ici r)/P r^2 - W μ 0 r⁻¹/2)/log r⁻¹)
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
    filter_upwards [hp,hh,tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop 1)]
      with r hp h h₁
    simp only [Function.comp_apply,abs_div,abs_of_pos (log_pos h₁)]
    exact div_le_div_of_nonneg_right (h _ hp) (log_pos h₁).le
  have hlim := hc.add hw
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards with r
  simp only [one_div,Function.comp_apply,μ]
  ring

end Pinch
