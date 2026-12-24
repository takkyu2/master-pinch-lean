module

public import Pinch.Basic

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {μ : Measure ℝ} {r s x D C c : ℝ}

/-- The low part is cut off at s, and the high part is compared at two
frequencies. This bound also works for measures of infinite total mass. -/
lemma compare_kernel (h : Optical μ) (hr : 0 < r) (hs : 0 < s) {q : ℝ} (hq : 0 ≤ q)
    (hk : ∀ E, s < E → kernel r E ≤ q * kernel s E) :
    J μ r ≤ mass μ s / r + q * J μ s := by
  rw [mass_eq, J, J, ← integral_div, ← integral_const_mul,
    ← integral_add ((h.indicator_int hs.le).div_const r) ((h.int_kernel hs).const_mul q)]
  refine integral_mono_ae (h.int_kernel hr)
    (((h.indicator_int hs.le).div_const r).add ((h.int_kernel hs).const_mul q)) ?_
  filter_upwards [h.1] with E he
  rcases le_or_gt E s with hE | hE
  · rw [indicator_of_mem (mem_Ioc.mpr ⟨he,hE⟩)]
    exact (kernel_le_inv hr E).trans (le_add_of_nonneg_right
      (mul_nonneg hq (kernel_pos hs E).le))
  · rw [indicator_of_notMem (mt (fun h' : E ∈ Ioc 0 s => h'.2) hE.not_ge), zero_div, zero_add]
    exact hk E hE

lemma dyadic_step (h : Optical μ) (hr : 0 < r) :
    J μ r ≤ mass μ (2*r) / r + (4/5) * J μ (2*r) := by
  refine compare_kernel h hr (by positivity) (by norm_num) ?_
  intro E he
  unfold kernel
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hr.le (show 0 ≤ E^2 - (2*r)^2 by nlinarith)]

lemma tail_step (h : Optical μ) (hr : 0 < r) (hs : 0 < s) :
    J μ r ≤ mass μ s / r + (2*r/s) * J μ s := by
  refine compare_kernel h hr hs (by positivity) ?_
  intro E he
  unfold kernel
  rw [← mul_div_assoc, div_mul_cancel₀ _ hs.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hr.le (show 0 ≤ E^2 - s^2 by nlinarith), pow_pos hr 3]

lemma global_mass (h : Optical μ) (hc : 0 < C)
    (hm : ∀ᶠ r in 𝓝[>] (0 : ℝ), mass μ r / r ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 0 < r → mass μ r ≤ A*r := by
  obtain ⟨δ,hδ,hδ'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.mp hm)
  change 0 < δ at hδ
  let U := ∫ E, 1/(1+E) ∂μ
  refine ⟨max C ((1/δ+1)*U), hc.trans_le (le_max_left ..), fun r hr => ?_⟩
  rcases lt_or_ge r δ with hrd | hrd
  · exact (div_le_iff₀ hr).mp ((hδ' (mem_Ioo.mpr ⟨hr,hrd⟩) : mass μ r / r ≤ C).trans
      (le_max_left ..))
  have hu : 0 ≤ U := integral_nonneg_of_ae (by filter_upwards [h.1] with E hE; positivity)
  calc
    _ ≤ (1+r)*U := mass_uv h hr
    _ ≤ (1/δ+1)*U*r := by
      have hd : 1 ≤ 1/δ*r := by rw [one_div, inv_mul_eq_div]; exact (one_le_div hδ).mpr hrd
      nlinarith [mul_le_mul_of_nonneg_right hd hu]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) hr.le

lemma J_bound (h : Optical μ) (hc : 0 < C) (hm : ∀ r, 0 < r → mass μ r ≤ C*r)
    (hr : 0 < r) : J μ r ≤ 10*C := by
  let U := (1/r + 1) * ∫ E, 1/(1+E) ∂μ
  have H : ∀ n : ℕ, ∀ x, r ≤ x → J μ x ≤ 10*C + (4/5)^n * U := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have hx' := hr.trans_le hx
      rw [pow_zero, one_mul]
      refine le_add_of_nonneg_of_le (by positivity) ?_
      unfold U J
      rw [← integral_const_mul]
      refine integral_mono_ae (h.int_kernel hx') (h.2.const_mul _) ?_
      filter_upwards [h.1] with E he
      rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
      linarith [(kernel_le_inv hx' E).trans (one_div_le_one_div_of_le hr hx),
        (le_div_iff₀ he).mp (kernel_le_invE hx' he)]
    | succ n ih =>
      intro x hx
      have hx' := hr.trans_le hx
      have h₂ : mass μ (2*x) / x ≤ 2*C := (div_le_iff₀ hx').mpr (by
        linarith [hm (2*x) (by positivity)])
      rw [pow_succ]
      linarith [dyadic_step h hx', ih (2*x) (by linarith)]
  have lim := (tendsto_const_nhds (x := 10*C)).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 4/5)
      (by norm_num)).mul_const U)
  simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds lim (fun n => H n r le_rfl)

lemma T_mul {d : ℝ} (hd : 0 < d) :
    Tendsto (fun r => d*r) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
  have t : Tendsto (fun r : ℝ => d*r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul d
  exact tendsto_nhdsWithin_iff.mpr ⟨t, by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_pos hd hx⟩

lemma pinch_J_iff (h : Optical μ) :
    Pinched (J μ) ↔ Pinched fun r => mass μ r / r := by
  constructor
  · rintro ⟨c,C,hc,hC,H⟩
    have g : ∀ᶠ r in 𝓝[>] (0 : ℝ), mass μ r / r ≤ 2*C := by
      filter_upwards [H, self_mem_nhdsWithin] with r h' hr
      exact (mass_le h hr).trans (by linarith [h'.2])
    obtain ⟨A,hA,hA'⟩ := global_mass h (by positivity) g
    let d := c/(40*A)
    have hd : 0 < d := by unfold d; positivity
    have hd' : 2*d*(10*A) = c/2 := by unfold d; field_simp; ring
    refine ⟨c*d/2,2*C,by positivity,by positivity,?_⟩
    have tend : Tendsto (fun r => d*r) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := T_mul hd
    filter_upwards [g, tend.eventually H, self_mem_nhdsWithin] with r hu hl hr
    have hr' : 0 < r := hr
    refine ⟨?_,hu⟩
    have hb := hl.1.trans (tail_step h (show 0 < d*r by positivity) hr')
    rw [show 2*(d*r)/r = 2*d by field_simp] at hb
    have hb' : c/2 ≤ mass μ r / (d*r) := by
      linarith [mul_le_mul_of_nonneg_left (J_bound h hA hA' hr') (by positivity : 0 ≤ 2*d)]
    rw [le_div_iff₀ hr']
    linarith [(le_div_iff₀ (by positivity : 0 < d*r)).mp hb']
  · rintro ⟨c,C,hc,hC,H⟩
    obtain ⟨A,hA,hA'⟩ := global_mass h hC (H.mono fun _ hh => hh.2)
    refine ⟨c/2,10*A,by positivity,by positivity,?_⟩
    filter_upwards [H, self_mem_nhdsWithin] with r h' hr
    exact ⟨by linarith [h'.1, mass_le h hr], J_bound h hA hA' hr⟩

end Pinch
