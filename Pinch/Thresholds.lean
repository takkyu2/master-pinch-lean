module

public import Pinch.MovingTest

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {s : ℝ → Measure ℝ} {g P : ℝ → ℝ} {μ : Measure ℝ}
variable {S : Set ℝ} {c a b u v x y r σ δ : ℝ}

/-- An inverse-square tail can carry a nonzero test value at infinity. -/
def capTest (g : ℝ → ℝ) (c x : ℝ) := if x = 0 then c else liftTest g x

lemma continuous_capTest (hg : Continuous g)
    (hl : Tendsto (fun u => (1+u^2)*g u) atTop (𝓝 c)) :
    ContinuousOn (capTest g c) (Icc 0 1) := by
  intro x hx
  by_cases hx₀ : x = 0
  · subst x
    have h : ContinuousWithinAt (capTest g c) (Ioi 0) 0 := by
      have ht : Tendsto (fun x : ℝ => √(x⁻¹-1)) (𝓝[>] 0) atTop :=
        tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ (-1) tendsto_inv_nhdsGT_zero)
      unfold ContinuousWithinAt
      rw [show capTest g c 0 = c by simp [capTest]]
      refine (hl.comp ht).congr' ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (0:ℝ) < 1 from one_pos))] with x hx hx₁
      have hh : 0 ≤ x⁻¹-1 := sub_nonneg.mpr (one_le_inv₀ hx |>.mpr (le_of_lt hx₁))
      simp [Function.comp, capTest, (show 0 < x from hx).ne',liftTest, Real.sq_sqrt hh]
    have h' := h.insert
    rw [insert_Ioi] at h'
    exact h'.mono Icc_subset_Ici_self
  · apply ContinuousAt.continuousWithinAt
    refine ContinuousAt.congr_of_eventuallyEq (f:=liftTest g) ?_ ?_
    · unfold liftTest
      fun_prop (disch := assumption)
    filter_upwards [eventually_ne_nhds hx₀] with y hy
    simp [capTest,hy]

lemma cap_integrand (g : ℝ → ℝ) (c : ℝ) (hr : 0 < r) (he : 0 < x) :
    kernel r x * capTest g c (z (x/r)) = g (x/r)/r := by
  rw [capTest,ite_eq_right (z_pos _).ne']
  exact lift_integrand g hr he

lemma A_cap {m : Measure ℝ} (hm : ∀ᵐ x ∂m, 0 < x) (g : ℝ → ℝ) (c : ℝ) (hr : 0 < r) :
    A m r (capTest g c) = sample m r g := by
  rw [A,sample,← integral_div]
  exact integral_congr_ae (hm.mono fun _ he => cap_integrand _ _ hr he)

structure TailTest (g : ℝ → ℝ) (c : ℝ) : Prop where
  cont : Continuous g
  pos : ∀ x, 0 ≤ g x
  tail : Tendsto (fun x => (1+x^2)*g x) atTop (𝓝 c)

lemma TailTest.int (h : TailTest g c) {m : Measure ℝ}
    (hm : ∀ᵐ x ∂m, 0 < x) (hr : 0 < r) (hi : Integrable (kernel r) m) :
    Integrable (fun x => g (x/r)) m := by
  have hh := (A_int hr hi (continuous_capTest h.cont h.tail)).mul_const r
  refine hh.congr ?_
  filter_upwards [hm] with x hx
  simp only [cap_integrand g c hr hx,div_mul_cancel₀ _ hr.ne']

lemma TailTest.vol (h : TailTest g c) : Integrable g half := by
  simpa using h.int half_pos one_pos (kernel_int_half one_pos)

lemma Tracks.tail_test (ht : Tracks s P μ) (hg : TailTest g c)
    (hs : Tendsto (fun r => F μ 0 r/r) (𝓝[>] 0) (𝓝 σ)) :
    Tendsto (fun r => sample (moving s P r) r g) (𝓝[>] 0)
      (𝓝 (σ * ∫ x, g x ∂half)) := by
  have h := ht.limit (continuous_capTest hg.cont hg.tail) hs
  rw [A_cap half_pos _ _ one_pos] at h
  simp only [sample,div_one] at h
  refine h.congr' ?_
  filter_upwards [ht.away,self_mem_nhdsWithin] with r hr (hr' : 0 < r)
  exact A_cap hr.1 _ _ hr'

/-- Continuous piecewise-linear step approximation of width δ positioned at u, rising on [u, u + δ] for b = 0 and on [u - δ, u] for b = 1. -/
def gate (u b δ x : ℝ) := min 1 (max 0 ((x-u)/δ + b))

lemma gate_bounds (u b δ x : ℝ) : gate u b δ x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

lemma gate_zero (_hd : 0 < δ) (he : (x-u)/δ+b ≤ 0) : gate u b δ x = 0 := by
  unfold gate
  rw [max_eq_left he,min_eq_right zero_le_one]

lemma gate_one (he : 1 ≤ (x-u)/δ+b) : gate u b δ x = 1 :=
  min_eq_left (he.trans (le_max_right ..))

lemma gate_low (h₀ : Ioi u ⊆ S) (hd : 0 < δ) (hg : 0 ≤ g x) :
    gate u 0 δ x * g x ≤ S.indicator g x := by
  by_cases h : x ∈ S
  · rw [indicator_of_mem h]
    exact mul_le_of_le_one_left hg (gate_bounds ..).2
  · rw [indicator_of_notMem h,gate_zero hd,zero_mul]
    have h₁ : x ≤ u := not_lt.mp (fun h' => h (h₀ h'))
    simpa using div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁) hd.le

lemma gate_high (h₀ : S ⊆ Ici u) (hd : 0 < δ) (hg : 0 ≤ g x) :
    S.indicator g x ≤ gate u 1 δ x * g x := by
  by_cases h : x ∈ S
  · rw [indicator_of_mem h,gate_one,one_mul]
    exact le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr (h₀ h)) hd.le)
  · rw [indicator_of_notMem h]
    exact mul_nonneg (gate_bounds ..).1 hg

lemma TailTest.gated (h : TailTest g c) (hd : 0 < δ) (u : ℝ) (hb : 0 ≤ b) :
    TailTest (fun x => gate u b δ x * g x) c := by
  refine ⟨(by unfold gate; fun_prop : Continuous (gate u b δ)).mul h.cont,
    fun x => mul_nonneg (gate_bounds ..).1 (h.pos x),h.tail.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (u+δ)] with x hx
  have hy : 1 ≤ (x-u)/δ+b :=
    le_add_of_le_of_nonneg ((one_le_div hd).mpr (by linarith)) hb
  rw [gate_one hy,one_mul]

lemma TailTest.threshold_integral (h : TailTest g c) (h₀ : Ioi u ⊆ S) (h₁ : S ⊆ Ici u)
    (hb : b ∈ Icc (0:ℝ) 1) :
    Tendsto (fun δ => ∫ x, gate u b δ x * g x ∂half) (𝓝[>] 0)
      (𝓝 (∫ x, S.indicator g x ∂half)) := by
  refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ h.vol ?_
  · exact Eventually.of_forall (fun δ =>
      ((by unfold gate; fun_prop : Continuous (gate u b δ)).mul h.cont).aestronglyMeasurable)
  · exact Eventually.of_forall (fun δ => Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (gate_bounds ..).1 (h.pos x))]
      exact mul_le_of_le_one_left (h.pos x) (gate_bounds ..).2)
  have hne : ∀ᵐ x ∂half, x ≠ u := by
    apply ae_restrict_of_ae
    rw [ae_iff]; simp
  filter_upwards [hne] with x hx
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne hx with hlt|hgt
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlt)] with δ hd
    have hn : x ∉ S := fun h => hlt.not_ge (h₁ h)
    have h' : (x-u)/δ+b ≤ 0 := by
      have := (div_le_iff₀ hd.1).mpr (show x-u ≤ -1*δ by linarith [hd.2])
      linarith [hb.2]
    rw [indicator_of_notMem hn,gate_zero hd.1 h',zero_mul]
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hgt)] with δ hd
  have h' : 1 ≤ (x-u)/δ+b :=
    le_add_of_le_of_nonneg ((one_le_div hd.1).mpr hd.2.le) hb.1
  rw [indicator_of_mem (h₀ hgt),gate_one h',one_mul]

lemma TailTest.indicator_int (h : TailTest g c) (ho : Optical μ) (hr : 0 < r)
    (hm : MeasurableSet S) :
    Integrable (fun x => S.indicator g (x/r)) μ := by
  convert (h.int ho.1 hr (ho.int_kernel hr)).indicator
    (hm.preimage (by fun_prop : Measurable (fun x : ℝ => x/r))) using 1
  ext x
  by_cases hx : x/r ∈ S
  · rw [indicator_of_mem hx,indicator_of_mem (show x ∈ (fun x : ℝ => x/r) ⁻¹' S from hx)]
  rw [indicator_of_notMem hx,indicator_of_notMem (show x ∉ (fun x : ℝ => x/r) ⁻¹' S from hx)]

theorem Tracks.threshold (ht : Tracks s P μ) (h : TailTest g c)
    (hs : Tendsto (fun r => F μ 0 r/r) (𝓝[>] 0) (𝓝 σ))
    (hm : MeasurableSet S) (h₀ : Ioi u ⊆ S) (h₁ : S ⊆ Ici u) :
    Tendsto (fun r => sample (moving s P r) r (S.indicator g)) (𝓝[>] 0)
      (𝓝 (σ * ∫ x, S.indicator g x ∂half)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have H := (h.threshold_integral h₀ h₁ (left_mem_Icc.mpr zero_le_one)).const_mul σ
    obtain ⟨δ,hδ,hδ'⟩ := ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and (H.eventually_const_lt ha)).exists
    have hg := h.gated (show 0 < δ from hδ) u le_rfl
    filter_upwards [ht.away,self_mem_nhdsWithin,(ht.tail_test hg hs).eventually_const_lt hδ']
      with r ho (hr : 0 < r) hh
    exact hh.trans_le (div_le_div_of_nonneg_right (integral_mono
      (hg.int ho.1 hr (ho.int_kernel hr)) (h.indicator_int ho hr hm)
      (fun x => gate_low h₀ hδ (h.pos _))) hr.le)
  intro a ha
  have H := (h.threshold_integral h₀ h₁ (right_mem_Icc.mpr zero_le_one)).const_mul σ
  obtain ⟨δ,hδ,hδ'⟩ := ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and (H.eventually_lt_const ha)).exists
  have hg := h.gated (show 0 < δ from hδ) u zero_le_one
  filter_upwards [ht.away,self_mem_nhdsWithin,(ht.tail_test hg hs).eventually_lt_const hδ']
    with r ho (hr : 0 < r) hh
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (integral_mono
    (h.indicator_int ho hr hm) (hg.int ho.1 hr (ho.int_kernel hr))
    (fun x => gate_high h₁ hδ (h.pos _))) hr.le) hh

lemma indicator_band (huv : u < v) (g : ℝ → ℝ) (x : ℝ) :
    (Ioc u v).indicator g x = (Ioi u).indicator g x - (Ioi v).indicator g x := by
  rcases le_or_gt x u with h|h
  · simp [indicator,h.not_gt,(h.trans huv.le).not_gt]
  rcases le_or_gt x v with h'|h'
  · simp [indicator,h,h',h'.not_gt]
  simp [indicator,h,h',h'.not_ge]

lemma sample_band (huv : u < v) (h : TailTest g c) (ho : Optical μ) (hr : 0 < r) :
    sample μ r ((Ioc u v).indicator g) =
    sample μ r ((Ioi u).indicator g) - sample μ r ((Ioi v).indicator g) := by
  unfold sample
  simp_rw [indicator_band huv,integral_sub (h.indicator_int ho hr measurableSet_Ioi)
    (h.indicator_int ho hr measurableSet_Ioi),sub_div]

theorem Tracks.band (ht : Tracks s P μ) (h : TailTest g c)
    (hs : Tendsto (fun r => F μ 0 r/r) (𝓝[>] 0) (𝓝 σ)) (huv : u < v) :
    Tendsto (fun r => sample (moving s P r) r ((Ioc u v).indicator g)) (𝓝[>] 0)
      (𝓝 (σ * ∫ x, (Ioc u v).indicator g x ∂half)) := by
  have hl (u : ℝ) := ht.threshold h hs (S:=Ioi u) measurableSet_Ioi
    (Subset.refl _) Ioi_subset_Ici_self
  simp_rw [indicator_band huv g,integral_sub (h.vol.indicator measurableSet_Ioi)
    (h.vol.indicator measurableSet_Ioi),mul_sub]
  refine ((hl u).sub (hl v)).congr' ?_
  filter_upwards [ht.away,self_mem_nhdsWithin] with r ho (hr : 0 < r)
  exact (sample_band huv h ho hr).symm

end Pinch
