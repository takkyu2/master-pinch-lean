module

public import Pinch.Resolvent

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {μ : Measure ℝ} {g : ℝ → ℝ} {σ r a b : ℝ}

/-- Pullback of an energy test function g to the compactified coordinate x = (1 + u²)⁻¹ ∈ (0, 1], vanishing at x = 0. -/
def liftTest (g : ℝ → ℝ) (x : ℝ) := x⁻¹ * g (√(x⁻¹-1))

lemma continuous_lift (hg : Continuous g)
    (hl : Tendsto (fun u => (1+u^2)*g u) atTop (𝓝 0)) :
    ContinuousOn (liftTest g) (Icc 0 1) := by
  intro x hx
  by_cases hx₀ : x = 0
  · subst x
    have h : ContinuousWithinAt (liftTest g) (Ioi 0) 0 := by
      have ht : Tendsto (fun x : ℝ => √(x⁻¹-1)) (𝓝[>] 0) atTop :=
        tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ (-1) tendsto_inv_nhdsGT_zero)
      unfold ContinuousWithinAt
      rw [show liftTest g 0 = 0 by simp [liftTest]]
      refine (hl.comp ht).congr' ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (0:ℝ) < 1 from one_pos))] with x hx hx₁
      have hh : 0 ≤ x⁻¹-1 := sub_nonneg.mpr (one_le_inv₀ hx |>.mpr (le_of_lt hx₁))
      simp [Function.comp, liftTest, Real.sq_sqrt hh]
    have h' := h.insert
    rw [insert_Ioi] at h'
    exact h'.mono Icc_subset_Ici_self
  · apply ContinuousAt.continuousWithinAt
    unfold liftTest
    fun_prop (disch := assumption)

lemma lift_integrand (g : ℝ → ℝ) (hr : 0 < r) {E : ℝ} (he : 0 < E) :
    kernel r E * liftTest g (z (E/r)) = g (E/r) / r := by
  unfold kernel liftTest z
  rw [inv_inv, add_sub_cancel_left, Real.sqrt_sq (by positivity)]
  field_simp
  ring

lemma A_lift {ν : Measure ℝ} (hν : ∀ᵐ u ∂ν, 0 < u) (g : ℝ → ℝ) (hr : 0 < r) :
    A ν r (liftTest g) = (∫ u, g (u/r) ∂ν) / r := by
  rw [A, ← integral_div]
  apply integral_congr_ae
  filter_upwards [hν] with u hu
  exact lift_integrand g hr hu

lemma half_pos : ∀ᵐ u ∂half, 0 < u := ae_restrict_mem measurableSet_Ioi

theorem weak_limit (ho : Optical μ)
    (hs : Tendsto (J μ) (𝓝[>] 0) (𝓝 (σ*(π/2))))
    (hg : Continuous g) (hl : Tendsto (fun u => (1+u^2)*g u) atTop (𝓝 0)) :
    Tendsto (fun r => (∫ E, g (E/r) ∂μ) / r) (𝓝[>] 0)
      (𝓝 (σ * ∫ u in Ioi (0 : ℝ), g u)) := by
  have h := (test_limit ho hs (continuous_lift hg hl)).2
  rw [A_lift half_pos g one_pos] at h
  simp only [div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact A_lift ho.1 g hr

lemma weak_compact (ho : Optical μ)
    (hs : Tendsto (fun r => F μ 0 r / r) (𝓝[>] 0) (𝓝 σ))
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (fun r => (∫ E, g (E/r) ∂μ) / r) (𝓝[>] 0)
      (𝓝 (σ * ∫ u in Ioi (0 : ℝ), g u)) := by
  apply weak_limit ho (slope_limit_iff.mp hs) hg
  obtain ⟨b,hb⟩ := hc.isCompact.bddAbove
  refine (tendsto_const_nhds (x := (0:ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop b] with u hu
  have hz : g u = 0 := image_eq_zero_of_notMem_tsupport (fun h => hu.not_ge (hb h))
  simp [hz]

/-- Continuous piecewise-linear ramp interpolating from 1 on (-∞, a] to 0 on [b, ∞). -/
def ramp (a b x : ℝ) := min 1 (max 0 ((b-x)/(b-a)))

lemma ramp_bounds (hab : a < b) (x : ℝ) (hx : 0 < x) :
    (Ioc 0 a).indicator (fun _ => (1:ℝ)) x ≤ ramp a b x ∧
    ramp a b x ≤ (Ioc 0 b).indicator (fun _ => (1:ℝ)) x := by
  unfold ramp
  constructor
  · by_cases hxa : x ≤ a
    · rw [indicator_of_mem (mem_Ioc.mpr ⟨hx,hxa⟩)]
      exact le_min le_rfl (le_max_of_le_right
        ((one_le_div (sub_pos.mpr hab)).mpr (by linarith)))
    · rw [indicator_of_notMem (mt (fun h : x ∈ Ioc 0 a => h.2) hxa)]
      exact le_min zero_le_one (le_max_left ..)
  · by_cases hxb : x ≤ b
    · rw [indicator_of_mem (mem_Ioc.mpr ⟨hx,hxb⟩)]
      exact min_le_left ..
    · rw [indicator_of_notMem (mt (fun h : x ∈ Ioc 0 b => h.2) hxb)]
      exact min_le_of_right_le (max_le le_rfl
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))

lemma scaled_indicator (a : ℝ) (hr : 0 < r) (E : ℝ) :
    (Ioc 0 a).indicator (fun _ => (1:ℝ)) (E/r) =
    (Ioc 0 (a*r)).indicator (fun _ => (1:ℝ)) E := by
  simp [indicator, div_le_iff₀ hr, lt_div_iff₀ hr]

lemma ramp_limits (ho : Optical μ)
    (hw : ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun r => (∫ E, g (E/r) ∂μ) / r) (𝓝[>] 0) (𝓝 (σ * ∫ u, g u ∂half)))
    (hab : a < b) :
    Tendsto (fun r => (∫ E, ramp a b (E/r) ∂μ)/r) (𝓝[>] 0)
      (𝓝 (σ * ∫ u, ramp a b u ∂half)) := by
  let g := fun x => ramp a b |x|
  have hc : HasCompactSupport g := by
    apply HasCompactSupport.intro (isCompact_Icc (a := -b) (b := b))
    intro x hx
    have h : b < |x| := lt_of_not_ge (fun h => hx (abs_le.mp h))
    have he : (b-|x|)/(b-a) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    simp [g,ramp,max_eq_left he]
  have h := hw g (by unfold g ramp; fun_prop) hc
  have hu : (∫ u, g u ∂half) = ∫ u, ramp a b u ∂half :=
    integral_congr_ae (half_pos.mono fun u hu => by simp [g,abs_of_pos hu])
  rw [hu] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  exact congrArg (· / r) (integral_congr_ae (ho.1.mono fun E he => by
    simp [g,abs_of_pos (div_pos he hr)]))

lemma ramp_compare {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] (hn : ∀ᵐ u ∂ν, 0 < u)
    (hab : a < b) (hr : 0 < r) :
    mass ν (a*r) ≤ (∫ E, ramp a b (E/r) ∂ν) ∧
    (∫ E, ramp a b (E/r) ∂ν) ≤ mass ν (b*r) := by
  have hi (c : ℝ) : Integrable ((Ioc 0 (c*r)).indicator fun _ => (1:ℝ)) ν :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)
  have hb : ∀ᵐ E ∂ν, (Ioc 0 (a*r)).indicator (fun _ => (1:ℝ)) E ≤ ramp a b (E/r) ∧
      ramp a b (E/r) ≤ (Ioc 0 (b*r)).indicator (fun _ => (1:ℝ)) E := by
    filter_upwards [hn] with E he
    rw [← scaled_indicator a hr, ← scaled_indicator b hr]
    exact ramp_bounds hab _ (div_pos he hr)
  have hf : Integrable (fun E => ramp a b (E/r)) ν := by
    refine (hi b).mono' (by unfold ramp; fun_prop) ?_
    filter_upwards [hb] with E he
    rw [Real.norm_of_nonneg (le_trans (indicator_nonneg (fun _ _ => zero_le_one) E) he.1)]
    exact he.2
  rw [mass_eq, mass_eq]
  exact ⟨integral_mono_ae (hi a) hf (hb.mono fun _ h => h.1),
    integral_mono_ae hf (hi b) (hb.mono fun _ h => h.2)⟩

lemma half_mass (ha : 0 ≤ a) : mass half a = a := by
  simp [mass, half, measureReal_restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left Ioc_subset_Ioi_self, Real.volume_real_Ioc, ha]

lemma ramp_vol (ha : 0 ≤ a) (hab : a < b) :
    a ≤ (∫ u, ramp a b u ∂half) ∧ (∫ u, ramp a b u ∂half) ≤ b := by
  have : IsLocallyFiniteMeasure half := by unfold half; infer_instance
  simpa [half_mass ha, half_mass (ha.trans hab.le)] using ramp_compare half_pos hab one_pos

theorem mass_of_weak (ho : Optical μ)
    (hw : ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun r => (∫ E, g (E/r) ∂μ) / r) (𝓝[>] 0) (𝓝 (σ * ∫ u, g u ∂half))) :
    Tendsto (fun r => mass μ r / r) (𝓝[>] 0) (𝓝 σ) := by
  have : IsLocallyFiniteMeasure μ := ho.locallyFinite
  have hl : 0 ≤ σ := by
    have h12 : (1:ℝ) < 2 := by norm_num
    refine nonneg_of_mul_nonneg_left (ge_of_tendsto (ramp_limits ho hw h12) ?_)
      (one_pos.trans_le (ramp_vol zero_le_one h12).1)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg ((mass_nonneg ..).trans (ramp_compare ho.1 h12 hr).1) (le_of_lt hr)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  let d := min (1/2) (ε / (2*(σ+1)))
  have hd : 0 < d := by unfold d; positivity
  have h₁ : d ≤ 1/2 := min_le_left ..
  have h₂ : d*(2*(σ+1)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have hd₁ : 0 ≤ 1-d := by linarith
  have hd₂ : 1-d < 1 := by linarith
  have hd₃ : 1 < 1+d := by linarith
  have hmin : σ-ε < σ * ∫ u, ramp (1-d) 1 u ∂half := by
    linarith [mul_le_mul_of_nonneg_left (ramp_vol hd₁ hd₂).1 hl]
  have hmax : σ * (∫ u, ramp 1 (1+d) u ∂half) < σ+ε := by
    linarith [mul_le_mul_of_nonneg_left (ramp_vol zero_le_one hd₃).2 hl]
  filter_upwards [self_mem_nhdsWithin, (ramp_limits ho hw hd₂).eventually_const_lt hmin,
    (ramp_limits ho hw hd₃).eventually_lt_const hmax] with r hr hmin' hmax'
  have hb := div_le_div_of_nonneg_right (ramp_compare ho.1 hd₂ hr).2 (le_of_lt hr)
  have hc := div_le_div_of_nonneg_right (ramp_compare ho.1 hd₃ hr).1 (le_of_lt hr)
  rw [one_mul] at hb hc
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem cumulative_limit (ho : Optical μ)
    (hs : Tendsto (J μ) (𝓝[>] 0) (𝓝 (σ*(π/2)))) :
    Tendsto (fun r => mass μ r / r) (𝓝[>] 0) (𝓝 σ) :=
  mass_of_weak ho fun _ => weak_compact ho (slope_limit_iff.mpr hs)

lemma band_diff (ho : Optical μ) (ha : 0 ≤ a) (hab : a < b) (hr : 0 < r) :
    μ.real (Ioc (a*r) (b*r)) = mass μ (b*r) - mass μ (a*r) := by
  have h₀ := mul_nonneg ha hr.le
  have h₁ := mul_le_mul_of_nonneg_right hab.le hr.le
  rw [mass, mass, ← measureReal_sdiff (Ioc_subset_Ioc_right h₁) measurableSet_Ioc (ho.finite _)]
  congr 1
  ext x
  simp only [Set.mem_sdiff, mem_Ioc]
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨⟨lt_of_le_of_lt h₀ hx,hy⟩,fun h => hx.not_ge h.2⟩
  · rintro ⟨⟨hx,hy⟩,hz⟩
    exact ⟨lt_of_not_ge (fun h => hz ⟨hx,h⟩),hy⟩

lemma scaled_mass_limit (hs : Tendsto (fun r => mass μ r / r) (𝓝[>] 0) (𝓝 σ))
    (ha : 0 ≤ a) : Tendsto (fun r => mass μ (a*r) / r) (𝓝[>] 0) (𝓝 (a*σ)) := by
  rcases ha.eq_or_lt with he | ha
  · subst a
    simp [mass]
  refine ((hs.comp (T_mul ha)).const_mul a).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  simp only [Function.comp_apply]
  field_simp

theorem all_bands (ho : Optical μ)
    (hs : Tendsto (fun r => mass μ r / r) (𝓝[>] 0) (𝓝 σ))
    (ha : 0 ≤ a) (hab : a < b) :
    Tendsto (Band μ a b) (𝓝[>] 0) (𝓝 σ) := by
  have h := ((scaled_mass_limit hs (ha.trans hab.le)).sub
    (scaled_mass_limit hs ha)).div_const (b-a)
  rw [← sub_mul, mul_div_cancel_left₀ _ (sub_pos.mpr hab).ne'] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  rw [Band, band_diff ho ha hab hr]
  simp only [← sub_div, div_div]
  ring

end Pinch
