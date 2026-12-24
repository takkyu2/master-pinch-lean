module

public import Pinch.Sampling

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {m μ : Measure ℝ} {s : ℝ → Measure ℝ} {H P : ℝ → ℝ} {a r p t x : ℝ}

def heatTest (x : ℝ) := exp (-x)

lemma heat_positive : PositiveTest heatTest := by
  refine ⟨by unfold heatTest; fun_prop,?_,fun _ _ => exp_pos _⟩
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).add
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2)
  rw [zero_add] at h
  exact h.congr' (.of_forall fun _ => by unfold heatTest; ring)

def ratioTest (a x : ℝ) :=
  dslope (fun y : ℝ => exp (-y) - exp (-(a*y))) 0 x / log a

lemma ratio_value (a : ℝ) (hx : x ≠ 0) :
    ratioTest a x = (exp (-x)-exp (-(a*x))) / x / log a := by
  simp [ratioTest,dslope_of_ne _ hx,slope_def_field]

lemma ratio_zero (a : ℝ) : ratioTest a 0 = (a-1)/log a := by
  have hd := (hasDerivAt_id' (0:ℝ)).neg.exp.sub
    (((hasDerivAt_id' (0:ℝ)).const_mul a).neg.exp)
  rw [ratioTest,dslope_same]
  erw [hd.deriv]
  simp
  ring

lemma ratio_cont (a : ℝ) : Continuous (ratioTest a) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : x = 0
  · subst x
    unfold ratioTest
    apply ContinuousAt.div_const
    exact continuousAt_dslope_same.mpr (by fun_prop)
  refine ContinuousAt.congr_of_eventuallyEq
    (f:=fun y => (exp (-y) - exp (-(a*y))) / y / log a) (by fun_prop) ?_
  filter_upwards [eventually_ne_nhds h] with y hy
  exact ratio_value a hy

lemma ratio_pos (ha : 1 < a) (hx : 0 ≤ x) : 0 < ratioTest a x := by
  rcases hx.eq_or_lt with he|h
  · rw [← he,ratio_zero]
    exact div_pos (by linarith) (log_pos ha)
  rw [ratio_value a h.ne']
  exact div_pos (div_pos (sub_pos.mpr (exp_lt_exp.mpr (by nlinarith))) h) (log_pos ha)

lemma ratio_positive (ha : 1 < a) : PositiveTest (ratioTest a) := by
  refine ⟨ratio_cont a,?_,fun _ hx => ratio_pos ha hx⟩
  have hl := log_pos ha
  have ht := heat_positive.2.1.div_const (log a)
  rw [zero_div] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    exact mul_nonneg (by positivity) (ratio_pos ha hy.le).le
  filter_upwards [eventually_gt_atTop (1:ℝ)] with y hy
  have hy' := one_pos.trans hy
  rw [ratio_value a hy'.ne',← mul_div_assoc,heatTest]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hl.le
  exact (div_le_iff₀ hy').mpr ((sub_le_self _ (exp_pos _).le).trans
    (le_mul_of_one_le_right (exp_pos _).le hy.le))

lemma densityTime_int (hm : Inelastic m) (ht : 0 ≤ t) :
    Integrable (fun E => exp (-(t*E))) m := by
  have := hm.2.1
  refine (integrable_const (1:ℝ)).mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [hm.1] with E he
  rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
  exact neg_nonpos.mpr (by positivity)

lemma heat_sample (hm : Inelastic m) (hp : 0 < p) (_hr : 0 < r) :
    sample (atMomentum m p) r heatTest =
      π * r⁻¹ * (∫ E, E * exp (-(r⁻¹ * E)) ∂m) / p^2 := by
  rw [sample,hm.convert hp,← integral_div,← integral_const_mul,← integral_div]
  apply integral_congr_ae
  filter_upwards with E
  rw [heatTest,div_eq_inv_mul E]
  ring

lemma ratio_sample (hm : Inelastic m) (hp : 0 < p) (hr : 0 < r) (ha : 1 < a) :
    sample (atMomentum m p) r (ratioTest a) =
      π * (densityTime m r⁻¹ - densityTime m (a*r⁻¹)) / (p^2 * log a) := by
  have ha' := one_pos.trans ha
  have hl := log_pos ha
  rw [sample,hm.convert hp,← integral_div,densityTime,densityTime,
    ← integral_sub (densityTime_int hm (by positivity)) (densityTime_int hm (by positivity)),
    ← integral_const_mul,← integral_div]
  apply integral_congr_ae
  filter_upwards [hm.1] with E he
  rw [ratio_value a (by positivity),div_eq_inv_mul E,← mul_assoc a]
  field_simp

lemma ratio_moving (hs : Densities s) (hp : LongWave P) (ha : 1 < a) :
    (fun r => sample (moving s (fun x => P x⁻¹) r) r (ratioTest a))
      =ᶠ[𝓝[>] 0] (fun r => densityRatio s P a r⁻¹) := by
  filter_upwards [hp.fast.small one_pos,self_mem_nhdsWithin] with r h (hr : 0 < r)
  exact ratio_sample (hs _ h) h.1 hr ha

lemma heat_moving (hs : Densities s) (hp : LongWave P) :
    (fun r => sample (moving s (fun x => P x⁻¹) r) r heatTest)
      =ᶠ[𝓝[>] 0] (fun r => densityRate s P r⁻¹) := by
  filter_upwards [hp.fast.small one_pos,self_mem_nhdsWithin] with r h (hr : 0 < r)
  exact heat_sample (hs _ h) h.1 hr

theorem AxisSystem.ratio_iff (h : AxisSystem s H) (hp : LongWave P) (ha : 1 < a) :
    LateBounds (densityRatio s P a) ↔ Pinched (fun r => H r/r) := by
  rw [late_inv,← h.detect hp.fast (ratio_positive ha)]
  have he := ratio_moving h.1 hp ha
  exact ⟨fun h => h.congr he.symm,fun h => h.congr he⟩

theorem AxisSystem.rate_iff (h : AxisSystem s H) (hp : LongWave P) :
    LateBounds (densityRate s P) ↔ Pinched (fun r => H r/r) := by
  rw [late_inv,← h.detect hp.fast heat_positive]
  have he := heat_moving h.1 hp
  exact ⟨fun h => h.congr he.symm,fun h => h.congr he⟩

lemma ratio_optical (ho : Optical μ) (ha : 1 < a) (hr : 0 < r) :
    sample μ r (ratioTest a) = opticalRatio μ a r⁻¹ := by
  have ha' := one_pos.trans ha
  have hl := log_pos ha
  have hw (t) : W μ 0 t = 2/π * ∫ E, w t E ∂μ := by simp [W,w]
  rw [sample,← integral_div,opticalRatio,hw,hw,← mul_sub,
    ← integral_sub (ho.int_w (by positivity)) (ho.int_w (by positivity)),
    ← integral_const_mul,← integral_const_mul,← integral_div]
  apply integral_congr_ae
  filter_upwards [ho.1] with E he
  rw [ratio_value a (by positivity),div_eq_inv_mul E,← mul_assoc a,w,w]
  field_simp
  ring

lemma heat_optical (μ : Measure ℝ) (r : ℝ) : sample μ r heatTest = r⁻¹ * densityTime μ r⁻¹ := by
  simp only [sample,heatTest,densityTime,div_eq_inv_mul]

end Pinch
