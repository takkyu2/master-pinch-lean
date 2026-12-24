module

public import Pinch.HeatTransform

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {μ m j : Measure ℝ} {K a t r σ : ℝ} {s : ℝ → Measure ℝ} {P f g : ℝ → ℝ}

/-- The derivative is taken before changing the wave vector. -/
lemma Inelastic.time_deriv (hm : Inelastic m) (ht : 0 < t) :
    HasDerivAt (densityTime m) (-(∫ E, E*exp (-(t*E)) ∂m)) t := by
  rw [← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun t E : ℝ => exp (-(t*E))) (F':=fun t E => -(E*exp (-(t*E))))
    (Ioi_mem_nhds ht) (Eventually.of_forall fun _ => by
      apply Measurable.aestronglyMeasurable; fun_prop)
    (densityTime_int hm ht.le) (by apply Measurable.aestronglyMeasurable; fun_prop)
    ?_ hm.2.2 ?_).2
  · filter_upwards [hm.1] with E he
    intro x hx
    rw [norm_neg,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right he.le (exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (mem_Ioi.mp hx).le he.le)))
  filter_upwards with E
  intro x _
  have h := (((hasDerivAt_id' x).mul_const E).neg).exp
  convert h using 1
  simp [mul_comm]

lemma densityRate_deriv (hs : Densities s) (hp : LongWave P) :
    ∀ᶠ t in atTop,
      densityRate s P t = -π*t*deriv (densityTime (s (P t))) t / P t^2 := by
  have hh : ∀ᶠ t in atTop, P t ∈ Ioc (0:ℝ) 1 := by
    simpa using tendsto_inv_atTop_nhdsGT_zero.eventually (hp.fast.small one_pos)
  filter_upwards [hh,eventually_gt_atTop (0:ℝ)] with t h ht
  rw [(Inelastic.time_deriv (hs _ h) ht).deriv,densityRate]
  ring

lemma close_limit {l : Filter ℝ} (h : Tendsto (fun t => f t - g t) l (𝓝 0)) :
    Tendsto f l (𝓝 σ) ↔ Tendsto g l (𝓝 σ) := by
  constructor
  · intro hf
    simpa using hf.sub h
  intro hg
  simpa using h.add hg

lemma SquareLimit.opt_iff (hs : SquareLimit s j K)
    (hu : UpperAt (fun r => (K - chi j r)/r)) :
    Tendsto (fun r => (K - chi j r)/r) (𝓝[>] 0) (𝓝 σ) ↔
    Tendsto (fun r => F (absorption (j.restrict (Ioi 0))) 0 r/r) (𝓝[>] 0) (𝓝 σ) := by
  refine ⟨hs.strong,fun h => h.congr' ?_⟩
  obtain ⟨_,_,_,_,he⟩ := hs.regular hu
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [he _ hr]

lemma SquareLimit.upper_of_rate (hs : SquareLimit s j K) (hp : LongWave P)
    (h : Tendsto (densityRate (positiveAxis s) P) atTop (𝓝 σ)) :
    UpperAt (fun r => (K - chi j r)/r) := by
  have hu := (bounded_of_limit (time_inv.mp h)).congr (heat_moving hs.axisSystem.1 hp).symm
  simpa only [bulk_zero] using (hs.axisSystem.from_sample hp.fast heat_positive hu).upper

theorem SquareLimit.rate_limit (hs : SquareLimit s j K) (hp : LongWave P) :
    Tendsto (fun r => (K - chi j r)/r) (𝓝[>] 0) (𝓝 σ) ↔
      Tendsto (densityRate (positiveAxis s) P) atTop (𝓝 σ) := by
  have hh (hu : UpperAt (fun r => (K - chi j r)/r)) :
      Tendsto (fun r => (K - chi j r)/r) (𝓝[>] 0) (𝓝 σ) ↔
      Tendsto (densityRate (positiveAxis s) P) atTop (𝓝 σ) := by
    rw [hs.opt_iff hu,heat_limit_iff (hs.regular hu).1]
    exact (close_limit (hs.heat_comparison hp hu)).symm
  exact ⟨fun h => (hh (bounded_of_limit h)).mp h,fun h => (hh (hs.upper_of_rate hp h)).mpr h⟩

end Pinch
