module

public import Pinch.TimeFilters
public import Pinch.UnitForms

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {s : ℝ → Measure ℝ} {P H f g : ℝ → ℝ} {μ j : Measure ℝ} {K r c a σ B : ℝ}

lemma UnitForm.resolvent (ho : Optical μ) (hr : 0 < r) (hb : F μ 0 r/r ≤ B) :
    UnitForm (A μ r) (B*(π/2)) := by
  refine UnitForm.integral (ho.int_kernel hr) (Eventually.of_forall fun E => (kernel_pos hr E).le)
    (z_cont.comp (continuous_id.div_const r)) (fun _ => z_mem _) ?_
  rw [slope_eq μ hr] at hb
  change J μ r ≤ B*(π/2)
  exact le_trans (le_of_eq (show J μ r = 2/π*J μ r*(π/2) by field_simp))
    (mul_le_mul_of_nonneg_right hb (by positivity))

/-- Comparison between moving finite-momentum density weights and zero-momentum optical weights
on the compactified energy axis without assuming convergence of the optical slope. -/
structure Tracks (s : ℝ → Measure ℝ) (P : ℝ → ℝ) (μ : Measure ℝ) : Prop where
  opt : Optical μ
  away : ∀ᶠ r in 𝓝[>] (0:ℝ), Optical (moving s P r)
  bound : ∃ M : ℝ, 0 < M ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
    F (moving s P r) 0 r/r ≤ M ∧ F μ 0 r/r ≤ M
  close : ∀ c : ℝ, 0 < c → Tendsto
    (fun r => F (moving s P r) 0 (c*r)/(c*r) - F μ 0 (c*r)/(c*r)) (𝓝[>] 0) (𝓝 0)

lemma UniformSlope.tracks (hu : UniformSlope (bulkF s H)) (hs : Densities s)
    (hp : FastPath P) (ho : Optical μ) (he : ∀ r, 0 < r → H r = F μ 0 r) :
    Tracks s P μ := by
  refine ⟨ho,(hs.moving (H:=H) hp).mono fun _ hh => hh.1,?_,?_⟩
  · obtain ⟨M,hM,hm⟩ := hu.moving_upper hs hp
    obtain ⟨B,hB,hb⟩ := hu.upper
    have hl := hm 1 one_pos
    simp only [one_mul] at hl
    refine ⟨max M B,by positivity,?_⟩
    filter_upwards [hl,hb,self_mem_nhdsWithin] with r hl hb (hr : 0 < r)
    rw [bulk_zero,he r hr] at hb
    exact ⟨hl.trans (le_max_left ..),hb.trans (le_max_right ..)⟩
  intro c hc
  refine (hu.moving_close hs hp hc).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [he _ (mul_pos hc hr)]

def discrepancy (s : ℝ → Measure ℝ) (P : ℝ → ℝ) (μ : Measure ℝ) (r : ℝ) (f : ℝ → ℝ) :=
  A (moving s P r) r f - A μ r f

lemma Tracks.bounded (ht : Tracks s P μ) : BddForms (discrepancy s P μ) := by
  obtain ⟨M,hm,hh⟩ := ht.bound
  refine ⟨M*(π/2)+M*(π/2),by positivity,?_⟩
  filter_upwards [hh,ht.away,self_mem_nhdsWithin] with r h ho (hr : 0 < r)
  unfold discrepancy
  simpa using (UnitForm.resolvent ho hr h.1).diff
    (UnitForm.resolvent ht.opt hr h.2) 1

lemma Tracks.resolvents (ht : Tracks s P μ) (ha : 0 < a) :
    Vanishes (discrepancy s P μ) (fun x => 1/(1+a*x)) := by
  refine ⟨continuousOn_const.div (by fun_prop) ?_,?_⟩
  · intro x hx; have := hx.1; positivity
  have h : 0 < √(1+a) := by positivity
  have hl := ((ht.close _ h).const_mul (π/2)).div_const (√(1+a))
  rw [mul_zero,zero_div] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [discrepancy,resolvent_eq _ hr ha,resolvent_eq _ hr ha,
    slope_eq _ (mul_pos h hr),slope_eq _ (mul_pos h hr)]
  field_simp

theorem Tracks.compare (ht : Tracks s P μ) (hf : ContinuousOn f (Icc 0 1)) :
    Tendsto (fun r => A (moving s P r) r f - A μ r f) (𝓝[>] 0) (𝓝 0) :=
  (Vanishes.polynomial ht.bounded
    (fun n => (Vanishes.powers ht.bounded (fun _ ha => ht.resolvents ha) n).1) hf).2

theorem Tracks.samples (ht : Tracks s P μ) (hg : Continuous g)
    (hl : Tendsto (fun u => (1+u^2)*g u) atTop (𝓝 0)) :
    Tendsto (fun r => sample (moving s P r) r g - sample μ r g) (𝓝[>] 0) (𝓝 0) := by
  refine (ht.compare (continuous_lift hg hl)).congr' ?_
  filter_upwards [ht.away,self_mem_nhdsWithin] with r ho (hr : 0 < r)
  rw [A_lift ho.1 _ hr,A_lift ht.opt.1 _ hr]
  rfl

theorem Tracks.limit (ht : Tracks s P μ) (hf : ContinuousOn f (Icc 0 1))
    (hs : Tendsto (fun r => F μ 0 r/r) (𝓝[>] 0) (𝓝 σ)) :
    Tendsto (fun r => A (moving s P r) r f) (𝓝[>] 0) (𝓝 (σ*A half 1 f)) := by
  simpa using (ht.compare hf).add (test_limit ht.opt (slope_limit_iff.mp hs) hf).2

theorem Tracks.weak (ht : Tracks s P μ) (hg : Continuous g)
    (hl : Tendsto (fun u => (1+u^2)*g u) atTop (𝓝 0))
    (hs : Tendsto (fun r => F μ 0 r/r) (𝓝[>] 0) (𝓝 σ)) :
    Tendsto (fun r => sample (moving s P r) r g) (𝓝[>] 0)
      (𝓝 (σ * ∫ u, g u ∂half)) := by
  simpa [sample,half] using (ht.samples hg hl).add (weak_limit ht.opt (slope_limit_iff.mp hs) hg hl)

lemma SquareLimit.tracks (hs : SquareLimit s j K) (hp : FastPath P)
    (hu : UpperAt (fun r => (K - chi j r)/r)) :
    Tracks (positiveAxis s) P (absorption (j.restrict (Ioi 0))) := by
  obtain ⟨ho,_,_,_,he⟩ := hs.regular hu
  exact (hs.axisSystem.from_optics hu).tracks hs.axisSystem.1 hp ho he

lemma SquareLimit.strong (hs : SquareLimit s j K)
    (h : Tendsto (fun r => (K-chi j r)/r) (𝓝[>] 0) (𝓝 σ)) :
    Tendsto (fun r => F (absorption (j.restrict (Ioi 0))) 0 r/r) (𝓝[>] 0) (𝓝 σ) := by
  obtain ⟨_,_,_,_,he⟩ := hs.regular (bounded_of_limit h)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [he _ hr]

theorem SquareLimit.ratio_comparison (hs : SquareLimit s j K) (hp : LongWave P) (ha : 1 < a)
    (hu : UpperAt (fun r => (K - chi j r)/r)) :
    Tendsto (fun t => densityRatio (positiveAxis s) P a t -
      opticalRatio (absorption (j.restrict (Ioi 0))) a t) atTop (𝓝 0) := by
  have ht := hs.tracks hp.fast hu
  rw [time_inv]
  refine (ht.samples (ratio_positive ha).1 (ratio_positive ha).2.1).congr' ?_
  filter_upwards [ratio_moving hs.axisSystem.1 hp ha,self_mem_nhdsWithin] with r h (hr : 0 < r)
  rw [ratio_optical ht.opt ha hr, h]

theorem SquareLimit.heat_comparison (hs : SquareLimit s j K) (hp : LongWave P)
    (hu : UpperAt (fun r => (K - chi j r)/r)) :
    Tendsto (fun t => densityRate (positiveAxis s) P t -
      t*densityTime (absorption (j.restrict (Ioi 0))) t) atTop (𝓝 0) := by
  have ht := hs.tracks hp.fast hu
  rw [time_inv]
  refine (ht.samples heat_positive.1 heat_positive.2.1).congr' ?_
  filter_upwards [heat_moving hs.axisSystem.1 hp] with r h
  rw [h, heat_optical]

end Pinch
