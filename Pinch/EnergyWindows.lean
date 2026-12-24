module

public import Pinch.Thresholds

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {s : ℝ → Measure ℝ} {P : ℝ → ℝ} {μ j m : Measure ℝ} {K u v x r p σ : ℝ}

def bandShape (u v x : ℝ) := 1 / max u x * ramp v (v+1) x
def hardShape (u x : ℝ) := 1 / (max u x)^2

lemma bandShape_test (hu : 0 < u) (v : ℝ) : TailTest (bandShape u v) 0 := by
  constructor
  · unfold bandShape ramp
    fun_prop (disch := intro x; exact (lt_of_lt_of_le hu (le_max_left u x)).ne')
  · intro x
    unfold bandShape ramp
    positivity
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (v+1)] with x hx
  have h : v+1-x ≤ 0 := by linarith
  simp [bandShape,ramp,show v+1-v = 1 by ring,max_eq_left h]

lemma bandShape_val (hu : 0 < u) (hx : x ∈ Ioc u v) : bandShape u v x = 1/x := by
  have h := (ramp_bounds (by linarith : v < v+1) x (hu.trans hx.1)).1
  rw [indicator_of_mem (show x ∈ Ioc 0 v from ⟨hu.trans hx.1,hx.2⟩)] at h
  have he : ramp v (v+1) x = 1 := le_antisymm (min_le_left ..) h
  rw [bandShape,he,mul_one,max_eq_right hx.1.le]

lemma hardShape_test (hu : 0 < u) : TailTest (hardShape u) 1 := by
  constructor
  · unfold hardShape
    fun_prop (disch := intro x; have := lt_of_lt_of_le hu (le_max_left u x); positivity)
  · intro x; unfold hardShape; positivity
  have ht := (tendsto_pow_atTop (by decide : 2 ≠ 0) (α:=ℝ)).inv_tendsto_atTop.add_const 1
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop u] with x hx
  have := hu.trans hx
  rw [Pi.inv_apply,hardShape,max_eq_right hx.le]
  field_simp

lemma bandShape_volume (hu : 0 < u) (huv : u < v) :
    (∫ x, (Ioc u v).indicator (bandShape u v) x ∂half) = log (v/u) := by
  rw [integral_indicator measurableSet_Ioc,half,Measure.restrict_restrict_of_subset
    (show Ioc u v ⊆ Ioi 0 from fun _ h => hu.trans h.1),
    ← integral_inv_of_pos hu (hu.trans huv),intervalIntegral.integral_of_le huv.le]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  rw [bandShape_val hu hx,one_div]

lemma hardShape_volume (hu : 0 < u) :
    (∫ x, (Ici u).indicator (hardShape u) x ∂half) = 1/u := by
  rw [integral_indicator measurableSet_Ici,half,Measure.restrict_restrict_of_subset
    (show Ici u ⊆ Ioi 0 from fun _ h => hu.trans_le h),integral_Ici_eq_integral_Ioi]
  calc
    _ = ∫ x : ℝ in Ioi u, x ^ (-(2:ℝ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change hardShape u x = x ^ (-(2:ℝ))
      rw [hardShape,max_eq_right (mem_Ioi.mp hx).le,Real.rpow_neg (hu.trans hx).le,
        Real.rpow_two,one_div]
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) hu]
      norm_num [Real.rpow_neg hu.le,one_div]

lemma Inelastic.band_sample (hm : Inelastic m) (hp : 0 < p) (hu : 0 < u) (v : ℝ) (hr : 0 < r) :
    sample (atMomentum m p) r ((Ioc u v).indicator (bandShape u v)) =
      π * m.real (Ioc (u*r) (v*r)) / p^2 := by
  rw [sample,hm.convert hp,← integral_indicator_one measurableSet_Ioc,← integral_const_mul,
    ← integral_div,← integral_div]
  apply integral_congr_ae
  filter_upwards [hm.1] with x hx
  have he : x/r ∈ Ioc u v ↔ x ∈ Ioc (u*r) (v*r) := by simp [lt_div_iff₀ hr,div_le_iff₀ hr]
  by_cases h : x/r ∈ Ioc u v
  · rw [indicator_of_mem h,bandShape_val hu h,indicator_of_mem (he.mp h),Pi.one_apply]
    field_simp
  rw [indicator_of_notMem h,indicator_of_notMem (he.not.mp h)]
  simp

lemma Inelastic.hard_sample (hm : Inelastic m) (hp : 0 < p) (_hu : 0 < u) (hr : 0 < r) :
    sample (atMomentum m p) r ((Ici u).indicator (hardShape u)) =
      π/2 * (r * hardX m (u*r)/p^2) := by
  rw [sample,hm.convert hp,← integral_div,hardX,← integral_indicator measurableSet_Ici,
    ← integral_const_mul,← integral_const_mul,← integral_div,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hm.1] with x hx
  have he : x/r ∈ Ici u ↔ x ∈ Ici (u*r) := le_div_iff₀ hr
  by_cases h : x/r ∈ Ici u
  · rw [indicator_of_mem h,hardShape,max_eq_right h,indicator_of_mem (he.mp h)]
    field_simp
  rw [indicator_of_notMem h,indicator_of_notMem (he.not.mp h)]
  simp

theorem SquareLimit.energy_window (hs : SquareLimit s j K) (hp : LongWave P)
    (hg : Tendsto (fun r => (K-chi j r)/r) (𝓝[>] 0) (𝓝 σ))
    (hu : 0 < u) (huv : u < v) :
    Tendsto (fun t => (s (P t)).real (Ioc (u/t) (v/t)) / P t ^ 2)
      atTop (𝓝 (σ/π * log (v/u))) := by
  have h := hs.tracks hp.fast (bounded_of_limit hg)
  have ht := (h.band (bandShape_test hu v) (hs.strong hg) huv).div_const π
  rw [bandShape_volume hu huv,show σ*log (v/u)/π = σ/π*log (v/u) by ring] at ht
  rw [time_inv]
  refine ht.congr' ?_
  filter_upwards [hp.fast.small one_pos,self_mem_nhdsWithin] with r hh (hr : 0 < r)
  have h₁ := hs.axisSystem.1 _ hh
  have hi : Ioc (u*r) (v*r) ⊆ Ioi (0:ℝ) := fun _ hx => (mul_pos hu hr).trans hx.1
  simp only [moving,h₁.band_sample hh.1 hu v hr,div_inv_eq_mul]
  rw [positiveAxis,Measure.real,Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr hi]
  unfold Measure.real
  field_simp

theorem SquareLimit.hard_window (hs : SquareLimit s j K) (hp : LongWave P)
    (hg : Tendsto (fun r => (K-chi j r)/r) (𝓝[>] 0) (𝓝 σ)) (hu : 0 < u) :
    Tendsto (fun t => t⁻¹ * hardX (s (P t)) (u/t) / P t ^ 2)
      atTop (𝓝 (2*σ/(π*u))) := by
  have h := hs.tracks hp.fast (bounded_of_limit hg)
  have ht := (h.threshold (hardShape_test hu) (hs.strong hg) measurableSet_Ici
    Ioi_subset_Ici_self (Subset.refl (Ici u))).const_mul (2/π)
  rw [hardShape_volume hu,show 2/π*(σ*(1/u)) = 2*σ/(π*u) by ring] at ht
  rw [time_inv]
  refine ht.congr' ?_
  filter_upwards [hp.fast.small one_pos,self_mem_nhdsWithin] with r hh (hr : 0 < r)
  have h₁ := hs.axisSystem.1 _ hh
  have hi : Ici (u*r) ⊆ Ioi (0:ℝ) := fun _ hx => (mul_pos hu hr).trans_le hx
  simp only [moving,h₁.hard_sample hh.1 hu hr,div_inv_eq_mul,inv_inv]
  rw [positiveAxis,hardX,Measure.restrict_restrict_of_subset hi]
  unfold hardX
  field_simp

end Pinch
