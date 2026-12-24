module

public import Pinch.Structure

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {s : ℝ → Measure ℝ} {μ : Measure ℝ} {Φ : ℝ → ℝ}
    {X a z d d₁ d₂ b A K p σ : ℝ}

lemma rpow_zero_right (hd : 0 < d) :
    Tendsto (fun p : ℝ => p^d) (𝓝[>] 0) (𝓝[>] 0) := by
  have h : Continuous (fun p : ℝ => p^d) := continuous_id.rpow_const (fun _ => Or.inr hd.le)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa [zero_rpow hd.ne'] using (h.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
    exact Real.rpow_pos_of_pos hp _

lemma ray_error_zero (hd : d < 1) :
    Tendsto (fun p : ℝ => p^(1-d)*ell (p^d)^2) (𝓝[>] 0) (𝓝 0) := by
  let x := 1-d
  have hx : 0 < x := sub_pos.mpr hd
  have ht := rpow_zero_right hx
  let b := d / x
  have h := ((((tendsto_nhdsWithin_iff.mp ht).1.mul_const ((1-b)^2)).add
    (((log_power 1).comp ht).mul_const (2*b*(1-b)))).add (((log_power 2).comp ht).mul_const (b^2)))
  simp only [zero_mul,zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
  simp only [Function.comp_apply,pow_one,ell,log_rpow hp]
  have hx' : b*x = d := div_mul_cancel₀ _ hx.ne'
  change _ = p^x * _
  rw [show 1-d*log p = 1-b+b*(1-x*log p) by linear_combination -(log p) * hx'.symm]
  ring

def ray (s : ℝ → Measure ℝ) (d p : ℝ) := chi (s p) (p^d) / p^(2-d)

lemma ray_eq (hp : 0 < p) :
    ray s d p = response μ s (p^d) p / p^d := by
  rw [ray,response_pos μ s _ hp,ward,rpow_sub hp,Real.rpow_two]
  field_simp

lemma ray_transfer (h : Spatial μ s b K) (hb : 0 < b) (hd : 0 < d) (hd' : d < 1) :
    Tendsto (fun p : ℝ => ray s d p - F μ 0 (p^d)/p^d) (𝓝[>] 0) (𝓝 0) := by
  have ht := tendsto_nhdsWithin_iff.mp (rpow_zero_right (sub_pos.mpr hd'))
  have hz := ((ray_error_zero hd').pow 2).const_mul K
  norm_num at hz
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards [ht.1.eventually_lt_const hb,(rpow_zero_right hd).eventually h,
    self_mem_nhdsWithin] with p hp' hh (hp : 0 < p)
  have hν := rpow_pos_of_pos hp d
  rw [rpow_sub hp,rpow_one] at hp'
  have hh' := (hh p (by rw [abs_of_pos hp]; exact (div_le_iff₀ hν).mp hp'.le)).2
  rw [sub_zero,Real.norm_eq_abs,ray_eq (μ:=μ) hp,← sub_div,abs_div,abs_of_pos hν]
  refine (div_le_div_of_nonneg_right hh' hν.le).trans_eq ?_
  rw [rpow_sub hp,rpow_one]
  ring

lemma ray_pinch (h : Spatial μ s b K) (hb : 0 < b) (hm : BM4 μ 0)
    (hd : 0 < d) (hd' : d < 1) : Pinched (ray s d) := by
  obtain ⟨l,u,hl,hu,he⟩ := hm
  refine ⟨l/2,u+l/2,by positivity,by positivity,?_⟩
  filter_upwards [(rpow_zero_right hd).eventually he,
    Metric.tendsto_nhds.mp (ray_transfer h hb hd hd') (l/2) (by positivity)] with p h₁ h₂
  rw [Real.dist_eq,sub_zero,abs_lt] at h₂
  constructor <;> linarith [h₁.1,h₁.2]

lemma ray_limit (h : Spatial μ s b K) (hb : 0 < b)
    (hl : Tendsto (fun ν => F μ 0 ν/ν) (𝓝[>] 0) (𝓝 σ))
    (hd : 0 < d) (hd' : d < 1) : Tendsto (ray s d) (𝓝[>] 0) (𝓝 σ) := by
  have hh := (ray_transfer h hb hd hd').add (hl.comp (rpow_zero_right hd))
  simpa only [zero_add,Function.comp_apply,sub_add_cancel] using hh

end Pinch
