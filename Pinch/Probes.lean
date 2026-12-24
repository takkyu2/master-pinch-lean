module

public import Pinch.Propagation
public import Pinch.Kubo
public import Pinch.SquareLimit

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {Y : ℝ → ℝ → ℝ} {s : ℝ → Measure ℝ} {P H f g : ℝ → ℝ}
variable {μ j : Measure ℝ} {c d r p K σ : ℝ}

def FastPath (P : ℝ → ℝ) :=
  (∀ᶠ r in 𝓝[>] (0:ℝ), 0 < P r) ∧ Tendsto (fun r => P r/r) (𝓝[>] 0) (𝓝 0)

lemma LongWave.fast (hp : LongWave P) : FastPath (fun r => P r⁻¹) :=
  ⟨tendsto_inv_nhdsGT_zero.eventually hp.1,
    by simpa [Function.comp_def,div_eq_mul_inv] using hp.2.comp tendsto_inv_nhdsGT_zero⟩

lemma FastPath.small (hp : FastPath P) (hd : 0 < d) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), P r ∈ Ioc 0 d := by
  filter_upwards [hp.1,hp.2.eventually_lt_const one_pos,Ioo_mem_nhdsGT hd] with r h₁ h₂ hr
  exact ⟨h₁,by linarith [(div_lt_iff₀ hr.1).mp h₂,hr.2]⟩

lemma late_inv : LateBounds f ↔ Pinched (fun r => f r⁻¹) := by
  constructor
  · rintro ⟨c,C,hc,hC,h⟩
    exact ⟨c,C,hc,hC,tendsto_inv_nhdsGT_zero.eventually h⟩
  · rintro ⟨c,C,hc,hC,h⟩
    refine ⟨c,C,hc,hC,?_⟩
    simpa using tendsto_inv_atTop_nhdsGT_zero.eventually h

lemma time_inv : Tendsto f atTop (𝓝 σ) ↔
    Tendsto (fun r => f r⁻¹) (𝓝[>] (0:ℝ)) (𝓝 σ) :=
  ⟨fun h => h.comp tendsto_inv_nhdsGT_zero,fun h => by
    simpa [Function.comp_def] using h.comp tendsto_inv_atTop_nhdsGT_zero⟩

lemma bounded_of_limit (h : Tendsto f (𝓝[>] 0) (𝓝 σ)) : UpperAt f :=
  ⟨|σ|+1,by positivity,(h.eventually_lt_const (by linarith [le_abs_self σ] : σ < |σ|+1)).mono
    fun _ h => h.le⟩

lemma Pinched.upper (h : Pinched f) : UpperAt f := by
  obtain ⟨_,C,_,hC,h⟩ := h
  exact ⟨C,hC,h.mono fun _ hh => hh.2⟩

lemma UpperAt.congr (h : UpperAt f) (he : f =ᶠ[𝓝[>] 0] g) : UpperAt g := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,he] with r hu he
  rwa [← he]

lemma Pinched.congr (h : Pinched f) (he : f =ᶠ[𝓝[>] 0] g) : Pinched g := by
  obtain ⟨c,C,hc,hC,h⟩ := h
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [h,he] with r hu he
  rwa [← he]

lemma AxisSystem.positive (h : AxisSystem s H) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ H r := by
  obtain ⟨_,d,_,hd,_,_,h⟩ := h
  filter_upwards [h] with r hr
  simpa [bulk_zero] using (hr.1 0 ⟨le_rfl,hd.le⟩).1

lemma AxisSystem.from_optics (h : AxisSystem s H) (hu : UpperAt (fun r => H r/r)) :
    UniformSlope (bulkF s H) := by
  obtain ⟨C,hC,hu⟩ := hu
  apply h.propagate
  refine ⟨C,fun _ => 0,hC,by simp,?_⟩
  filter_upwards [hu,self_mem_nhdsWithin,(T_mul (by norm_num : (0:ℝ)<64)).eventually h.positive]
    with r hu (hr : 0 < r) hp
  simp only [bulk_zero]
  exact ⟨le_rfl,((div_le_iff₀ hr).mp hu).trans (le_add_of_nonneg_right (by positivity))⟩

lemma UniformSlope.upper (hu : UniformSlope Y) : UpperAt (fun r => Y r 0/r) := by
  obtain ⟨d,M,_,hd,_,hm,_,hu⟩ := hu
  refine ⟨M,hm,?_⟩
  filter_upwards [hu,self_mem_nhdsWithin] with r hu (hr : 0 < r)
  exact (div_le_iff₀ hr).mpr (by simpa using (hu 0 ⟨le_rfl,hd.le⟩).2.1)

lemma UniformSlope.transport (hu : UniformSlope Y) (hp : FastPath P) (hc : 0 < c) :
    Tendsto (fun r => Y (c*r) (P r)/(c*r) - Y (c*r) 0/(c*r)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨d,M,K,hd,_,_,hk,hu⟩ := hu
  have ht : Tendsto (fun r => K/c^2 * (P r/r)^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hp.2.pow 2).const_mul (K/c^2)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun r => abs_nonneg _) ?_ ht
  filter_upwards [(T_mul hc).eventually hu,hp.small hd,self_mem_nhdsWithin] with r hh h (hr : 0 < r)
  simp only [Function.comp_apply]
  rw [← sub_div,abs_div,abs_of_pos (mul_pos hc hr)]
  exact (div_le_div_of_nonneg_right (hh (P r) ⟨h.1.le,h.2⟩).2.2
    (by positivity)).trans_eq (by ring)

lemma SquareLimit.axisSystem (h : SquareLimit s j K) :
    AxisSystem (positiveAxis s) (fun ν => K - chi j ν) := by
  obtain ⟨_,_,_,ha,hC,hv,hh⟩ := h.toClosed
  exact hh.axisSystem ha hC hv

lemma SquareLimit.regular (h : SquareLimit s j K)
    (hu : UpperAt (fun ν => (K - chi j ν)/ν)) :
    let j' := j.restrict (Ioi 0)
    Optical (absorption j') ∧ IsFiniteMeasure (absorption j') ∧
    Integrable (fun E => 1/E) j' ∧ K = staticX j' ∧
    ∀ ν : ℝ, 0 < ν → K - chi j ν = F (absorption j') 0 ν := by
  have hp := h.axisSystem.positive
  obtain ⟨_,_,_,_,_,_,hc⟩ := h.toClosed
  obtain ⟨_,_,_,_,_,_,_,_,hj,_⟩ := hc
  have := hj.1
  let m := j.restrict (Ioi 0)
  have hm : ∀ᵐ E ∂m, 0 < E := ae_restrict_mem measurableSet_Ioi
  have he (ν) : chi m ν = chi j ν := chi_restrict hj.2.1 ν
  have hpass : ∀ᶠ ν in 𝓝[>] (0:ℝ), chi m ν ≤ K := by
    filter_upwards [hp] with ν hp
    rw [he]; exact sub_nonneg.mp hp
  obtain ⟨hi,hk⟩ := passivity hm hpass
  obtain ⟨ho,hf⟩ := absorption_regular hm hi
  have heq (ν) (hn : 0 < ν) : K - chi j ν = F (absorption m) (K-staticX m) ν := by
    rw [← he,kubo_algebra hm hi K hn]
  obtain ⟨C,_,hu⟩ := hu
  have h₀ : K - staticX m ≤ 0 := by
    have ht : Tendsto (fun ν : ℝ => C*ν) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto (fun ν : ℝ => ν) (𝓝[>] 0) (𝓝 0) from
        nhdsWithin_le_nhds).const_mul C
    apply ge_of_tendsto ht
    filter_upwards [hu,self_mem_nhdsWithin] with r h (hr : 0 < r)
    rw [heq r hr] at h
    exact (D_le _ _ hr).trans ((div_le_iff₀ hr).mp h)
  have he₀ := le_antisymm h₀ (sub_nonneg.mpr hk)
  rw [he₀] at heq
  exact ⟨ho,hf,hi,sub_eq_zero.mp he₀,heq⟩

end Pinch
