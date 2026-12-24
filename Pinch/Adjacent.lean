module

public import Pinch.TimeMesh

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {s : ℝ → Measure ℝ} {P : ℕ → ℝ} {H Q : ℝ → ℝ} {μ j : Measure ℝ}
variable {Δ σ c K : ℝ}

def heatAt (c x : ℝ) := exp (-(c*x))

lemma heatAt_pos (hc : 0 < c) : PositiveTest (heatAt c) := by
  refine ⟨by unfold heatAt; fun_prop,?_,fun x _ => exp_pos _⟩
  have h₀ := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp (scale_top hc)
  have h₂ := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (scale_top hc)).div_const (c^2)
  have h := h₀.add h₂
  rw [zero_div,add_zero] at h
  refine h.congr' ?_
  filter_upwards with x
  simp only [Function.comp_apply,pow_zero,one_mul,heatAt]
  field_simp

lemma heatAt_sample (μ : Measure ℝ) (r c : ℝ) :
    sample μ r (heatAt c) = r⁻¹*densityTime μ (c*r⁻¹) := by
  simp only [sample,heatAt,densityTime,div_eq_inv_mul,mul_assoc]

lemma UniformSlope.heat_bound (h : UniformSlope (bulkF s H)) (hs : Densities s)
    (hp : FastPath Q) (hc : 0 < c) :
    UpperAt (fun r => r⁻¹*densityTime (moving s Q r) (c*r⁻¹)) := by
  obtain ⟨B,hB,hb⟩ := (heatAt_pos hc).upper
  obtain ⟨M,hM,hm⟩ := h.moving_upper hs hp
  have h₁ := hm _ one_pos
  simp only [one_mul] at h₁
  refine ⟨B*M,by positivity,?_⟩
  filter_upwards [hs.moving (H:=H) hp,h₁,self_mem_nhdsWithin] with r h hh (hr : 0 < r)
  rw [← heatAt_sample]
  exact (hb _ h.1 r hr).trans (mul_le_mul_of_nonneg_left hh hB.le)

def readMesh (s : ℝ → Measure ℝ) (P : ℕ → ℝ) (Δ r : ℝ) :=
  adjacent s P Δ (tick Δ r⁻¹)

lemma Densities.mesh (hs : Densities s) (hd : 0 < Δ)
    (hp : LongWave (fun t => P (tick Δ t))) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      let m := Pinch.moving s (fun r => P (tick Δ r⁻¹)) r
      r⁻¹*densityTime m (2*r⁻¹) ≤ 2*readMesh s P Δ r ∧
      |readMesh s P Δ r - densityRate s (fun t => P (tick Δ t)) r⁻¹| ≤
        5*Δ*densityTime m (r⁻¹/4) := by
  filter_upwards [hp.fast.small one_pos,heat_moving hs hp,
    tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop (2*Δ))] with r h he ht
  let n := tick Δ r⁻¹
  change 2*Δ < r⁻¹ at ht
  have hh := tick_span hd (by linarith : 0 < r⁻¹)
  have h₀ : 0 < (n:ℝ)*Δ := by unfold n; linarith [hh.2]
  obtain ⟨x,hx,heq⟩ := adjacent_witness (P:=P) hs hd h₀ h
  rw [add_mul,one_mul] at hx
  have h₁ := ((hs _ h).optics h.1).1.mesh_pair hd ht hh.1
    (by linarith [hh.2]) hx
  dsimp only [readMesh]
  rw [heq,← he,heat_optical]
  exact h₁

lemma AxisSystem.from_adjacent (h : AxisSystem s H) (hd : 0 < Δ)
    (hp : LongWave (fun t => P (tick Δ t))) (hu : UpperAt (readMesh s P Δ)) :
    UniformSlope (bulkF s H) := by
  obtain ⟨M,hM,h₁⟩ := hu
  apply h.from_sample hp.fast (heatAt_pos (by norm_num : (0:ℝ) < 2))
  refine ⟨2*M,by positivity,?_⟩
  filter_upwards [h.1.mesh hd hp,h₁] with r hr hm
  rw [heatAt_sample]
  exact hr.1.trans (mul_le_mul_of_nonneg_left hm (by norm_num))

lemma UniformSlope.adjacent_close (h : UniformSlope (bulkF s H)) (hs : Densities s)
    (hd : 0 < Δ) (hp : LongWave (fun t => P (tick Δ t))) :
    Tendsto (fun r => readMesh s P Δ r - densityRate s (fun t => P (tick Δ t)) r⁻¹)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M,hM,hm⟩ := h.heat_bound hs hp.fast (by norm_num : (0:ℝ) < 1/4)
  have ht : Tendsto (fun r => 5*Δ*(r*M)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).mul_const M).const_mul (5*Δ)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
  filter_upwards [hs.mesh hd hp,hm,self_mem_nhdsWithin] with r h hh (hr : 0 < r)
  apply h.2.trans
  rw [show 1/4*r⁻¹ = r⁻¹/4 by ring] at hh
  exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ hr).mp hh) (by positivity)

lemma Pinched.transfer {f g : ℝ → ℝ} (h : Pinched f)
    (hc : Tendsto (fun r => f r - g r) (𝓝[>] 0) (𝓝 0)) : Pinched g := by
  obtain ⟨a,b,ha,hb,hh⟩ := h
  refine ⟨a/2,b+1,by positivity,by positivity,?_⟩
  filter_upwards [hh,hc.eventually_lt_const (by linarith : 0 < a/2),
    hc.eventually_const_lt (by norm_num : (-1:ℝ) < 0)] with r h h₁ h₂
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem AxisSystem.adjacent_bounds (hs : AxisSystem s H) (hd : 0 < Δ)
    (hp : ∀ᶠ n in atTop, 0 < P n) (ht : Tendsto (fun n : ℕ => P n*n) atTop (𝓝 0)) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop,
      c ≤ adjacent s P Δ n ∧ adjacent s P Δ n ≤ C) ↔ Pinched (fun r => H r/r) := by
  have h := tick_path hd hp ht
  rw [← tick_bounds (f:=adjacent s P Δ) hd,late_inv]
  change Pinched (readMesh s P Δ) ↔ _
  have h' := (late_inv (f:=densityRate s (fun t => P (tick Δ t)))).symm.trans (hs.rate_iff h)
  constructor
  · intro hb
    exact h'.mp (hb.transfer ((hs.from_adjacent hd h hb.upper).adjacent_close hs.1 hd h))
  intro hb
  have hx := (hs.from_optics hb.upper).adjacent_close hs.1 hd h
  exact (h'.mpr hb).transfer (by simpa only [neg_zero,neg_sub] using hx.neg)

theorem SquareLimit.adjacent_limit (hs : SquareLimit s j K) (hd : 0 < Δ)
    (hp : ∀ᶠ n in atTop, 0 < P n) (ht : Tendsto (fun n : ℕ => P n*n) atTop (𝓝 0)) :
    Tendsto (fun r => (K - chi j r)/r) (𝓝[>] 0) (𝓝 σ) ↔
      Tendsto (adjacent (positiveAxis s) P Δ) atTop (𝓝 σ) := by
  have h := tick_path hd hp ht
  have hr := (hs.rate_limit (σ:=σ) h).trans time_inv
  rw [← tick_limit (f:=adjacent (positiveAxis s) P Δ) hd,time_inv]
  change _ ↔ Tendsto (readMesh (positiveAxis s) P Δ) (𝓝[>] 0) (𝓝 σ)
  have ha := hs.axisSystem
  constructor
  · intro hl
    have hh := ha.from_optics (bounded_of_limit hl)
    exact (close_limit (hh.adjacent_close ha.1 hd h)).mpr (hr.mp hl)
  intro hl
  have hh := ha.from_adjacent hd h (bounded_of_limit hl)
  exact hr.mpr ((close_limit (hh.adjacent_close ha.1 hd h)).mp hl)

end Pinch
