module

public import Pinch.Probes

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {s : ℝ → Measure ℝ} {j : Measure ℝ} {K : ℝ} {b : ℝ → ℝ}

lemma SquareLimit.ward_all (h : SquareLimit s j K)
    (hu : UpperAt (fun ν => (K-chi j ν)/ν)) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ p in 𝓝[>] (0:ℝ), ∀ ν : ℝ, 0 < ν →
      ward (positiveAxis s p) p ν ≤ L*(ν+p) := by
  obtain ⟨d,M,_,hd,hd',hm,_,hw⟩ := h.axisSystem.from_optics hu
  obtain ⟨δ,he,hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hw
  change 0 < δ at he
  obtain ⟨_,C,_,ha,hC,hv,hc⟩ := h.toClosed
  have hh := hc.moment ha hC hv
  let L := max M (C^2/δ)
  have hm' : M ≤ L := le_max_left ..
  have hC' : C^2 ≤ L*δ := (div_le_iff₀ he).mp (le_max_right ..)
  have hl := hm.trans_le hm'
  refine ⟨L,hl,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hd] with p hp
  have hp₀ := hp.1
  intro ν hn
  rcases lt_or_ge ν δ with hn'|hn'
  · have h₂ := (hδ (show ν ∈ Ioo (0:ℝ) δ from ⟨hn,hn'⟩) p ⟨hp₀.le,hp.2.le⟩).2.1
    rw [bulk_pos _ _ _ hp₀] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_right hm' (by positivity))
  obtain ⟨hi,h₁⟩ := hh p ⟨hp₀,hp.2.le.trans hd'⟩
  exact (hi.bounds hp₀.ne' hn).2.trans (((div_le_iff₀ (by positivity)).mpr h₁).trans
    (hC'.trans (mul_le_mul_of_nonneg_left (by linarith) hl.le)))

theorem SquareLimit.hard_scale (h : SquareLimit s j K)
    (hu : UpperAt (fun ν => (K-chi j ν)/ν)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ p in 𝓝[>] (0:ℝ), ∀ b : ℝ, 0 < b →
      0 ≤ hardX (positiveAxis s p) b ∧
      hardX (positiveAxis s p) b ≤ B*(p^2/b + p^3/b^2) := by
  obtain ⟨L,hl,hL⟩ := h.ward_all hu
  refine ⟨2*L,by positivity,?_⟩
  filter_upwards [hL,Ioo_mem_nhdsGT one_pos] with p hh hp
  intro b hb
  obtain ⟨h₁,h₂⟩ := hard_bound (h.axisSystem.1 p ⟨hp.1,hp.2.le⟩) hp.1.ne' hb hb
  refine ⟨h₁,(h₂.trans (mul_le_mul_of_nonneg_left (hh b hb) (by positivity))).trans_eq ?_⟩
  field_simp
  ring

theorem SquareLimit.hard_zero (h : SquareLimit s j K)
    (hu : UpperAt (fun ν => (K-chi j ν)/ν))
    (hb : Tendsto (fun p => b p / (p * √p)) (𝓝[>] 0) atTop) :
    Tendsto (fun p => hardX (positiveAxis s p) (b p)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B,hB,h₁⟩ := h.hard_scale hu
  have ht : Tendsto (fun p : ℝ => √p) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).sqrt
  have h₂ := hb.inv_tendsto_atTop
  have hlim := (((ht.mul h₂).add (h₂.pow 2)).const_mul B)
  norm_num at hlim
  have h₀ : ∀ᶠ p in 𝓝[>] (0:ℝ), 0 ≤ hardX (positiveAxis s p) (b p) ∧
      hardX (positiveAxis s p) (b p) ≤ B*(√p*(p*√p/b p)+(p*√p/b p)^2) := by
    filter_upwards [h₁,self_mem_nhdsWithin,hb.eventually (eventually_gt_atTop 0)]
      with p hh (hp : 0 < p) hb'
    have hb₀ := (lt_div_iff₀ (by positivity : 0 < p * √p)).mp hb'
    rw [zero_mul] at hb₀
    rw [← mul_div_assoc,show √p*(p*√p) = p^2 by
      rw [mul_left_comm,← sq,Real.sq_sqrt hp.le,sq],div_pow,mul_pow,Real.sq_sqrt hp.le,← pow_succ]
    exact hh _ hb₀
  exact squeeze_zero' (h₀.mono fun _ hh => hh.1) (h₀.mono fun _ hh => hh.2) hlim

end Pinch
