module

public import Pinch.Structure

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {μ : Measure ℝ} {s : ℝ → Measure ℝ} {a A K C ν p b : ℝ}

lemma ward_limit (hs : Densities s) (ha : 0 < a) (h : Spatial μ s a K) (hb : BM4 μ 0) :
    ∀ᶠ ν in 𝓝[>] (0 : ℝ), Tendsto (fun p => ward (s p) p ν) (𝓝[>] 0) (𝓝 (F μ 0 ν)) ∧
      0 < F μ 0 ν ∧ (↑(F μ 0 ν) : EReal) ≤
        liminf (fun p => (↑(m1 (s p)/p^2) : EReal)) (𝓝[>] (0:ℝ)) := by
  obtain ⟨c,C,hc,_,hu⟩ := hb
  filter_upwards [h,hu,self_mem_nhdsWithin] with ν h h' (hn : 0 < ν)
  have ht : Tendsto (fun p => ward (s p) p ν) (𝓝[>] 0) (𝓝 (F μ 0 ν)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have ht : Tendsto (fun p : ℝ => K*p^2*ell ν ^ 4/ν) (𝓝[>] 0) (𝓝 0) := by
      have hh : Continuous (fun p : ℝ => K*p^2*ell ν ^ 4/ν) := by fun_prop
      simpa using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht
    filter_upwards [Ioo_mem_nhdsGT (mul_pos ha hn)] with p hp
    have hi := (h p (by rw [abs_of_pos hp.1]; exact hp.2.le)).2
    rwa [Real.dist_eq,← response_pos μ s _ hp.1]
  refine ⟨ht,(mul_pos hc hn).trans_le ((le_div_iff₀ hn).mp h'.1),ereal_lower fun d hd => ?_⟩
  filter_upwards [ht.eventually_const_lt hd,Ioo_mem_nhdsGT one_pos] with p hp hp'
  exact hp.le.trans ((hs _ ⟨hp'.1,hp'.2.le⟩).bounds hp'.1.ne' hn).2

lemma probe_at_width (ha : 0 < a) (hk : 0 < K) (h : Spatial μ s a K)
    (hu : ∀ᶠ ν in 𝓝[>] (0:ℝ), F μ 0 ν/ν ≤ C) :
    ∀ᶠ p in 𝓝[>] (0:ℝ), ward (s p) p (width p) ≤ (C+K)*width p := by
  have hv := tendsto_nhdsWithin_iff.mp width_zero
  filter_upwards [width_zero.eventually h,width_zero.eventually hu,cutoff_in_cone ha,
    Ioo_mem_nhdsGT one_pos, hv.1.eventually_lt_const one_pos] with p h' hu' hc hp hv'
  have he := width_lo hp.1 hp.2.le
  have hw := hp.1.trans_le he
  have herr := (h' p (by rw [abs_of_pos hp.1]; exact hc.1)).2
  rw [response_pos μ s _ hp.1] at herr
  have hb := calc
    K*p^2*ell (width p)^4 / width p ≤ K*p^2*ell p^4 / width p := by
      have h₁ := zero_le_one.trans (ell_one hv'.le hw)
      have h₂ := ell_anti hp.1 he
      gcongr
    _ = K*width p := by
      rw [div_eq_iff hw.ne']
      unfold width
      ring
  linarith [(abs_le.mp herr).2,(div_le_iff₀ hw).mp hu']

lemma hard_at_width (hs : Densities s) (ha : 0 < a) (hk : 0 < K) (h : Spatial μ s a K)
    (hu : ∀ᶠ ν in 𝓝[>] (0:ℝ), F μ 0 ν/ν ≤ C) :
    ∀ᶠ p in 𝓝[>] (0:ℝ), ∀ b : ℝ, 0 < b →
    0 ≤ hardX (s p) b ∧ hardX (s p) b ≤ (C+K)*(p^3*ell p^2/b^2+p/ell p^2) := by
  filter_upwards [probe_at_width ha hk h hu,Ioo_mem_nhdsGT one_pos] with p hp h₀
  intro b hb
  have h₁ := h₀.1
  have he : 0 < ell p := zero_lt_one.trans_le (ell_one h₀.2.le h₁)
  obtain ⟨h₃,h₄⟩ := hard_bound (hs p ⟨h₁,h₀.2.le⟩) h₁.ne'
    (h₁.trans_le (width_lo h₁ h₀.2.le)) hb
  refine ⟨h₃,(h₄.trans (mul_le_mul_of_nonneg_left hp (by positivity))).trans_eq ?_⟩
  unfold width
  field_simp

theorem hard_zero (hs : Densities s) (ha : 0 < a) (hk : 0 < K) (h : Spatial μ s a K)
    (hb : BM4 μ 0) {b : ℝ → ℝ}
    (hb' : Tendsto (fun p => b p / (p * √p * ell p)) (𝓝[>] 0) atTop) :
    Tendsto (fun p => hardX (s p) (b p)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_,C,_,hC,hu⟩ := hb
  have ht := hard_at_width hs ha hk h (hu.mono fun _ hh => hh.2)
  have ha' : Tendsto (fun p : ℝ => p / ell p ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [div_eq_mul_inv,zero_mul,Pi.inv_apply,Function.comp_apply] using
      hh.mul
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp ell_top).inv_tendsto_atTop
  have hlim := (((hb'.inv_tendsto_atTop.pow 2).add ha').const_mul (C+K))
  norm_num at hlim
  have h₀ : ∀ᶠ p in 𝓝[>] (0:ℝ), 0 ≤ hardX (s p) (b p) ∧
      hardX (s p) (b p) ≤ (C+K)*((p * √p * ell p / b p)^2+p/ell p^2) := by
    filter_upwards [ht,Ioo_mem_nhdsGT one_pos,hb'.eventually (eventually_gt_atTop 0)] with p h hp hb
    have hp' := hp.1
    have he : 0 < ell p := zero_lt_one.trans_le (ell_one hp.2.le hp')
    have hb₀ := (lt_div_iff₀ (by positivity : 0 < p * √p * ell p)).mp hb
    rw [zero_mul] at hb₀
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt hp'.le,← pow_succ]
    exact h _ hb₀
  exact squeeze_zero' (h₀.mono fun _ hh => hh.1) (h₀.mono fun _ hh => hh.2) hlim

lemma static_split {m : Measure ℝ} (h : Inelastic m) (hi : Integrable (fun E => 1/E) m)
    (b : ℝ) : staticX m = hardX m b + 2 * ∫ E in Ioo 0 b, 1/E ∂m := by
  have ha := integral_add_compl (s:=Ici b) measurableSet_Ici hi
  have hh : (Ici b)ᶜ =ᵐ[m] Ioo 0 b := by
    filter_upwards [h.1] with E he
    simp [he]
  rw [setIntegral_congr_set hh] at ha
  unfold hardX staticX
  linarith

theorem soft_lower (hs : Densities s) (ha : 0 < a) (hk : 0 < K) (h : Spatial μ s a K)
    (hb : BM4 μ 0) {b : ℝ → ℝ}
    (hb' : Tendsto (fun p => b p / (p * √p * ell p)) (𝓝[>] 0) atTop)
    {c : ℝ} (hc : 0 < c)
    (hi : ∀ᶠ p in 𝓝[>] (0:ℝ), Integrable (fun E => 1/E) (s p) ∧ c ≤ staticX (s p)) :
    ∀ᶠ p in 𝓝[>] (0:ℝ), c/2 ≤ 2 * ∫ E in Ioo 0 (b p), 1/E ∂s p := by
  filter_upwards [Ioo_mem_nhdsGT one_pos,hi,
    (hard_zero hs ha hk h hb hb').eventually_lt_const (by positivity : 0 < c/2)] with p hp hh ht
  linarith [hh.2, static_split (hs p ⟨hp.1,hp.2.le⟩) hh.1 (b p)]

end Pinch
