module

public import Pinch.CutBoxResponse

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Metric

/-- Nonzero momenta use the Ward identity. The contact at p = 0 is retained. -/
def bulkF (s : ℝ → Measure ℝ) (J : ℝ → ℝ) (ν p : ℝ) :=
  if p = 0 then J ν else ward (s p) p ν

lemma bulk_zero (s : ℝ → Measure ℝ) (J : ℝ → ℝ) (ν : ℝ) :
    bulkF s J ν 0 = J ν := by simp [bulkF]

lemma bulk_pos (s : ℝ → Measure ℝ) (J : ℝ → ℝ) (ν : ℝ) {p : ℝ} (hp : 0 < p) :
    bulkF s J ν p = ward (s p) p ν := by simp [bulkF,hp.ne']

variable {s : ℝ → Measure ℝ} {j : Measure ℝ} {K a b C v ν R : ℝ}

lemma ClosedSystem.moment (h : ClosedSystem s j K a C v) (ha : 0 < a) (hC : 0 < C)
    (hv : 0 < v) :
    ∀ p ∈ Ioc (0:ℝ) 1, Inelastic (positiveAxis s p) ∧ m1 (positiveAxis s p) ≤ C^2*p^2 := by
  obtain ⟨G,S,J,k,V,_,ht,hk,hj,hg⟩ := h
  obtain ⟨ν,hν,hν',h₁⟩ : ∃ ν : ℝ, 0 < ν ∧ ν ≤ min 1 (2*v) ∧ 2*a*ν ≤ 1 := by
    let b := min (min 1 (2*v)) (1/(2*a))
    refine ⟨b,by unfold b; positivity,min_le_left ..,?_⟩
    rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  choose f hf using fun n => (ht n).extend ha hC hν (le_min_iff.mp hν').1
    (le_min_iff.mp hν').2 h₁
  intro p hp
  obtain ⟨q,hq,hqt,hs⟩ := hg p hp.1.ne' (by rw [abs_of_pos hp.1]; exact hp.2)
  rw [abs_of_pos hp.1] at hs
  refine spectral_moment hs hqt ?_
  filter_upwards [hq,hqt.eventually_ne hp.1.ne'] with n hq' hne
  have hm := (hf n).2.2.2 _ hq' hne
  exact ⟨hm.1,hm.2.1⟩

lemma ClosedSystem.axis (h : ClosedSystem s j K a C v) (ha : 0 < a) (hC : 0 < C)
    (hn : 0 < ν) (hn' : ν ≤ 1) (hv : ν ≤ 2*v) (h₁ : 2*a*ν ≤ 1) :
    Tendsto (fun p => ward (positiveAxis s p) p ν) (𝓝[>] 0) (𝓝 (K - chi j ν)) := by
  obtain ⟨G,S,J,k,V,_,ht,hk,hj,hg⟩ := h
  choose f hf using fun n => (ht n).extend ha hC hn hn' hv h₁
  obtain ⟨g,hd,_,hr⟩ := disk_compactness (fun n => (hf n).1.differentiableOn)
    (fun n => (hf n).2.1)
  have hν : 0 < a*ν := by positivity
  have h0 : (0:ℂ) ∈ ball (0:ℂ) (2*a*ν) := mem_ball_self (by positivity)
  have hzero : g 0 = ↑(K - chi j ν) := by
    rw [← chi_restrict hj.2.1]
    apply hr _ h0 (fun _ => 0) _ (by simp)
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (hk.sub (chi_weak hj.2.1 hj.2.2 hn))).congr' (.of_forall fun n => (hf n).2.2.1.symm)
  have ht0 : ContinuousAt (fun p : ℝ => (g p).re) 0 := by
    have hc : ContinuousAt g (↑(0:ℝ)) := by
      rw [Complex.ofReal_zero]
      exact (hd.differentiableAt (isOpen_ball.mem_nhds h0)).continuousAt
    exact Complex.continuous_re.continuousAt.comp (hc.comp Complex.continuous_ofReal.continuousAt)
  have hh := ht0.continuousWithinAt (s:=Ioi (0:ℝ))
  rw [ContinuousWithinAt,Complex.ofReal_zero,hzero,Complex.ofReal_re] at hh
  refine hh.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hν] with p hp
  have hpt : (p:ℂ) ∈ ball (0:ℂ) (2*a*ν) := by
    rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg hp.1.le]
    linarith [hp.2]
  obtain ⟨q,hq,hqt,hs⟩ := hg p hp.1.ne' (by rw [abs_of_pos hp.1]; linarith [hp.2])
  have he : g p = ↑(ward (positiveAxis s |p|) |p| ν) := by
    refine hr _ hpt (fun n => ↑(q n)) _ (Complex.continuous_ofReal.continuousAt.tendsto.comp hqt) ?_
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (spectral_ward hs hqt hp.1.ne' hn)).congr' ?_
    filter_upwards [hq,hqt.eventually_ne hp.1.ne'] with n hq' hne
    exact ((hf n).2.2.2 _ hq' hne).2.2.symm
  rw [abs_of_pos hp.1] at he
  rw [he, Complex.ofReal_re]

end Pinch
