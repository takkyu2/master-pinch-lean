module

public import Pinch.Torus

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Metric

variable {s : ℝ → Measure ℝ} {j μ : Measure ℝ} {K a C v ν : ℝ}

lemma spectral_moment {M : ℕ → Measure ℝ} {q : ℕ → ℝ} {p : ℝ}
    (h : SpectralLimit M j) (hp : Tendsto q atTop (𝓝 p))
    (hf : ∀ᶠ n in atTop, Inelastic (M n) ∧ m1 (M n) ≤ C^2 * (q n)^2) :
    Inelastic (j.restrict (Ioi 0)) ∧ m1 (j.restrict (Ioi 0)) ≤ C^2*p^2 := by
  have := h.1
  exact energy_weak h.2.1 (sq_nonneg _) hf hp h.2.2

lemma spectral_ward {M : ℕ → Measure ℝ} {q : ℕ → ℝ} {p : ℝ}
    (h : SpectralLimit M j) (hp : Tendsto q atTop (𝓝 p)) (hp' : p ≠ 0) (hn : 0 < ν) :
    Tendsto (fun n => ward (M n) (q n) ν) atTop
      (𝓝 (ward (j.restrict (Ioi 0)) |p| ν)) := by
  unfold ward
  rw [sq_abs]
  exact ((chi_weak h.2.1 h.2.2 hn).const_mul (ν^2)).div (hp.pow 2) (pow_ne_zero 2 hp')

lemma closed_at (h : ClosedSystem s j K a C v) (ha : 0 < a) (hC : 0 < C)
    (hn : 0 < ν) (hn' : ν ≤ 1) (hv : ν ≤ 2*v) (h₁ : 2*a*ν ≤ 1)
    (hmatch : K-chi (j.restrict (Ioi 0)) ν = F μ 0 ν) :
    OnDisk μ (positiveAxis s) a (C^2+2*C^3/a^2) ν ∧
    ∀ p ∈ Ioc (0:ℝ) 1, Inelastic (positiveAxis s p) ∧ m1 (positiveAxis s p) ≤ C^2*p^2 := by
  obtain ⟨G,S,J,k,V,_,ht,hk,hj,hg⟩ := h
  choose f hf using fun n => (ht n).extend ha hC hn hn' hv h₁
  obtain ⟨g,hd,hb,hr⟩ := disk_compactness (fun n => (hf n).1.differentiableOn)
    (fun n => (hf n).2.1)
  have hν : a*ν < 1 := by nlinarith
  constructor
  · apply make_disk ha hn hd hb
    intro p hp
    have hpt : (p:ℂ) ∈ ball (0:ℂ) (2*a*ν) := by
      rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
      nlinarith
    rcases eq_or_ne p 0 with rfl|hp'
    · rw [response_zero,← hmatch]
      refine (hr _ hpt (fun _ => 0) _ (by simp) ?_).symm
      have hu := hk.sub (chi_weak hj.2.1 hj.2.2 hn)
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hu).congr'
        (.of_forall fun n => (hf n).2.2.1.symm)
    obtain ⟨q,hq,hqt,hs⟩ := hg p hp' (hp.trans hν.le)
    simp only [response,hp',↓reduceIte]
    refine (hr _ hpt (fun n => ↑(q n)) _
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hqt) ?_).symm
    have hu := spectral_ward hs hqt hp' hn
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hu).congr' ?_
    filter_upwards [hq,hqt.eventually_ne hp'] with n hq' hne
    exact ((hf n).2.2.2 _ hq' hne).2.2.symm
  intro p hp
  obtain ⟨q,hq,hqt,hs⟩ := hg p hp.1.ne' (by rw [abs_of_pos hp.1]; exact hp.2)
  rw [abs_of_pos hp.1] at hs
  refine spectral_moment hs hqt ?_
  filter_upwards [hq,hqt.eventually_ne hp.1.ne'] with n hq' hne
  have hm := (hf n).2.2.2 _ hq' hne
  exact ⟨hm.1,hm.2.1⟩

theorem from_boxes (h : ClosedSystem s j K a C v) (ha : 0 < a) (hC : 0 < C)
    (hv : 0 < v) (hb : Pinched (fun ν => (K-chi j ν)/ν)) :
    let J := j.restrict (Ioi 0)
    let m := absorption J
    Optical m ∧ IsFiniteMeasure m ∧ K = staticX J ∧ BM4 m 0 ∧
    (∀ ν : ℝ, 0 < ν → K-chi j ν = F m 0 ν) ∧
    Densities (positiveAxis s) ∧
    (∀ p ∈ Ioc (0:ℝ) 1, m1 (positiveAxis s p) ≤ C^2*p^2) ∧
    LocalDisk m (positiveAxis s) a (C^2+2*C^3/a^2) := by
  have hj : IsFiniteMeasure j ∧ (∀ᵐ E ∂j, 0 ≤ E) := by
    obtain ⟨_,_,_,_,_,_,_,_,hj,_⟩ := h
    exact ⟨hj.1,hj.2.1⟩
  have := hj.1
  intro J m
  have he (ν) : chi J ν = chi j ν := chi_restrict hj.2 ν
  have hbj : Pinched (fun ν => (K-chi J ν)/ν) := by simp_rw [he]; exact hb
  obtain ⟨ho,hm,hi,hk,hb'⟩ := kubo_BM (j:=J) (ae_restrict_mem measurableSet_Ioi) hbj
  have hmatch (ν : ℝ) (hn : 0 < ν) : K - chi J ν = F m 0 ν := by
    rw [kubo_algebra (ae_restrict_mem measurableSet_Ioi) hi K hn,sub_eq_zero.mpr hk]
  have hh : ∀ᶠ ν in 𝓝[>] (0:ℝ), OnDisk m (positiveAxis s) a (C^2+2*C^3/a^2) ν ∧
      ∀ p ∈ Ioc (0:ℝ) 1, Inelastic (positiveAxis s p) ∧ m1 (positiveAxis s p) ≤ C^2*p^2 := by
    filter_upwards [Ioo_mem_nhdsGT one_pos,Ioo_mem_nhdsGT (by positivity : 0 < 2*v),
      Ioo_mem_nhdsGT (by positivity : 0 < 1/(2*a))] with ν hn hv' h₁
    have hsmall : 2*a*ν ≤ 1 := by
      rw [mul_comm]
      exact ((lt_div_iff₀ (by positivity : 0 < 2*a)).mp h₁.2).le
    exact closed_at h ha hC hn.1 hn.2.le hv'.2.le hsmall (hmatch _ hn.1)
  obtain ⟨_,_,hs⟩ := hh.exists
  exact ⟨ho,hm,hk,hb',fun ν hn => by rw [← he]; exact hmatch ν hn,
    fun p hp => (hs p hp).1,fun p hp => (hs p hp).2,hh.mono fun _ hx => hx.1⟩

end Pinch
