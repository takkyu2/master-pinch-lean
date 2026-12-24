module

public import Pinch.Continuum

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Metric

def ShortApprox (Y : ℝ → ℝ → ℝ) (d B ν R : ℝ) :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (closedBall 0 d) ∧
    (∀ z, f (-z) = f z) ∧
    (∀ z : ℂ, ‖z‖ ≤ d → ‖f z‖ ≤ B * exp (2*(R/ν))) ∧
    ∀ p ∈ Icc 0 d, ‖f p - ↑(Y ν p)‖ ≤ ripple R * Y ν p

/-- Uniform real-axis response bound paired with a family of even analytic approximations
on a fixed-radius complex momentum disk as the Matsubara frequency tends to zero. -/
def AxisSystem (s : ℝ → Measure ℝ) (J : ℝ → ℝ) :=
  Densities s ∧ ∃ d B : ℝ, 0 < d ∧ d ≤ 1 ∧ 0 < B ∧
    ∀ᶠ ν in 𝓝[>] (0:ℝ),
      (∀ p ∈ Icc (0:ℝ) d, 0 ≤ bulkF s J ν p ∧ bulkF s J ν p ≤ B) ∧
      Tendsto (fun p => ward (s p) p ν) (𝓝[>] 0) (𝓝 (J ν)) ∧
      ∀ R, 0 < R → ShortApprox (bulkF s J) d B ν R

variable {s : ℝ → Measure ℝ} {j : Measure ℝ} {K a b C v ν R : ℝ}

lemma ClosedSystem.short (h : ClosedSystem s j K a C v) (ha : 0 < a) (hC : 0 < C)
    (hn : 0 < ν) (hR : 0 < R) (hb : 0 < b) (hv : b ≤ 2*v) (hb' : b ≤ 1) (h₁ : 2*a*b ≤ 1)
    (hs : Densities (positiveAxis s))
    (ht : Tendsto (fun p => ward (positiveAxis s p) p ν) (𝓝[>] 0) (𝓝 (K - chi j ν))) :
    ShortApprox (bulkF (positiveAxis s) (fun x => K-chi j x)) (a*b) (windowBudget C a b) ν R := by
  obtain ⟨G,S,J,k,V,_,htor,_,_,hg⟩ := h
  choose f hf using fun n => (htor n).window ha hC hn hR hb hv hb' h₁
  obtain ⟨g,hd,hu,hr⟩ := disk_compactness (fun n => (hf n).1.differentiableOn)
    (fun n => (hf n).2.1)
  have hd' : DifferentiableOn ℂ g (closedBall 0 (a*b)) :=
    hd.mono (closedBall_subset_ball (by nlinarith))
  let F := fun z => (g z + g (-z))/2
  have hF : DifferentiableOn ℂ F (closedBall 0 (a*b)) :=
    (hd'.add (hd'.comp (by fun_prop : DifferentiableOn ℂ (fun z : ℂ => -z) _)
      (fun _ hz => by simpa using hz))).div_const _
  have he (p : ℝ) (hp : p ≠ 0) (hp' : |p| ≤ a*b) :
      g p = ↑(cutWard R ν |p| (positiveAxis s |p|)) := by
    obtain ⟨q,hq,hqt,hh⟩ := hg p hp (hp'.trans (by nlinarith))
    have hpt : (p:ℂ) ∈ ball (0:ℂ) (2*a*b) := by
      rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
      nlinarith
    refine hr _ hpt (fun n => ↑(q n)) _ (Complex.continuous_ofReal.continuousAt.tendsto.comp hqt) ?_
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp (cut_weak hh hqt hp hR hn)).congr' ?_
    filter_upwards [hq,hqt.eventually_ne hp] with n hq' hne
    exact ((hf n).2.2 _ hq' hne).symm
  have hpos (p : ℝ) (hp : p ∈ Ioc 0 (a*b)) :
      ‖F p - ↑(ward (positiveAxis s p) p ν)‖ ≤ ripple R * ward (positiveAxis s p) p ν := by
    have ha' := he p hp.1.ne' (by rw [abs_of_pos hp.1]; exact hp.2)
    have ha'' := he (-p) (neg_ne_zero.mpr hp.1.ne') (by rw [abs_neg,abs_of_pos hp.1]; exact hp.2)
    rw [Complex.ofReal_neg,abs_neg] at ha''
    rw [abs_of_pos hp.1] at ha' ha''
    unfold F
    rw [ha',ha'',← two_mul,mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0),
      ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs]
    exact cut_relative (hs p ⟨hp.1,by nlinarith [hp.2]⟩) hp.1.ne' hR hn
  refine ⟨F,hF,fun z => by simp [F,add_comm],?_,?_⟩
  · intro z hz
    unfold F
    rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    have hz' : z ∈ ball (0:ℂ) (2*a*b) := by rw [mem_ball,dist_zero_right]; nlinarith
    exact (norm_add_le _ _).trans (by linarith [hu z hz',hu (-z) (by simpa using hz')])
  intro p hp
  rcases hp.1.eq_or_lt with eq|hlt
  · subst p
    rw [bulk_zero,Complex.ofReal_zero]
    have hc := (hF.differentiableAt (closedBall_mem_nhds 0 (mul_pos ha hb))).continuousAt
    have hc' : Tendsto (fun x : ℝ => F x) (𝓝[>] 0) (𝓝 (F 0)) :=
      hc.tendsto.comp (show Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 0) (𝓝 0) from
        by
          simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
            (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
    refine le_of_tendsto_of_tendsto ((hc'.sub (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ht)).norm) (ht.const_mul _) ?_
    filter_upwards [Ioo_mem_nhdsGT (mul_pos ha hb)] with x hx
    exact hpos x ⟨hx.1,hx.2.le⟩
  rw [bulk_pos _ _ _ hlt]
  exact hpos p ⟨hlt,hp.2⟩

theorem ClosedSystem.axisSystem (h : ClosedSystem s j K a C v) (ha : 0 < a)
    (hC : 0 < C) (hv : 0 < v) :
    AxisSystem (positiveAxis s) (fun ν => K - chi j ν) := by
  have hm := h.moment ha hC hv
  have hs : Densities (positiveAxis s) := fun p hp => (hm p hp).1
  let b := min (min 1 (2*v)) (1/(2*a))
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ min 1 (2*v) := min_le_left ..
  obtain ⟨hb₁,hb₂⟩ := le_min_iff.mp hb'
  have hb₃ : 2*a*b ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  let B := windowBudget C a b
  have hCB : C^2 ≤ B := by unfold B windowBudget; exact le_add_of_nonneg_right (by positivity)
  have hu (ν : ℝ) (hn : 0 < ν) (p : ℝ) (hp : p ∈ Ioc 0 (a*b)) :
      ward (positiveAxis s p) p ν ∈ Icc 0 B := by
    obtain ⟨h₀,h₁⟩ := hm p ⟨hp.1,by nlinarith [hp.2]⟩
    have h₂ := h₀.bounds hp.1.ne' hn
    exact ⟨h₂.1,h₂.2.trans (((div_le_iff₀ (sq_pos_of_ne_zero hp.1.ne')).mpr h₁).trans hCB)⟩
  refine ⟨hs, a*b, B,mul_pos ha hb,by nlinarith,(by positivity : 0 < C^2).trans_le hCB,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hb] with ν hn
  have ht := h.axis ha hC hn.1 (hn.2.le.trans hb₁) (hn.2.le.trans hb₂)
    ((mul_le_mul_of_nonneg_left hn.2.le (by positivity : 0 ≤ 2*a)).trans hb₃)
  refine ⟨?_,ht,fun _ hR => h.short ha hC hn.1 hR hb hb₂ hb₁ hb₃ hs ht⟩
  intro p hp
  rcases hp.1.eq_or_lt with eq|hpos
  · subst p
    rw [bulk_zero]
    apply isClosed_Icc.mem_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsGT (mul_pos ha hb)] with x hx
    exact hu ν hn.1 x ⟨hx.1,hx.2.le⟩
  rw [bulk_pos _ _ _ hpos]
  exact hu ν hn.1 p ⟨hpos,hp.2⟩

end Pinch
