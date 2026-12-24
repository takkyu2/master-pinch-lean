module

public import Pinch.Defs

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Metric

variable {R M : ℝ} {f : ℕ → ℂ → ℂ}

/-- Uniform equicontinuity of a bounded analytic family strictly inside an open complex disk. -/
lemma schwarz_family (hf : ∀ n, DifferentiableOn ℂ (f n) (ball 0 R))
    (hb : ∀ n, ∀ z ∈ ball (0:ℂ) R, ‖f n z‖ ≤ M)
    {x : ℂ} (hx : x ∈ ball (0:ℂ) R) :
    ∃ r L : ℝ, 0 < r ∧ 0 < L ∧ ball x r ⊆ ball (0:ℂ) R ∧
      ∀ n, ∀ y ∈ ball x r, dist (f n y) (f n x) ≤ L * dist y x := by
  let r := R - dist x 0
  have hr : 0 < r := sub_pos.mpr (mem_ball.mp hx)
  have hM := (norm_nonneg _).trans (hb 0 x hx)
  have hs : ball x r ⊆ ball (0:ℂ) R := ball_subset_ball' (by unfold r; linarith)
  refine ⟨r,(2*M+1)/r,hr,by positivity,hs,fun n y hy => ?_⟩
  refine Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hf n).mono hs) ?_ hy
  intro z hz
  rw [mem_closedBall,dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [hb n z (hs hz),hb n x hx])

/-- Passage to an even analytic limit on the momentum disk from real-axis convergence along
possibly varying finite-volume grid points, without assuming shellwise complex convergence. -/
theorem disk_compactness (hf : ∀ n, DifferentiableOn ℂ (f n) (ball 0 R))
    (hb : ∀ n, ∀ z ∈ ball (0:ℂ) R, ‖f n z‖ ≤ M) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 R) ∧
      (∀ z ∈ ball (0:ℂ) R, ‖g z‖ ≤ M) ∧
      ∀ x ∈ ball (0:ℂ) R, ∀ (p : ℕ → ℂ) (b : ℂ), Tendsto p atTop (𝓝 x) →
        Tendsto (fun n => f n (p n)) atTop (𝓝 b) → g x = b := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let g := fun z => limUnder (U : Filter ℕ) (fun n => f n z)
  have ht (z) (hz : z ∈ ball (0:ℂ) R) :
      Tendsto (fun n => f n z) (U : Filter ℕ) (𝓝 (g z)) := by
    obtain ⟨x,_,h⟩ := (isCompact_closedBall (0:ℂ) M).ultrafilter_le_nhds
      (Ultrafilter.map (fun n => f n z) U) (by
        rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
        exact Filter.Eventually.of_forall (fun n => by simpa using hb n z hz))
    rw [Ultrafilter.coe_map] at h
    change Tendsto (fun n => f n z) (U : Filter ℕ) (𝓝 x) at h
    unfold g
    rw [h.limUnder_eq]
    exact h
  refine ⟨g,?_,fun z hz => le_of_tendsto' (ht z hz).norm (fun n => hb n z hz),?_⟩
  · refine TendstoLocallyUniformlyOn.differentiableOn (φ:=(U : Filter ℕ))
      ?_ (.of_forall hf) isOpen_ball
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    obtain ⟨r,L,hr,hL,hs,h⟩ := schwarz_family hf hb hx
    refine ⟨ball x r ∩ ball x (ε/3/L),mem_nhdsWithin_of_mem_nhds
      (inter_mem (ball_mem_nhds _ hr) (ball_mem_nhds _ (by positivity))),?_⟩
    filter_upwards [Metric.tendsto_nhds.mp (ht x hx) (ε/3) (by positivity)] with n hn
    intro y hy
    have hd := le_of_tendsto' ((ht y (hs hy.1)).dist (ht x hx)) (fun k => h k y hy.1)
    have hd' := (lt_div_iff₀ hL).mp (mem_ball.mp hy.2)
    have ht₁ := dist_triangle (g y) (g x) (f n y)
    have ht₂ := dist_triangle (g x) (f n x) (f n y)
    rw [dist_comm (g x) (f n x),dist_comm (f n x) (f n y)] at ht₂
    linarith [h n y hy.1]
  · intro x hx p b hp hu
    obtain ⟨r,L,hr,_,_,h⟩ := schwarz_family hf hb hx
    have hl := ((hp.dist (tendsto_const_nhds (x:=x))).const_mul L)
    rw [dist_self,mul_zero] at hl
    apply dist_le_zero.mp
    refine le_of_tendsto_of_tendsto ((ht x hx).dist (hu.mono_left (Ultrafilter.of_le _)))
      (hl.mono_left (Ultrafilter.of_le _)) ?_
    filter_upwards [(hp.mono_left (Ultrafilter.of_le _)).eventually (ball_mem_nhds x hr)]
      with n hn
    rw [dist_comm]
    exact h n (p n) hn

end Pinch
