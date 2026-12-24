module

public import Mathlib

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Metric
open scoped ComplexConjugate

/-!
A half-disk barrier converts a real-axis bound into a local complex one.
The even Schwarz estimate then gives the quadratic change. The only cost
is the square of the logarithm of the ratio of the two bounds.
-/

def cap : Set ℂ := closedBall 0 1 ∩ {z | 0 ≤ z.im}

lemma in_cap {z : ℂ} : z ∈ cap ↔ ‖z‖ ≤ 1 ∧ 0 ≤ z.im := by simp [cap]

lemma cap_closed : IsClosed cap :=
  isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_im)

lemma cap_frontier {z : ℂ} (hz : z ∈ frontier cap) :
    ‖z‖ = 1 ∨ z.im = 0 := by
  obtain ⟨hn,hi⟩ := in_cap.mp (cap_closed.frontier_subset hz)
  by_contra! h
  have hm : ball (0:ℂ) 1 ∩ {w : ℂ | 0 < w.im} ∈ 𝓝 z :=
    (isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)).mem_nhds
      ⟨by simpa using lt_of_le_of_ne hn h.1, lt_of_le_of_ne hi (Ne.symm h.2)⟩
  exact hz.2 (mem_interior_iff_mem_nhds.mpr
    (mem_of_superset hm fun w hw => ⟨ball_subset_closedBall hw.1,(show 0 < w.im from hw.2).le⟩))

def barrier (z : ℂ) := z^2 - 2*Complex.I*z

lemma barrier_re (z : ℂ) : (barrier z).re = ‖z‖^2+2*z.im*(1-z.im) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [barrier,pow_two]
  ring

lemma barrier_corner {z : ℂ} (hz : z ∈ cap) : ‖z‖^2 ≤ (barrier z).re := by
  obtain ⟨hn,hi⟩ := in_cap.mp hz
  have h := (Complex.im_le_norm z).trans hn
  rw [barrier_re]
  nlinarith

variable {f : ℂ → ℂ} {M K : ℝ}

lemma cap_bound (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (hk : 1 ≤ K) (hm : 0 ≤ M) (ha : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ M * exp K)
    (hr : ∀ x : ℝ, |x| ≤ 1 → ‖f x‖ ≤ M)
    {z : ℂ} (hz : z ∈ cap) : ‖f z‖ ≤ M * exp (K * (barrier z).re) := by
  let g := fun w : ℂ => f w * Complex.exp (-↑K * barrier w)
  have hd : DifferentiableOn ℂ g (closure cap) := by
    rw [cap_closed.closure_eq]
    exact (hf.mono inter_subset_left).mul (by unfold barrier; fun_prop)
  have hg (w : ℂ) : ‖g w‖ ≤ M ↔ ‖f w‖ ≤ M * exp (K*(barrier w).re) := by
    simp only [g,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,neg_mul,exp_neg,← div_eq_mul_inv]
    exact div_le_iff₀ (exp_pos _)
  apply (hg z).mp
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_closedBall.subset inter_subset_left) hd.diffContOnCl ?_ (subset_closure hz)
  intro w hw
  apply (hg w).mpr
  have h := cap_closed.frontier_subset hw
  have hn := (in_cap.mp h).1
  have hb := barrier_corner h
  rcases cap_frontier hw with hu|hu
  · apply (ha w hn).trans
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (le_mul_of_one_le_right (by linarith) (by rwa [hu,one_pow] at hb))) hm
  · have eq : (↑w.re:ℂ) = w := Complex.ext rfl hu.symm
    have hreal := hr w.re ((Complex.abs_re_le_norm w).trans hn)
    rw [eq] at hreal
    exact hreal.trans (le_mul_of_one_le_right hm
      (one_le_exp_iff.mpr (mul_nonneg (by linarith) ((sq_nonneg _).trans hb))))

lemma even_deriv (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (he : ∀ z, f (-z) = f z) : HasDerivAt f 0 0 := by
  have hd := (hf.differentiableAt (closedBall_mem_nhds 0 one_pos)).hasDerivAt
  have heq : f ∘ (fun z : ℂ => -id z) = f := funext he
  have hn := hd.comp_of_eq 0 (hasDerivAt_id' (0:ℂ)).neg (by simp)
  change HasDerivAt (f ∘ fun z : ℂ => -id z) _ _ at hn
  rw [heq,mul_neg_one] at hn
  have he' := hd.unique hn
  have h : deriv f 0 = 0 := by linear_combination he' / 2
  rwa [h] at hd

lemma near_axis (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (he : ∀ z, f (-z) = f z) (hk : 1 ≤ K) (hm : 0 ≤ M)
    (ha : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ M * exp K)
    (hr : ∀ x : ℝ, |x| ≤ 1 → ‖f x‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ 1/K) : ‖f z‖ ≤ M * exp 3 := by
  have hK : 0 < K := by linarith
  have h (w : ℂ) (hw : ‖w‖ ≤ 1/K) (hi : 0 ≤ w.im) : ‖f w‖ ≤ M * exp 3 := by
    have h₁ := hw.trans (div_le_self zero_le_one hk)
    have hb : (barrier w).re ≤ 3*‖w‖ := by
      rw [barrier_re]
      nlinarith [Complex.im_le_norm w,sq_nonneg w.im,norm_nonneg w]
    refine (cap_bound hf hk hm ha hr (in_cap.mpr ⟨h₁,hi⟩)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hm
    rw [exp_le_exp]
    exact (mul_le_mul_of_nonneg_left hb hK.le).trans (by linarith [(le_div_iff₀ hK).mp hw])
  rcases le_total 0 z.im with hu | hu
  · exact h z hz hu
  · rw [← he z]
    exact h _ (by simpa using hz) (by simpa using hu)

theorem axis_change (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (he : ∀ z, f (-z) = f z) (hk : 1 ≤ K) (hm : 0 ≤ M)
    (ha : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ M * exp K)
    (hr : ∀ x : ℝ, |x| ≤ 1 → ‖f x‖ ≤ M)
    {x : ℝ} (hx : |x| ≤ 1) : ‖f x - f 0‖ ≤ (2 * (M * exp 3)) * (x*K)^2 := by
  have hK : 0 < K := by linarith
  have h₀ : ‖f 0‖ ≤ M := by simpa using hr 0 (by simp)
  have h₁ : M ≤ M * exp 3 := le_mul_of_one_le_right hm (one_le_exp_iff.mpr (by norm_num))
  rcases lt_or_ge |x| (1/K) with h|h
  · have hd : DifferentiableOn ℂ f (ball 0 (1/K)) :=
      hf.mono ((ball_subset_ball (div_le_self zero_le_one hk)).trans ball_subset_closedBall)
    have ht : MapsTo f (ball 0 (1/K)) (closedBall (f 0) (2 * (M * exp 3))) := by
      intro z hz
      rw [mem_closedBall,dist_eq_norm_sub]
      rw [mem_ball,dist_zero_right] at hz
      exact (norm_sub_le _ _).trans (by linarith [near_axis hf he hk hm ha hr hz.le])
    have hs := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n:=1) hd ht
      (by simpa using (even_deriv hf he).isLittleO.norm_right) (z:=(x:ℂ)) (by simpa using h)
    simpa [dist_eq_norm_sub, mul_pow] using hs
  · refine (norm_sub_le _ _).trans ?_
    refine le_trans (b:=2 * (M * exp 3)) (by linarith [hr x hx]) ?_
    apply le_mul_of_one_le_right (by positivity)
    have ht := (div_le_iff₀ hK).mp h
    have hs := pow_le_pow_left₀ zero_le_one ht 2
    simpa [mul_pow] using hs

end Pinch
