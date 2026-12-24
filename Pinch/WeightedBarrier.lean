module

public import Pinch.Barrier

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Metric

/-!
This module proves a weighted half-disk barrier estimate for a function with
linear growth along the real diameter; dividing by ν - i z in the upper
half-disk localizes the growth to scale ν while preserving the even Schwarz
bound on the original function.
-/

variable {f : ℂ → ℂ} {M K ν R d : ℝ}

lemma cap_bounded (hf : DifferentiableOn ℂ f cap)
    (hk : 1 ≤ K) (hm : 0 ≤ M) (ha : ∀ z ∈ cap, ‖f z‖ ≤ M * exp K)
    (hr : ∀ x : ℝ, |x| ≤ 1 → ‖f x‖ ≤ M)
    {z : ℂ} (hz : z ∈ cap) : ‖f z‖ ≤ M * exp (K * (barrier z).re) := by
  let g := fun w : ℂ => f w * Complex.exp (-↑K * barrier w)
  have hd : DifferentiableOn ℂ g (closure cap) := by
    rw [cap_closed.closure_eq]
    exact hf.mul (by unfold barrier; fun_prop)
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
  · apply (ha w h).trans
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (le_mul_of_one_le_right (by linarith) (by rwa [hu,one_pow] at hb))) hm
  · have eq : (↑w.re:ℂ) = w := Complex.ext rfl hu.symm
    have hreal := hr w.re ((Complex.abs_re_le_norm w).trans hn)
    rw [eq] at hreal
    exact hreal.trans (le_mul_of_one_le_right hm
      (one_le_exp_iff.mpr (mul_nonneg (by linarith) ((sq_nonneg _).trans hb))))

def pole (ν : ℝ) (z : ℂ) := (ν:ℂ) - Complex.I*z

lemma pole_lower {z : ℂ} (hz : 0 ≤ z.im) : ν ≤ ‖pole ν z‖ := by
  calc
    ν ≤ ν + z.im := le_add_of_nonneg_right hz
    _ = (pole ν z).re := by simp [pole]
    _ ≤ _ := Complex.re_le_norm _

lemma pole_upper {z : ℂ} (hn : 0 < ν) (hz : ‖z‖ ≤ ν) : ‖pole ν z‖ ≤ 2*ν := by
  apply (norm_sub_le _ _).trans
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,norm_mul,Complex.norm_I,one_mul]
  linarith

lemma weighted_near (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (he : ∀ z, f (-z) = f z) (hk : 1 ≤ K) (hm : 0 ≤ M) (hn : 0 < ν) (hs : 1/K ≤ ν)
    (ha : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ M * ν * exp K)
    (hr : ∀ x : ℝ, |x| ≤ 1 → ‖f x‖ ≤ M*(ν + |x|))
    {z : ℂ} (hz : ‖z‖ ≤ 1/K) : ‖f z‖ ≤ 4 * (M * exp 3 * ν) := by
  have hK : 0 < K := by linarith
  let g := fun w => f w / pole ν w
  have hp (w : ℂ) (hw : w ∈ cap) : 0 < ‖pole ν w‖ :=
    hn.trans_le (pole_lower (in_cap.mp hw).2)
  have hg : DifferentiableOn ℂ g cap :=
    (hf.mono inter_subset_left).div (by unfold pole; fun_prop)
      (fun w hw => norm_pos_iff.mp (hp w hw))
  have ga (w : ℂ) (hw : w ∈ cap) : ‖g w‖ ≤ 2*M * exp K := by
    unfold g
    rw [norm_div,div_le_iff₀ (hp w hw)]
    refine (ha w (in_cap.mp hw).1).trans ?_
    calc
      _ = M * exp K * ν := by ring
      _ ≤ _ := by
        have := pole_lower (ν:=ν) (in_cap.mp hw).2
        gcongr; linarith
  have gr (x : ℝ) (hx : |x| ≤ 1) : ‖g x‖ ≤ 2*M := by
    have h₁ : ν ≤ ‖pole ν x‖ := pole_lower (by simp)
    have h₂ : |x| ≤ ‖pole ν x‖ := by simpa [pole] using Complex.abs_im_le_norm (pole ν x)
    unfold g
    rw [norm_div,div_le_iff₀ (hn.trans_le h₁)]
    refine (hr x hx).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hm]
  have h (w : ℂ) (hw : ‖w‖ ≤ 1/K) (hi : 0 ≤ w.im) : ‖f w‖ ≤ 4 * (M * exp 3 * ν) := by
    have h₁ := hw.trans (div_le_self zero_le_one hk)
    have hb : (barrier w).re ≤ 3*‖w‖ := by
      rw [barrier_re]
      nlinarith [Complex.im_le_norm w,sq_nonneg w.im,norm_nonneg w]
    have hw' := in_cap.mpr ⟨h₁,hi⟩
    have h₂ : ‖g w‖ ≤ 2*M * exp 3 := by
      refine (cap_bounded hg hk (by positivity) ga gr hw').trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [exp_le_exp]
      exact (mul_le_mul_of_nonneg_left hb hK.le).trans (by linarith [(le_div_iff₀ hK).mp hw])
    unfold g at h₂
    rw [norm_div,div_le_iff₀ (hp w hw')] at h₂
    refine h₂.trans ((mul_le_mul_of_nonneg_left (pole_upper hn (hw.trans hs))
      (by positivity)).trans ?_)
    exact le_of_eq (by ring)
  rcases le_total 0 z.im with hu | hu
  · exact h z hz hu
  · rw [← he z]
    exact h _ (by simpa using hz) (by simpa using hu)

lemma weighted_change (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (he : ∀ z, f (-z) = f z) (hk : 1 ≤ K) (hm : 0 ≤ M) (hn : 0 < ν) (hs : 1/K ≤ ν)
    (ha : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ M * ν * exp K)
    (hr : ∀ x : ℝ, |x| ≤ 1 → ‖f x‖ ≤ M*(ν + |x|))
    {x : ℝ} (hx : |x| ≤ 1) :
    ‖f x - f 0‖ ≤ 2 * (4 * (M * exp 3 * ν)) * (x*K)^2 := by
  have hK : 0 < K := by linarith
  have h₀ : ‖f 0‖ ≤ M*ν := by simpa using hr 0 (by simp)
  have h₁ : M * ν ≤ M * exp 3 * ν := by
    gcongr
    exact le_mul_of_one_le_right hm (one_le_exp_iff.mpr (by norm_num))
  rcases lt_or_ge |x| (1/K) with h|h
  · have hd : DifferentiableOn ℂ f (ball 0 (1/K)) :=
      hf.mono ((ball_subset_ball (div_le_self zero_le_one hk)).trans ball_subset_closedBall)
    have ht : MapsTo f (ball 0 (1/K)) (closedBall (f 0) (2 * (4 * (M * exp 3 * ν)))) := by
      intro z hz
      rw [mem_closedBall,dist_eq_norm_sub]
      rw [mem_ball,dist_zero_right] at hz
      exact (norm_sub_le _ _).trans (by
        linarith [weighted_near hf he hk hm hn hs ha hr hz.le,norm_nonneg (f 0)])
    have hb := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n:=1) hd ht
      (by simpa using (even_deriv hf he).isLittleO.norm_right) (z:=(x:ℂ)) (by simpa using h)
    simpa [dist_eq_norm_sub, mul_pow] using hb
  · have ht := (div_le_iff₀ hK).mp h
    have ht' := (div_le_iff₀ hK).mp hs
    have h₂ : |x| * K ≤ (x*K)^2 := by
      rw [mul_pow,← sq_abs x,← mul_pow]
      exact le_self_pow₀ ht (by decide)
    have h₃ : |x| ≤ ν*(x*K)^2 := by
      refine le_trans (b:=ν*(|x| * K)) ?_ (mul_le_mul_of_nonneg_left h₂ hn.le)
      nlinarith [mul_le_mul_of_nonneg_left ht' (abs_nonneg x)]
    refine (norm_sub_le _ _).trans ?_
    calc
      _ ≤ M*(2*ν + |x|) := by linarith [hr x hx]
      _ ≤ M*(3*ν*(x*K)^2) := mul_le_mul_of_nonneg_left (by
        nlinarith [mul_le_mul_of_nonneg_left (ht.trans h₂) hn.le]) hm
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (x*K)),
        mul_nonneg (mul_nonneg hm hn.le) (sq_nonneg (x*K))]

end Pinch
