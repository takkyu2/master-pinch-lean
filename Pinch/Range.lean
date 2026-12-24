module

public import Pinch.Evolution

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {ι A : Type*} [CStarAlgebra A] {X : ι → A} {B : A}
    {P : Finset ι} {N : ι → Finset ι} {d : ι → ℝ} {J L R t : ℝ}

lemma ShortRange.skew (h : ShortRange X B P N d J L R) (s : Finset ι) :
    star (∑ j ∈ s, X j) = -(∑ j ∈ s, X j) := by
  rw [star_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (h.2 i).1

lemma ShortRange.trivial (h : ShortRange X B P N d J L R) (i : ι) (t : ℝ) :
    ‖bracket (X i) (evolve (∑ j ∈ P, X j) B t)‖ ≤ 2*J^2 := by
  have hi := (h.2 i).2.1
  refine (bracket_norm _ _).trans ?_
  rw [evolve_isometry (h.skew P),sq,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hi (by norm_num)) h.1
    (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans h.1))

variable [DecidableEq ι]

def frame (X : ι → A) (B : A) (P : Finset ι) (N : ι → Finset ι)
    (d : ι → ℝ) (t : ℝ) (i : ι) :=
  exp (d i) • evolve (-(∑ j ∈ P \ N i, X j))
    (bracket (X i) (evolve (∑ j ∈ P, X j) B t)) t

def frameD (X : ι → A) (B : A) (P : Finset ι) (N : ι → Finset ι)
    (d : ι → ℝ) (t : ℝ) (i : ι) :=
  exp (d i) • evolve (-(∑ j ∈ P \ N i, X j))
    (bracket (X i) (bracket (∑ j ∈ N i, X j) (evolve (∑ j ∈ P, X j) B t))) t

omit [DecidableEq ι] in
lemma ShortRange.skew_neg (h : ShortRange X B P N d J L R) (s : Finset ι) :
    star (-(∑ j ∈ s, X j)) = -(-(∑ j ∈ s, X j)) := by rw [star_neg,h.skew]

lemma ShortRange.frame_norm (h : ShortRange X B P N d J L R) (i : ι) (t : ℝ) :
    ‖frame X B P N d t i‖ = exp (d i) * ‖bracket (X i) (evolve (∑ j ∈ P, X j) B t)‖ := by
  rw [frame,norm_smul,Real.norm_of_nonneg (exp_pos _).le,evolve_isometry (h.skew_neg _)]

lemma ShortRange.ode (h : ShortRange X B P N d J L R) (t : ℝ) :
    HasDerivAt (frame X B P N d) (frameD X B P N d t) t := by
  apply hasDerivAt_pi.mpr
  intro i
  obtain ⟨_,_,_,hN,_,hc,_⟩ := h.2 i
  have he : X i * (∑ j ∈ P \ N i, X j) = (∑ j ∈ P \ N i, X j) * X i := by
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj =>
      hc j (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hj).2
  exact (local_ode he (Finset.sum_sdiff hN) B t).const_smul (exp (d i))

variable [Fintype ι]

lemma ShortRange.origin (h : ShortRange X B P N d J L R) :
    ‖frame X B P N d 0‖ ≤ 2*J^2 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [h.frame_norm]
  rcases le_or_gt (d i) 0 with hd|hd
  · exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr hd)).trans
      (h.trivial i 0)
  · rw [evolve_zero,bracket,(h.2 i).2.2.1 hd,sub_self,norm_zero,mul_zero]
    positivity

lemma ShortRange.neighbors (h : ShortRange X B P N d J L R) (i : ι) (t : ℝ) :
    exp (d i) * ‖bracket (∑ j ∈ N i, X j) (evolve (∑ j ∈ P, X j) B t)‖ ≤
      L * (exp R * ‖frame X B P N d t‖) := by
  obtain ⟨_,_,_,_,hc,_,hd⟩ := h.2 i
  rw [bracket_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (exp_pos _).le).trans ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _j ∈ N i, exp R * ‖frame X B P N d t‖ := by
      refine Finset.sum_le_sum fun j hj => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (norm_le_pi_norm (frame X B P N d t) j) (exp_pos _).le)
      rw [h.frame_norm,← mul_assoc,← exp_add,add_comm R]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hd j hj)) (norm_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)

lemma ShortRange.deriv_bound (h : ShortRange X B P N d J L R)
    (hJ : 0 < J) (hL : 0 < L) (t : ℝ) :
    ‖frameD X B P N d t‖ ≤ speed J L R * ‖frame X B P N d t‖ := by
  unfold speed
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [frameD,norm_smul,Real.norm_of_nonneg (exp_pos _).le,evolve_isometry (h.skew_neg _)]
  refine (mul_le_mul_of_nonneg_left (bracket_norm _ _) (exp_pos _).le).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (h.2 i).2.1 (by norm_num))
    (h.neighbors i t) (by positivity) (by positivity)).trans_eq ?_
  ring

lemma ShortRange.cone (h : ShortRange X B P N d J L R)
    (hJ : 0 < J) (hL : 0 < L) (ht : 0 ≤ t) (i : ι) :
    ‖bracket (X i) (evolve (∑ j ∈ P, X j) B t)‖ ≤
      2*J^2 * min 1 (exp (speed J L R * t - d i)) := by
  have he := norm_le_gronwallBound_of_norm_deriv_right_le (f:=frame X B P N d)
    (f':=frameD X B P N d) (a:=0) (b:=t) (K:=speed J L R) (ε:=0)
    (fun x _ => (h.ode x).continuousAt.continuousWithinAt)
    (fun x _ => (h.ode x).hasDerivWithinAt) h.origin
    (fun x _ => by rw [add_zero]; exact h.deriv_bound hJ hL x) t ⟨ht,le_rfl⟩
  rw [gronwallBound_ε0,sub_zero] at he
  have hh := (norm_le_pi_norm (frame X B P N d t) i).trans he
  rw [h.frame_norm,mul_comm (exp _)] at hh
  rw [mul_min_of_nonneg _ _ (by positivity),mul_one,exp_sub,← mul_div_assoc]
  exact le_min (h.trivial i t) ((le_div_iff₀ (exp_pos _)).mpr hh)

end Pinch
