module

public import Pinch.Defs

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Metric
open Complex (I)
open scoped ComplexConjugate

variable {x y l R p : ℝ} {z : ℂ}

def budget (R : ℝ) := exp R + 1

lemma budget_pos (R : ℝ) : 0 < budget R := by unfold budget; positivity

lemma plane_deriv (x : ℝ) : Differentiable ℂ (plane x) := by unfold plane; fun_prop

lemma plane_zero (x : ℝ) : plane x 0 = 1 := by simp [plane]

lemma plane_unit (x p : ℝ) : ‖plane x p‖ = 1 := by
  rw [plane,Complex.norm_exp]
  simp

lemma plane_est (x : ℝ) (z : ℂ) : ‖plane x z‖ ≤ exp (‖z‖ * |x|) := by
  refine (Complex.norm_exp_le_exp_norm _).trans_eq ?_
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]

lemma plane_conj (x p : ℝ) : conj (plane x p) = plane (-x) p := by
  simp [plane,← Complex.exp_conj]

lemma vertex_deriv (x : ℝ) : Differentiable ℂ (vertex x) := by
  intro z
  exact (((plane_deriv x).analyticAt z).dslope 0).differentiableAt

lemma vertex_zero (x : ℝ) : vertex x 0 = I * x := by
  rw [vertex,dslope_same]
  have hh := ((hasDerivAt_id' (0:ℂ)).const_mul (I * (x:ℂ))).cexp
  change deriv (fun z : ℂ => Complex.exp (I * x * z)) 0 = _
  simpa using hh.deriv

lemma vertex_div (x : ℝ) (hz : z ≠ 0) :
    vertex x z = (plane x z-1)/z := by
  rw [vertex,dslope_of_ne _ hz,slope_def_field,plane_zero,sub_zero]

lemma vertex_conj (x p : ℝ) : conj (vertex x p) = vertex (-x) p := by
  rcases eq_or_ne p 0 with rfl|hp
  · simp [vertex_zero]
  have h : (p:ℂ) ≠ 0 := by exact_mod_cast hp
  rw [vertex_div _ h,vertex_div _ h,map_div₀,map_sub,plane_conj,map_one,Complex.conj_ofReal]

lemma vertex_bound (hx : |x| ≤ R) (hz : ‖z‖ < 1) :
    ‖vertex x z‖ ≤ budget R := by
  rcases eq_or_ne z 0 with rfl|h
  · rw [vertex_zero,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    unfold budget
    linarith [add_one_le_exp R]
  have hu : MapsTo (plane x) (ball 0 1) (closedBall (plane x 0) (budget R)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm,plane_zero]
    have hw' : ‖w‖ ≤ 1 := by simpa using (mem_ball.mp hw).le
    refine (norm_sub_le _ _).trans (add_le_add ?_ norm_one.le)
    exact (plane_est _ _).trans (exp_le_exp.mpr
      ((mul_le_of_le_one_left (abs_nonneg _) hw').trans hx))
  have hc := Complex.dist_le_div_mul_dist_of_mapsTo_ball (plane_deriv x).differentiableOn
    hu (show z ∈ ball (0:ℂ) 1 by simpa using hz)
  rw [vertex_div _ h,norm_div,div_le_iff₀ (norm_pos_iff.mpr h)]
  rwa [dist_eq_norm,plane_zero,div_one,dist_zero_right] at hc

def coef (x y p : ℝ) := plane x p * vertex y p

def arc (l x y : ℝ) (z : ℂ) := plane l z * vertex (-x) z * vertex y z

def pairVertex (l x y : ℝ) (z : ℂ) := (arc l x y z + arc (-l) y x z)/2

lemma pair_real {u w : ℝ} (hl : plane l p = conj (plane u p) * plane w p)
    (x y : ℝ) :
    pairVertex l x y p =
      (conj (coef u x p) * coef w y p + coef u x p * conj (coef w y p))/2 := by
  have hm := congrArg conj hl
  rw [plane_conj l,map_mul,starRingEnd_self_apply] at hm
  rw [pairVertex,arc,arc,hl,hm,coef,coef,map_mul,map_mul,vertex_conj,vertex_conj]
  ring

lemma arc_diff (l x y : ℝ) : Differentiable ℂ (arc l x y) :=
  ((plane_deriv _).mul (vertex_deriv _)).mul (vertex_deriv _)

lemma pair_diff (l x y : ℝ) : Differentiable ℂ (pairVertex l x y) :=
  ((arc_diff _ _ _).add (arc_diff _ _ _)).div_const _

lemma arc_est {r : ℕ} (hl : |l| ≤ (r:ℝ)) (hx : |x| ≤ R) (hy : |y| ≤ R) (hz : ‖z‖ < 1) :
    ‖arc l x y z‖ ≤ budget R^2 * exp (‖z‖ * r) := by
  have hm := budget_pos R
  rw [arc,norm_mul,norm_mul]
  refine le_trans (mul_le_mul (mul_le_mul ((plane_est _ _).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl (norm_nonneg _))))
    (vertex_bound (show |-x| ≤ R by simpa using hx) hz) (by positivity) (by positivity))
    (vertex_bound hy hz) (by positivity) (by positivity)) ?_
  exact le_of_eq (by ring)

lemma pair_est {r : ℕ} (hl : |l| ≤ (r:ℝ)) (hx : |x| ≤ R) (hy : |y| ≤ R) (hz : ‖z‖ < 1) :
    ‖pairVertex l x y z‖ ≤ budget R^2 * exp (‖z‖ * r) := by
  rw [pairVertex,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  refine (norm_add_le _ _).trans ?_
  rw [mul_two]
  exact add_le_add (arc_est hl hx hy hz) (arc_est (by simpa using hl) hy hx hz)

end Pinch
