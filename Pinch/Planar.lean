module

public import Pinch.Peierls
public import Pinch.BoxKernel

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Matrix Metric
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Complex (I)

variable {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    {H : Matrix ι ι ℂ} {ψ : ι → ℂ} {Y : γ → Matrix ι ι ℂ}
    {l : γ × γ → ℝ} {u : γ → ℝ} {r : γ × γ → ℕ} {a C v V ν : ℝ}

lemma arc_lift {x y w R : ℝ} {m : ℕ} {z : ℂ}
    (hR : 0 ≤ R) (hl : |w| ≤ (m:ℝ) + R)
    (hx : |x| ≤ R) (hy : |y| ≤ R) (hz : ‖z‖ < 1) :
    ‖arc w x y z‖ ≤ budget R^2 * exp R * exp (‖z‖ * m) := by
  have hm := budget_pos R
  have hb : ‖plane w z‖ ≤ exp R * exp (‖z‖ * m) := by
    rw [← exp_add]
    exact (plane_est _ _).trans (exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_left hl (norm_nonneg z),
        mul_le_mul_of_nonneg_right hz.le hR]))
  rw [arc,norm_mul,norm_mul]
  refine le_trans (mul_le_mul (mul_le_mul hb
    (vertex_bound (show |-x| ≤ R by simpa using hx) hz) (by positivity) (by positivity))
    (vertex_bound hy hz) (by positivity) (by positivity)) ?_
  exact le_of_eq (by ring)

lemma Planar.pair (h : Planar u l r V C) (e) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖pairCoef l u z e‖ ≤ C*exp (‖z‖*r e) := by
  obtain ⟨R,hR,hC,hu,hl,_⟩ := h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (exp_pos _).le)
  rw [pairCoef,pairVertex,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  refine (norm_add_le _ _).trans ?_
  rw [mul_two]
  exact add_le_add (arc_lift hR (hl e) (hu _) (hu _) hz)
    (arc_lift hR (by rw [abs_neg]; apply hl) (hu _) (hu _) hz)

lemma pair_channel (hn : sqMass ψ = 1) (hg : Planar u l r V C)
    (h : PairLocal H Y r a C v) (e : γ × γ) :
    Channel C v a (r e) (pairTime H ψ Y e) (fun z => pairCoef l u z e) := by
  obtain ⟨κ,hκ,X,P,N,i,d,J,L,R,hJ,hL,hC,hv,hs,hi,hx,hd⟩ := h
  obtain ⟨ω,hω,hw⟩ := state_map hn
  have hh := operator_channel hJ hL hC hv hω (hx e.2) (hd e.1 e.2)
    (show DifferentiableOn ℂ (fun z => pairCoef l u z e) (ball 0 1)
      from (pair_diff _ _ _).differentiableOn) (fun z => hg.pair e)
  simp only [hi,hs,hw] at hh
  exact hh

lemma Planar.count (h : Planar u l r V C) (hC : 0 < C) (hv : 0 < V)
    {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    ∑ e, exp (-x)^(r e) ≤ C*V*(4/x^2) := by
  obtain ⟨_,_,_,_,_,hc⟩ := h
  let s := Finset.univ.image r
  have he : ∑ e, exp (-x)^(r e) =
      ∑ m ∈ s, ∑ e ∈ Finset.univ.filter (fun e => r e = m), exp (-x)^(r e) :=
    (Finset.sum_fiberwise_of_maps_to (fun e _ => Finset.mem_image_of_mem _ (Finset.mem_univ e)) _).symm
  rw [he]
  have hz := geo_shell hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (((hz.summable.sum_le_tsum s (fun _ _ => by positivity)).trans_eq hz.tsum_eq).trans
      (geo_le hx hx')) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  calc
    _ = ∑ _e ∈ Finset.univ.filter (fun e => r e = m), exp (-x)^m :=
      Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hc m) (by positivity)

end Pinch
