module

public import Pinch.Taper
public import Pinch.Closed

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Complex (I)

def cutTime (R ν : ℝ) (J : ℝ → ℂ) :=
  ∫ t in Ioc 0 (R/ν), (taper R ν t : ℂ) * J t

def cutWard (R ν p : ℝ) (s : Measure ℝ) :=
  2 * (∫ E, windowWeight R ν E ∂s) / p^2

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H U : Matrix ι ι ℂ}
  {E : ι → ℝ} {ψ q : ι → ℂ} {ν V R p : ℝ}

lemma sine_pair (E t : ℝ) : wavePair 0 E t = ↑(-2 * sin (E*t)) := by
  simp only [wavePair,zero_mul,neg_zero,exp_zero,Complex.ofReal_one,one_mul,wave]
  push_cast
  rw [show (↑t * I * ↑E : ℂ) = ↑E * ↑t * I by ring,
    show (-↑t * I * ↑E : ℂ) = -(↑E * ↑t) * I by ring,Complex.exp_mul_I,
    Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
  linear_combination 2 * Complex.sin (↑E*↑t) * Complex.I_sq

lemma cut_sum (h : Eigenbox H U E ψ) (T : Matrix ι ι ℂ) (R ν V : ℝ) :
    cutTime R ν (currentTime H ψ V T) =
    ↑(∑ i, pairWeight U ψ V T i * (-2) *
      (∫ t in Ioc 0 (R/ν), taper R ν t * sin (E i*t))) := by
  have hh (t) := paired_time h T 0 t V
  simp only [sine_pair,zero_mul,neg_zero,exp_zero,Complex.ofReal_one,one_mul] at hh
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      IntegrableOn (fun t => (taper R ν t : ℂ) * ((pairWeight U ψ V T i : ℂ) *
        ↑(-2 * sin (E i*t) : ℝ))) (Ioc 0 (R/ν)) volume :=
    Continuous.integrableOn_Icc (by unfold taper; fun_prop) |>.mono_set Ioc_subset_Icc_self
  unfold cutTime
  simp_rw [hh,Finset.mul_sum]
  rw [integral_finsetSum _ hi,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul,← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun t => ?_)
  push_cast
  ring

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

lemma cut_identity (h : Eigenbox H U E ψ) (T : Matrix ι ι ℂ)
    (he : I • bracket H (diagonal q) = (p:ℂ) • T)
    (hp : p ≠ 0) (hv : 0 < V) (hR : 0 < R) (hn : 0 < ν) :
    (taper R ν 0 : ℂ) * ↑(m1 (boxS U E V ψ q) / p^2) + cutTime R ν (currentTime H ψ V T) =
    ↑(cutWard R ν p (boxS U E V ψ q)) := by
  rw [cut_sum h, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  unfold cutWard m1 boxS
  rw [lines_eq h.2.2.2.1 hv _ _ (windowWeight_cont R hn).measurable (windowWeight_zero R ν),
    lines_eq (f:=fun e => e) h.2.2.2.1 hv _ _ measurable_id rfl]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pairWeight,current_amp hp he,current_amp hp (adj_current h.hermitian he),
    h.flow_sq,h.flow_sq,← taper_transform hR hn]
  ring

lemma cut_relative {s : Measure ℝ} (hs : Inelastic s) (hp : p ≠ 0)
    (hR : 0 < R) (hn : 0 < ν) :
    |cutWard R ν p s - ward s p ν| ≤ ripple R * ward s p ν := by
  have hi := weight_int hs hn
  have hu := hi.const_mul (ripple R)
  have hw : Integrable (windowWeight R ν) s := by
    have := hs.2.1
    refine (integrable_const ((1+ripple R)*ν)).mono' (windowWeight_cont R hn).aestronglyMeasurable
      (.of_forall fun E => ?_)
    rw [Real.norm_eq_abs]; exact window_bound hR hn E
  have hh : |(∫ E, windowWeight R ν E ∂s) - ∫ E, weight ν E ∂s| ≤
      ripple R * ∫ E, weight ν E ∂s := by
    rw [← integral_sub hw hi,← integral_const_mul,← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hu ?_
    filter_upwards [hs.1] with E he
    rw [Real.norm_eq_abs]
    exact window_relative hR hn he
  rw [cutWard, ward,← weight_chi,← sub_div,← mul_sub,abs_div,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (sq_pos_of_ne_zero hp)]
  rw [← mul_div_assoc, mul_left_comm (ripple R) 2]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) (sq_nonneg _)

lemma cut_weak {M : ℕ → Measure ℝ} {s : Measure ℝ} {q : ℕ → ℝ}
    (hs : SpectralLimit M s) (hp : Tendsto q atTop (𝓝 p)) (hp' : p ≠ 0)
    (hR : 0 < R) (hn : 0 < ν) :
    Tendsto (fun n => cutWard R ν (q n) (M n)) atTop
      (𝓝 (cutWard R ν |p| (s.restrict (Ioi 0)))) := by
  have he : (∫ E in Ioi 0, windowWeight R ν E ∂s) = ∫ E, windowWeight R ν E ∂s := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [hs.2.1] with E h
    rcases h.eq_or_lt with h|h
    · simp [← h,windowWeight_zero]
    · simp [h]
  unfold cutWard
  rw [sq_abs, he]
  exact ((hs.2.2 _ (windowWeight_cont R hn) ⟨_,window_bound hR hn⟩).const_mul 2).div
    (hp.pow 2) (pow_ne_zero 2 hp')

end Pinch
