module

public import Pinch.Local

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {C v a ν : ℝ} {r : ℕ} {j : ℝ → ℂ} {h : ℂ → ℂ}

lemma attenuate (x : ℝ) (hn : 0 < ν) (hv : ν ≤ 2*v) :
    min 1 (exp (v*x)) ≤ exp (ν/2*x) := by
  rcases le_total x 0 with hx|hx
  · exact (min_le_right ..).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_right (by linarith) hx))
  · exact (min_le_left ..).trans (one_le_exp_iff.mpr (by positivity))

lemma Channel.time (hc : Channel C v a r j h) (hC : 0 < C)
    (hn : 0 < ν) (hv : ν ≤ 2*v) :
    IntegrableOn (fun t : ℝ => (↑(exp (-(ν*t))) : ℂ) * j t) (Ioi 0) volume ∧
    ‖retarded j ν‖ ≤ C * exp (-4*a*ν*r) * (2/ν) := by
  have hu : ∀ᵐ t ∂half, ‖(↑(exp (-(ν*t))) : ℂ) * j t‖ ≤
      C * exp (-4*a*ν*r) * exp ((-ν/2)*t) := by
    filter_upwards [half_pos] with t ht
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left ((hc.2.2.2 t ht).trans
      (mul_le_mul_of_nonneg_left (attenuate _ hn hv) hC.le)) (exp_pos _).le).trans_eq ?_
    rw [mul_left_comm,← exp_add, mul_assoc C, ← exp_add]
    congr 2
    ring
  have hn' : -ν/2 < 0 := by linarith
  have hi := (integrableOn_exp_mul_Ioi hn' 0).integrable.const_mul (C * exp (-4*a*ν*r))
  refine ⟨hi.mono' (by have := hc.1; apply Measurable.aestronglyMeasurable; fun_prop) hu,
    (norm_integral_le_of_norm_le hi hu).trans_eq ?_⟩
  rw [integral_const_mul,integral_exp_mul_Ioi hn',mul_zero,exp_zero]
  field_simp

lemma Channel.decay (hc : Channel C v a r j h) (hC : 0 < C)
    (hn : 0 < ν) (hv : ν ≤ 2*v) {z : ℂ} (hz : ‖z‖ < 1) (hz' : ‖z‖ ≤ 2*a*ν) :
    ‖h z * retarded j ν‖ ≤ 2*C^2/ν * exp (-(2*a*ν))^r := by
  rw [norm_mul]
  refine (mul_le_mul (hc.2.2.1 _ hz) (hc.time hC hn hv).2 (by positivity)
    (by positivity)).trans ?_
  rw [← exp_nat_mul,show C * exp (‖z‖ * r) * (C * exp (-4*a*ν*r) * (2/ν)) =
    2*C^2/ν * (exp (‖z‖ * r)*exp (-4*a*ν*r)) by ring,← exp_add]
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hz' (Nat.cast_nonneg (α:=ℝ) r)]))
    (by positivity)

lemma geo_shell {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => ((n:ℝ)+1) * exp (-x)^n) (1/(1-exp (-x))^2) := by
  have h := exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have hh := hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖exp (-x)‖ < 1 by rwa [Real.norm_of_nonneg (exp_pos _).le])
  have hu := hh.add (hasSum_geometric_of_lt_one (exp_pos _).le h)
  have h₀ : 0 < 1 - exp (-x) := by linarith
  rw [show exp (-x) / (1-exp (-x))^2 + (1-exp (-x))⁻¹ = 1/(1-exp (-x))^2 by
    field_simp; ring] at hu
  simpa only [add_mul,one_mul] using hu

lemma geo_le {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    1/(1-exp (-x))^2 ≤ 4/x^2 := by
  have h₀ : x/2 ≤ 1-exp (-x) := by
    rw [exp_neg,le_sub_comm, inv_le_iff_one_le_mul₀ (exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp x)
      (by linarith : 0 ≤ 1 - x/2)]
  calc
    _ ≤ 1/(x/2)^2 := by gcongr
    _ = _ := by ring

end Pinch
