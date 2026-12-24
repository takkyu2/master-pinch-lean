module

public import Pinch.Layer

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {s : Measure ℝ} {p ν v b E : ℝ}

lemma Inelastic.tonelli (h : Inelastic s) :
    Integrable (Function.uncurry kernel) (s.prod half) := by
  have := h.2.1
  apply tonelli_pos
  · unfold Function.uncurry kernel
    fun_prop
  · exact h.1.mono fun _ he => .of_forall fun _ => (kernel_pos he _).le
  · exact h.1.mono fun _ he => kernel_int_half he
  · exact (integrable_const (π/2)).congr (h.1.mono fun _ he => (J_half he).symm)

lemma Inelastic.chi_int (h : Inelastic s) : Integrable (chi s) half := by
  have := h.2.1
  exact h.tonelli.integral_prod_right.const_mul 2

theorem Inelastic.sum_rule (h : Inelastic s) :
    (∫ ν in Ioi (0:ℝ), chi s ν) = π * S0 s := by
  have := h.2.1
  change (∫ ν, 2 * ∫ E, kernel E ν ∂s ∂half) = _
  rw [integral_const_mul,← integral_integral_swap h.tonelli]
  have he : (fun E => ∫ ν, kernel E ν ∂half) =ᵐ[s] fun _ => π/2 :=
    h.1.mono fun _ hE => J_half hE
  rw [integral_congr_ae he,integral_const,smul_eq_mul,S0]
  ring

lemma chi_nonneg (h : Inelastic s) (ν : ℝ) : 0 ≤ chi s ν :=
  mul_nonneg (by norm_num) (integral_nonneg_of_ae
    (h.1.mono fun _ he => (kernel_pos he ν).le))

def weight (ν E : ℝ) := ν^2 * (E/(ν^2+E^2))

lemma weight_pos (hn : 0 < ν) (he : 0 < E) : 0 < weight ν E := by
  unfold weight
  positivity

lemma weight_le (hn : 0 < ν) (he : 0 < E) : weight ν E ≤ E := by
  unfold weight
  field_simp
  nlinarith [sq_nonneg E]

lemma weight_mono (hn : 0 < ν) (hv : ν ≤ v) (he : 0 < E) :
    weight ν E ≤ weight v E := by
  have : 0 < v := hn.trans_le hv
  unfold weight
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn.le hv 2) (sq_nonneg E)]

lemma weight_int (h : Inelastic s) (hn : 0 < ν) : Integrable (weight ν) s := by
  refine h.2.2.mono' (by unfold weight; apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [h.1] with E he
  rw [Real.norm_of_nonneg (weight_pos hn he).le]
  exact weight_le hn he

lemma ward_id (s : Measure ℝ) (hp : p ≠ 0) (ν : ℝ) :
    p^2 * ward s p ν = 2 * ∫ E, weight ν E ∂s := by
  unfold weight
  rw [ward,mul_div_cancel₀ _ (by positivity),chi,integral_const_mul]
  ring

lemma Inelastic.bounds (h : Inelastic s) (hp : p ≠ 0) (hn : 0 < ν) :
    0 ≤ ward s p ν ∧ ward s p ν ≤ m1 s / p^2 := by
  have hp' := sq_pos_of_ne_zero hp
  refine ⟨div_nonneg (mul_nonneg (sq_nonneg _) (chi_nonneg h _)) hp'.le,?_⟩
  rw [le_div_iff₀ hp',mul_comm,ward_id s hp,m1]
  exact mul_le_mul_of_nonneg_left
    (integral_mono_ae (weight_int h hn) h.2.2 (h.1.mono fun _ he => weight_le hn he))
    (by norm_num)

lemma Inelastic.mono (h : Inelastic s) (hp : p ≠ 0) (hn : 0 < ν) (hv : ν ≤ v) :
    ward s p ν ≤ ward s p v := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hp)
  rw [ward_id s hp, ward_id s hp]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae (weight_int h hn)
    (weight_int h (hn.trans_le hv)) (h.1.mono fun _ he => weight_mono hn hv he)) (by norm_num)

lemma weight_inv (hn : 0 < ν) (he : 0 < E) : weight ν E * (1/E+E/ν^2) = 1 := by
  unfold weight
  field_simp

lemma hard_point (hn : 0 < ν) (hb : 0 < b) (he : b ≤ E) :
    1/E ≤ (1/b^2+1/ν^2) * weight ν E := by
  have hE := hb.trans_le he
  unfold weight
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le he 2) (sq_nonneg ν)]

lemma hard_int (h : Inelastic s) (hb : 0 < b) :
    IntegrableOn (fun E : ℝ => 1/E) (Ici b) s := by
  have := h.2.1
  refine (integrable_const (1/b)).mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ:=s) measurableSet_Ici] with E he
  have hE := hb.trans_le (mem_Ici.mp he)
  rw [Real.norm_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le hb he

theorem hard_bound (h : Inelastic s) (hp : p ≠ 0) (hn : 0 < ν) (hb : 0 < b) :
    0 ≤ hardX s b ∧ hardX s b ≤ p^2*(1/b^2+1/ν^2)*ward s p ν := by
  have hw := weight_int h hn
  let A := 1/b^2+1/ν^2
  have hi := hw.const_mul A
  have hu := calc
    (∫ E in Ici b, 1/E ∂s) ≤ ∫ E in Ici b, A * weight ν E ∂s :=
      integral_mono_ae (hard_int h hb) hi.integrableOn
        ((ae_restrict_mem (μ:=s) measurableSet_Ici).mono fun _ he => hard_point hn hb he)
    _ ≤ ∫ E, A * weight ν E ∂s := setIntegral_le_integral hi (h.1.mono fun _ he =>
      mul_nonneg (by unfold A; positivity) (weight_pos hn he).le)
  rw [integral_const_mul] at hu
  unfold hardX
  constructor
  · exact mul_nonneg (by norm_num) (integral_nonneg_of_ae
      ((ae_restrict_of_ae h.1).mono fun _ he => by positivity))
  · rw [mul_right_comm,ward_id s hp]
    unfold A at hu
    linarith

end Pinch
