module

public import Pinch.Ward

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Matrix
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H U : Matrix ι ι ℂ} {E : ι → ℝ} {ψ q : ι → ℂ} {p V ν : ℝ}

lemma dot_shift (ψ q x : ι → ℂ) :
    star ψ ⬝ᵥ (diagonal (star q) *ᵥ x) = star (q*ψ) ⬝ᵥ x := by
  rw [diag_vec,star_mul,dotProduct,dotProduct]
  simp only [Pi.mul_apply,mul_assoc]

lemma Eigenbox.double (h : Eigenbox H U E ψ) (q : ι → ℂ) :
    star ψ ⬝ᵥ (doubleCharge H q *ᵥ ψ) =
      star (q*ψ) ⬝ᵥ H *ᵥ (q*ψ) + star ((star q)*ψ) ⬝ᵥ H *ᵥ ((star q)*ψ) := by
  simp only [doubleCharge,sub_mulVec,← mulVec_mulVec,h.2.2.2.2.1,
    mulVec_zero,sub_zero,dotProduct_sub,dot_shift]
  rw [dotProduct_mulVec (star ψ) H,h.left_ground,zero_dotProduct,zero_sub,sub_neg_eq_add]
  rw [show star ψ ⬝ᵥ (diagonal q *ᵥ (H *ᵥ (diagonal (star q) *ᵥ ψ))) =
      star (star q * ψ) ⬝ᵥ (H *ᵥ (diagonal (star q) *ᵥ ψ)) by
        simpa only [star_star] using dot_shift ψ (star q) (H *ᵥ (diagonal (star q) *ᵥ ψ))]
  rw [diag_vec,diag_vec]

lemma double_entry (H : Matrix ι ι ℂ) (q : ι → ℂ) (i j : ι) :
    doubleCharge H q i j = -(↑(‖q i - q j‖^2) : ℂ) * H i j := by
  simp only [doubleCharge,Matrix.sub_apply,diagonal_mul,mul_diagonal,Pi.star_apply,Complex.star_def,
    Complex.sq_norm,← Complex.mul_conj,map_sub]
  ring

theorem fsum_identity [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (h : Eigenbox H U E ψ) (hv : 0 < V) (q : ι → ℂ) :
    star ψ ⬝ᵥ (doubleCharge H q *ᵥ ψ) = (↑(V * m1 (boxS U E V ψ q)) : ℂ) := by
  rw [h.double,h.energy _,h.energy _,m1,boxS,
    lines_eq (f:=fun e => e) h.2.2.2.1 hv _ _ measurable_id rfl,← Complex.ofReal_add]
  congr 1
  field_simp

omit [DecidableEq ι] in
lemma form_abs (H : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    ‖star ψ ⬝ᵥ H *ᵥ ψ‖ ≤ ∑ i, ∑ j, ‖H i j‖ * (‖ψ i‖ * ‖ψ j‖) := by
  simp only [mulVec,dotProduct,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul,norm_mul,Pi.star_apply,norm_star]
  exact le_of_eq (by ring)

lemma schur (h : Eigenbox H U E ψ) {B : ℝ} (hB : ∀ i, ∑ j, ‖H i j‖ ≤ B) :
    ∑ i, ∑ j, ‖H i j‖ * (‖ψ i‖*‖ψ j‖) ≤ B := by
  have ha : ∑ i, ∑ j, ‖H i j‖ * ‖ψ i‖^2 ≤ B := by
    calc
      _ ≤ ∑ i, B * ‖ψ i‖^2 := Finset.sum_le_sum fun i _ => by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hB i) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum,h.2.2.2.2.2,mul_one]
  have hs (i j) : ‖H i j‖ = ‖H j i‖ := by
    exact (congrArg (fun M : Matrix ι ι ℂ => ‖M i j‖) h.hermitian.symm).trans
      (by rw [conjTranspose_apply,norm_star])
  have hb : ∑ i, ∑ j, ‖H i j‖ * ‖ψ j‖^2 ≤ B := by
    rw [Finset.sum_comm]
    simpa only [hs] using ha
  rw [show B = (B+B)/2 by ring]
  refine le_trans ?_ (div_le_div_of_nonneg_right (add_le_add ha hb) (by norm_num : (0:ℝ) ≤ 2))
  simp only [← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  linarith [mul_nonneg (norm_nonneg (H i j)) (sq_nonneg (‖ψ i‖-‖ψ j‖))]

lemma fsum_upper [MeasurableSpace ι] [MeasurableSingletonClass ι] {C R : ℝ}
    (h : Eigenbox H U E ψ) (hv : 0 < V)
    (hH : ∀ i, ∑ j, ‖H i j‖ ≤ C*V)
    (hq : ∀ i j, H i j ≠ 0 → ‖q i - q j‖ ≤ R*|p|) :
    m1 (boxS U E V ψ q) ≤ C*R^2*p^2 := by
  have h₀ : V*m1 (boxS U E V ψ q) ≤ ‖star ψ ⬝ᵥ (doubleCharge H q *ᵥ ψ)‖ := by
    rw [fsum_identity h hv,Complex.norm_real,Real.norm_eq_abs]
    exact le_abs_self _
  have hh (i j : ι) : ‖doubleCharge H q i j‖ ≤ (R*|p|)^2 * ‖H i j‖ := by
    rw [double_entry,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    by_cases he : H i j = 0
    · simp [he]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hq i j he) _)
      (norm_nonneg _)
  apply le_of_mul_le_mul_left _ hv
  refine (h₀.trans (form_abs _ _)).trans ?_
  calc
    _ ≤ (R*|p|)^2 * ∑ i, ∑ j, ‖H i j‖*(‖ψ i‖*‖ψ j‖) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [← mul_assoc ((R*|p|)^2)]
      exact mul_le_mul_of_nonneg_right (hh i j) (by positivity)
    _ ≤ (R*|p|)^2*(C*V) := mul_le_mul_of_nonneg_left (schur h hH) (sq_nonneg _)
    _ = _ := by rw [mul_pow,sq_abs]; ring

end Pinch
