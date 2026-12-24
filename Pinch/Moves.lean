module

public import Pinch.Commutator

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {ι Λ α : Type*} [Fintype Λ] {n : ι → Λ → ℝ} {phase : Λ → ℂ}
    {p R V C : ℝ}

lemma phase_displacement (t : ℝ) : ‖Complex.exp (Complex.I * ↑t) - 1‖ ≤ |t| := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul]
  have h := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x:=t/2)) (abs_nonneg (2:ℝ))
  exact h.trans_eq (by rw [← abs_mul,mul_div_cancel₀ _ (by norm_num)])

lemma rho_diff {i j : ι} (hc : ∑ y, (n i y - n j y) = 0)
    {u : ℂ} {x : Λ → ℝ} (hu : ‖u‖ = 1)
    (hφ : ∀ y, n i y ≠ n j y → phase y = u * Complex.exp (Complex.I * ↑(p*x y)))
    (hx : ∑ y, |x y| * |n i y - n j y| ≤ R) :
    ‖rho n phase i - rho n phase j‖ ≤ R*|p| := by
  have hz : ∑ y, u * ↑(n i y-n j y) = 0 := by
    rw [← Finset.mul_sum,← Complex.ofReal_sum,hc,Complex.ofReal_zero,mul_zero]
  have heq : rho n phase i - rho n phase j =
      ∑ y, (phase y - u) * ↑(n i y - n j y) := by
    simp_rw [sub_mul,Finset.sum_sub_distrib,hz,sub_zero,Complex.ofReal_sub,mul_sub,
      Finset.sum_sub_distrib]
    rfl
  rw [heq]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hx (abs_nonneg _)))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro y _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  by_cases hh : n i y = n j y
  · simp [hh]
  rw [hφ y hh,← mul_sub_one,norm_mul,hu,one_mul]
  exact (mul_le_mul_of_nonneg_right (phase_displacement _) (abs_nonneg _)).trans_eq
    (by rw [abs_mul]; ring)

variable [Fintype ι] [Fintype α] {P : α → Matrix ι ι ℂ}

lemma LocalMoves.row (hm : LocalMoves P n phase p V C R) (i : ι) :
    ∑ j, ‖(∑ e, P e) i j‖ ≤ C*V := by
  simp only [Matrix.sum_apply]
  refine (Finset.sum_le_sum (fun j _ => norm_sum_le _ _)).trans ?_
  rw [Finset.sum_comm]
  exact hm.1 i

lemma LocalMoves.difference (hm : LocalMoves P n phase p V C R) (i j : ι)
    (hij : (∑ e, P e) i j ≠ 0) :
    ‖rho n phase i - rho n phase j‖ ≤ R*|p| := by
  rw [Matrix.sum_apply] at hij
  obtain ⟨e,_,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  obtain ⟨hc,u,x,hu,hφ,hx⟩ := hm.2 e i j he
  exact rho_diff hc hu hφ hx

theorem finite_sum_rule [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {H U : Matrix ι ι ℂ} {E : ι → ℝ} {ψ : ι → ℂ} (h : Eigenbox H U E ψ) (hv : 0 < V)
    (hm : LocalMoves P n phase p V C R) (hs : H = ∑ e, P e) :
    m1 (boxS U E V ψ (rho n phase)) ≤ C*R^2*p^2 := by
  subst H
  exact fsum_upper h hv hm.row hm.difference

end Pinch
