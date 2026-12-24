module

public import Pinch.Support

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Complex (I)

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
    {T : α → Matrix ι ι ℂ} {Q : α → β → Matrix ι ι ℂ}
    {x : α → ℝ} {u : α × β → ℝ} {ψ q : ι → ℂ} {V p K R : ℝ}

lemma contact_diff (T : α → Matrix ι ι ℂ) (Q : α → β → Matrix ι ι ℂ)
    (u : α × β → ℝ) (ψ : ι → ℂ) (V : ℝ) :
    Differentiable ℂ (contact T Q u ψ V) := by
  refine Differentiable.div_const (Differentiable.fun_sum fun a _ =>
    Differentiable.fun_sum fun b _ => Differentiable.fun_sum fun c _ => ?_) _
  exact (((vertex_deriv _).mul (vertex_deriv _)).const_mul _).mul_const _

lemma contact_bound (hn : sqMass ψ = 1) (hv : 0 < V)
    (hu : ∀ e, |u e| ≤ R)
    (hk : ∑ a, ∑ b, ∑ c, ‖bracket (Q a c) (bonds T Q (a,b))‖ ≤ K*V)
    {z : ℂ} (hz : ∀ y : ℝ, |y| ≤ R → ‖vertex y z‖ ≤ budget R) :
    ‖contact T Q u ψ V z‖ ≤ budget R^2 * K := by
  rw [contact,norm_div,Complex.norm_real,Real.norm_of_nonneg hv.le,div_le_iff₀ hv,
    mul_assoc (budget R^2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hk (sq_nonneg _))
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,norm_mul]
  refine mul_le_mul ?_ (norm_expect hn _) (norm_nonneg _) (sq_nonneg _)
  rw [sq]
  exact mul_le_mul (hz _ (hu _)) (hz _
    (by rw [abs_neg]; apply hu)) (norm_nonneg _) (budget_pos R).le

lemma bracket_univ_right {A : Type*} [CStarAlgebra A] (B : A) (X : α → A) :
    bracket B (∑ a, X a) = ∑ a, bracket B (X a) := by
  simp [bracket,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]

omit [Fintype ι] in
lemma diag_star (q : ι → ℂ) : star (diagonal q) = diagonal (star q) := by
  ext i j
  by_cases h : i = j <;> simp [h,Ne.symm]

lemma contact_exact (h : ∀ a, Supported (T a) (Q a) (diagonal q) (x a)
    (fun b => u (a,b)) p) (ψ : ι → ℂ) (V : ℝ) :
    expect ψ (doubleCharge (∑ a, T a) q) / ↑V =
      (p:ℂ)^2 * contact T Q u ψ V p := by
  change expect ψ (bracket (diagonal (star q))
    (bracket (∑ a, T a) (diagonal q))) / _ = _
  rw [← diag_star,bracket_sum,bracket_univ_right,contact,← mul_div_assoc]
  have hw (A : Matrix ι ι ℂ) : expect ψ A = expectation ψ A := rfl
  simp only [hw,map_sum,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(h a).double]
  simp only [bonds,map_smul,map_sum,smul_eq_mul,Finset.mul_sum]

lemma bond_exact (h : ∀ a, Supported (T a) (Q a) (diagonal q) (x a)
    (fun b => u (a,b)) p) :
    I • bracket (∑ a, T a) (diagonal q) =
      (p:ℂ) • axisCurrent (bonds T Q) (fun e => x e.1) u p := by
  rw [bracket_sum,axisCurrent,Fintype.sum_prod_type,Finset.smul_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => (h a).current

end Pinch
