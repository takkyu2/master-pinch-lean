module

public import Pinch.PathBox
public import Pinch.Contact
public import Pinch.Lines

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Complex (I)

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
    (T : α → Matrix ι ι ℂ) (q : α → β → ι → ℝ) (u : α × β → ℝ)

/-- Elementary matrix entries indexed by anchor and configuration pair so simultaneous jumps with distinct anchors remain resolved. -/
def pieces (e : α × ι × ι) :=
  Matrix.single e.2.1 e.2.2 (T e.1 e.2.1 e.2.2)

def travel (e : α × ι × ι) :=
  ∑ b, u (e.1,b) * (q e.1 b e.2.1 - q e.1 b e.2.2)

def diagQ (a : α) (b : β) := diagonal (fun i => (q a b i : ℂ))

lemma pieces_eq (f : α × ι × ι → ℂ) (i j : ι) :
    (∑ e, f e • pieces T e) i j = ∑ a, f (a,i,j) * T a i j := by
  simp [pieces,Matrix.sum_apply,Matrix.single_apply,smul_eq_mul,
    Fintype.sum_prod_type,ite_and]

lemma sum_pieces : (∑ e, pieces T e) = ∑ a, T a := by
  ext i j
  simpa [Matrix.sum_apply] using pieces_eq T (fun _ => 1) i j

lemma jump_adjoint (hT : ∀ a, (T a)ᴴ = T a) :
    (jumpJ (pieces T) (travel q u))ᴴ = jumpJ (pieces T) (travel q u) := by
  ext i j
  simp only [jumpJ,conjTranspose_apply,pieces_eq,star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : star (T a j i) = T a i j := congrArg (fun M => M i j) (hT a)
  have hd : travel q u (a,j,i) = -travel q u (a,i,j) := by
    simp [travel,← Finset.sum_neg_distrib,← mul_neg,neg_sub]
  rw [hd,star_mul,h,Complex.star_def]
  simp
  ring

lemma longitudinal (x : α × β → ℝ) :
    jumpJ (pieces T) (travel q u) =
      I • axisCurrent (bonds T (diagQ q)) x u 0 := by
  ext i j
  rw [jumpJ,pieces_eq,axisCurrent,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,
    Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [travel,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Complex.ofReal_zero,plane_zero,vertex_zero,bonds,localCurrent,diagQ,bracket,
    Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,mul_diagonal,diagonal_mul,
    Complex.ofReal_mul,Complex.ofReal_sub]
  linear_combination (I * u (a,b) * (↑(q a b i) - ↑(q a b j)) * T a i j) *
    Complex.I_sq

lemma kick_matrix :
    (∑ a, ∑ b, ∑ c,
      (-I * (vertex (u (a,b)) 0 * vertex (-u (a,c)) 0)) •
        bracket (diagQ q a c) (bonds T (diagQ q) (a,b))) =
      ∑ e, (-(travel q u e:ℂ)^2) • pieces T e := by
  ext i j
  rw [pieces_eq]
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [travel,Complex.ofReal_sum,sq,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_neg_distrib,neg_mul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [vertex_zero,bonds,localCurrent,diagQ,bracket,Matrix.smul_apply,
    smul_eq_mul,Matrix.sub_apply,mul_diagonal,diagonal_mul,
    Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_neg]
  have h : Complex.I^4 = 1 := by rw [show (4:ℕ) = 2*2 by decide,pow_mul,Complex.I_sq]; norm_num
  ring_nf
  rw [h]
  ring

lemma kick_contact (ψ : ι → ℂ) (V : ℝ) :
    (contact T (diagQ q) u ψ V 0).re = jumpK (pieces T) (travel q u) ψ / V := by
  have h := congrArg (expectation ψ) (kick_matrix T q u)
  simp only [map_sum,map_smul,smul_eq_mul] at h
  unfold contact jumpK
  rw [Complex.div_ofReal_re]
  congr 1
  change (∑ a, ∑ b, ∑ c, (-I * (vertex (u (a,b)) 0 * vertex (-u (a,c)) 0)) *
    expectation ψ (bracket (diagQ q a c) (bonds T (diagQ q) (a,b)))).re = _
  rw [h,Complex.re_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Complex.ofReal_pow,← Complex.ofReal_neg,Complex.re_ofReal_mul]
  rfl

end Pinch
