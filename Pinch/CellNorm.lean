module

public import Pinch.Tensor
public import Pinch.Evolution
public import Pinch.Shells

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {L N d R : ℕ} {J : ℝ}
    {u : Fin N → Cell L} {T : Cell L → Matrix (Config L d) (Config L d) ℂ}
    {n : Cell L → Fin d → ℝ}

lemma cellQ_star (n : Cell L → Fin d → ℝ) (z : Cell L) :
    star (cellQ n z) = cellQ n z := by
  ext i j : 1
  by_cases hij : i = j <;> simp [cellQ,hij,Ne.symm]

lemma CellTerms.norm_charge (h : CellTerms T n u R J) (hJ : 0 < J) (z : Cell L) :
    ‖cellQ n z‖ ≤ J := by
  rw [cellQ, Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg hJ.le]
  intro i
  simpa using h.2.2.1 z (i z)

lemma CellTerms.norm_bond (h : CellTerms T n u R J) (hJ : 0 < J) (e : Cell L × Fin N) :
    ‖bonds T (onsite n u) e‖ ≤ 2*J^2 := by
  unfold bonds localCurrent onsite
  rw [norm_smul,Complex.norm_I,one_mul]
  refine (bracket_norm _ _).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h.2.2.2 e.1).2.1 (by norm_num))
    (h.norm_charge hJ _) (norm_nonneg _) (by positivity)

def selectCell (T : Cell L → Matrix (Config L d) (Config L d) ℂ)
    (n : Cell L → Fin d → ℝ) (u : Fin N → Cell L) (a : Cell L) :
    Option (Fin N) → Matrix (Config L d) (Config L d) ℂ
  | none => T a
  | some i => bonds T (onsite n u) (a,i)

lemma CellTerms.select (h : CellTerms T n u R J) (hJ : 0 < J)
    (a : Cell L) (t : Option (Fin N)) :
    let A := selectCell T n u a t
    Lives u a A ∧ star A = A ∧ ‖A‖ ≤ J+2*J^2 := by
  have ht := (h.2.2.2 a)
  have hs : star (T a) = T a := ht.1
  cases t with
  | none => exact ⟨h.localTerm a,hs,ht.2.1.trans (le_add_of_nonneg_right (by positivity))⟩
  | some i =>
    refine ⟨(h.localTerm a).current n i,?_,(h.norm_bond hJ (a,i)).trans
      (le_add_of_nonneg_left hJ.le)⟩
    change star (localCurrent (T a) (cellQ n (a+u i))) = _
    rw [localCurrent,bracket,star_smul,star_sub,star_mul,star_mul,hs,cellQ_star,
      Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,neg_sub]
    rfl

lemma CellTerms.total_bound (h : CellTerms T n u R J) (hJ : 0 < J) :
    (∑ a, ∑ i, ∑ k, ‖bracket (onsite n u a k) (bonds T (onsite n u) (a,i))‖) ≤
      (4 * N^2 * J^3) * ((L:ℝ)+1)^2 := by
  have hb (a i k) : ‖bracket (onsite n u a k) (bonds T (onsite n u) (a,i))‖ ≤
      2*J*(2*J^2) :=
    (bracket_norm _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (h.norm_charge hJ _) (by norm_num)) (h.norm_bond hJ _) (norm_nonneg _) (by positivity))
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun k _ => hb a i k).trans_eq ?_
  simp [Cell,ZMod.card]
  ring

end Pinch
