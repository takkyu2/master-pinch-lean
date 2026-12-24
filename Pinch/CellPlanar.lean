module

public import Pinch.CellSupport
public import Pinch.Contact

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {L N d R : ℕ} {J : ℝ}
    {u : Fin N → Cell L} {T : Cell L → Matrix (Config L d) (Config L d) ℂ}
    {n : Cell L → Fin d → ℝ}

lemma lift_bound (a b : Cell L) : |posX (b-a)| ≤ (taxi a b:ℝ) := by
  unfold posX taxi
  change |((b.1-a.1).valMinAbs : ℝ)| ≤ _
  have he (x : ℤ) : |(x:ℝ)| = (x.natAbs:ℝ) := by
    cases x <;> simp
    rw [abs_of_nonpos (by exact add_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg _)))]
    ring
  rw [he]
  exact Nat.cast_le.mpr (Nat.le_add_right _ _)

def pairLift (e : (Cell L × Fin N) × (Cell L × Fin N)) := posX (e.2.1 - e.1.1)

lemma cellPlanar (hu : ∀ i, taxi 0 (u i) ≤ R) {C : ℝ}
    (h₁ : (exp (2*R)+1)^2*exp (2*R) ≤ C) (h₂ : (N:ℝ)^2*countBall R ≤ C) :
    Planar (deltaX u) pairLift (radius R) (((L:ℝ)+1)^2) C := by
  refine ⟨2*R,by positivity,h₁,?_,?_,?_⟩
  · intro e
    have h := lift_bound 0 (u e.2)
    rw [sub_zero] at h
    exact h.trans (by exact_mod_cast ((hu e.2).trans (by omega : R ≤ 2*R)))
  · intro e
    refine (lift_bound _ _).trans ?_
    unfold radius
    exact_mod_cast (show taxi e.1.1 e.2.1 ≤ taxi e.1.1 e.2.1 - 2*R + 2*R by omega)
  · intro m
    have hh := Nat.cast_le (α:=ℝ) |>.mpr (shell_card L N R m)
    push_cast at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂
      (sq_nonneg _)) (by positivity))

lemma conj_expect {ι : Type*} [Fintype ι] (ψ : ι → ℂ) (A : Matrix ι ι ℂ) :
    conj (expect ψ A) = expect ψ (star A) := by
  rw [expect,← Complex.star_def,← Matrix.star_dotProduct,Matrix.star_mulVec,expect,
    Matrix.dotProduct_mulVec]
  rfl

lemma cellContact (h : CellTerms T n u R J) (ψ : Config L d → ℂ) (V : ℝ) :
    let z := contact T (onsite n u) (deltaX u) ψ V 0
    (z.re:ℂ) = z := by
  apply Complex.conj_eq_iff_re.mp
  unfold contact
  rw [map_div₀,Complex.conj_ofReal,map_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hx : star (bonds T (onsite n u) (a,i)) = bonds T (onsite n u) (a,i) :=
    local_star (h.supported a (grid_zero L)) i
  have hy : star (onsite n u a k) = onsite n u a k := cellQ_star _ _
  have hq : star (bracket (onsite n u a k) (bonds T (onsite n u) (a,i))) =
      -bracket (onsite n u a k) (bonds T (onsite n u) (a,i)) := by
    rw [bracket,star_sub,star_mul,star_mul,hx,hy,neg_sub]
  rw [map_mul,conj_expect,hq,expect,Matrix.neg_mulVec,dotProduct_neg,vertex_zero,vertex_zero]
  simp only [expect,map_neg,map_mul,Complex.conj_I,Complex.conj_ofReal]
  ring

end Pinch
