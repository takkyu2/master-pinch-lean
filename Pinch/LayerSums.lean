module

public import Pinch.Depth

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {L N d R : ℕ} {J : ℝ}
    {u : Fin N → Cell L} {T : Cell L → Matrix (Config L d) (Config L d) ℂ}
    {n : Cell L → Fin d → ℝ}
variable {r : ℕ} {a : Cell L}

lemma matrix_basis_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (i j : ι) : ‖A i j‖ ≤ ‖A‖ := by
  let x := EuclideanSpace.single j (1 : ℂ)
  have h := (PiLp.norm_apply_le _ i).trans (Matrix.l2_opNorm_mulVec A x)
  change ‖(A *ᵥ x.ofLp) i‖ ≤ _ at h
  simpa [x,EuclideanSpace.single,PiLp.ofLp_single,Matrix.mulVec_single_one] using h

lemma CellTerms.row (h : CellTerms T n u R J) (hJ : 0 < J) (a : Cell L) (i : Config L d) :
    (∑ j, ‖T a i j‖) ≤ (d:ℝ)^N * J := by
  let S := Finset.univ.filter (fun j => T a i j ≠ 0)
  let f := fun j : ↥S => fun b : Fin N => j.val (a+u b)
  have hi : Function.Injective f := by
    intro j k he
    apply Subtype.ext
    funext z
    by_cases hz : ∀ b, a+u b ≠ z
    · exact ((h.localTerm a).outside (Finset.mem_filter.mp j.property).2 hz).symm.trans
        ((h.localTerm a).outside (Finset.mem_filter.mp k.property).2 hz)
    push Not at hz
    obtain ⟨b,rfl⟩ := hz
    exact congrFun he b
  have hc : S.card ≤ d^N := by simpa using Fintype.card_le_of_injective _ hi
  have hs : (∑ j, ‖T a i j‖) = ∑ j ∈ S, ‖T a i j‖ := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro j _ hj
    simp [S] at hj
    simp [hj]
  rw [hs]
  refine (Finset.sum_le_sum (fun j _ => (matrix_basis_bound _ i j).trans (h.2.2.2 a).2.1)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hJ.le

def layerSum (r : ℕ) (n : Cell L → Fin d → ℝ) (i : Config L d) (k : Fin (r+1)) :=
  ∑ z ∈ squareLayer L k, n z (i z)

lemma sum_layers {F : Type*} [AddCommMonoid F] (r : ℕ) (f : Cell L → F) :
    (∑ k, ∑ z ∈ squareLayer L (r:=r) k, f z) = ∑ z, f z := by
  unfold squareLayer
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

lemma layer_total (r : ℕ) (n : Cell L → Fin d → ℝ) (i : Config L d) :
    totalIn r n i = ∑ k : Fin r, layerSum r n i k.succ := by
  let f := fun z => if (depth (L:=L) r z).val > 0 then n z (i z) else 0
  have he : totalIn r n i = ∑ z, f z := by
    refine Finset.sum_congr rfl fun z _ => ?_
    exact if_congr depth_pos rfl rfl
  rw [he,← sum_layers r f,Fin.sum_univ_succ]
  have hz : ∑ z ∈ squareLayer L (0:Fin (r+1)), f z = 0 := by
    exact Finset.sum_eq_zero fun z h => by simp [f,(Finset.mem_filter.mp h).2]
  rw [hz,zero_add]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z h => ?_
  simp [f,(Finset.mem_filter.mp h).2]

lemma layer_abs (h : CellTerms T n u R J) (hJ : 0 < J) (i : Config L d) (k : Fin r) :
    |layerSum r n i k.succ| ≤ 4 * J * r := by
  unfold layerSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun z _ => h.2.2.1 z (i z)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,mul_right_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast layer_bound L k) hJ.le

end Pinch
