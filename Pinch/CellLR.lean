module

public import Pinch.CellNorm

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {L N d R : ℕ} {J : ℝ}
    {u : Fin N → Cell L} {T : Cell L → Matrix (Config L d) (Config L d) ℂ}
    {n : Cell L → Fin d → ℝ}

def cellSpeed (R : ℕ) (J : ℝ) := speed (J+2*J^2) (countBall R) (2*R)

lemma countBall_pos (R : ℕ) : 0 < countBall R := by unfold countBall; positivity

lemma cellSpeed_pos (R : ℕ) (hJ : 0 < J) : 0 < cellSpeed R J := by
  have := countBall_pos R
  unfold cellSpeed speed
  positivity

lemma CellTerms.pairLocal (h : CellTerms T n u R J) (hJ : 0 < J)
    {a C v : ℝ} (hC : 2*(J+2*J^2)^2 ≤ C) (hv : cellSpeed R J ≤ v)
    (ha : 8*a*v ≤ 1) :
    PairLocal (∑ z, T z) (bonds T (onsite n u)) (radius R) a C v := by
  let κ := Cell L × Option (Fin N)
  let g : Cell L → κ := fun z => (z,none)
  let idx : Cell L × Fin N → κ := fun e => (e.1,some e.2)
  let X := fun i : κ => Complex.I • selectCell T n u i.1 i.2
  let P := Finset.univ.image g
  let Nb := fun i : κ => (neighbors i.1 R).image g
  let δ := fun (f : Cell L × Fin N) (i : κ) => ((taxi i.1 f.1 - 2*R : ℕ) : ℝ)
  have hfar (i j : κ) (ht : 2*R < taxi i.1 j.1) :
      Commute (selectCell T n u i.1 i.2) (selectCell T n u j.1 j.2) :=
    (h.select hJ i.1 i.2).1.commute (h.select hJ j.1 j.2).1 (taxi_disjoint h.2.1 ht)
  have hg : Function.Injective g := fun _ _ he => congrArg Prod.fst he
  have hn : 0 < countBall R := countBall_pos R
  refine ⟨κ,inferInstance,X,P,Nb,idx,δ,J+2*J^2,countBall R,2*R,by positivity,by positivity,hC,hv,
    ?_,fun e => rfl,?_,?_⟩
  · unfold P
    rw [Finset.sum_image hg.injOn, Finset.smul_sum]
    rfl
  · intro f
    refine ⟨(h.norm_bond hJ f).trans (le_add_of_nonneg_left hJ.le), fun i => ?_⟩
    obtain ⟨_,h₁,h₂⟩ := h.select hJ i.1 i.2
    refine ⟨?_,?_,?_,Finset.image_subset_image (Finset.subset_univ _),?_,?_,?_⟩
    · unfold X
      rw [star_smul,Complex.star_def,Complex.conj_I,h₁,neg_smul]
    · simpa [X,norm_smul] using h₂
    · intro hd
      unfold δ at hd
      have ht : 2*R < taxi i.1 f.1 := Nat.sub_pos_iff_lt.mp (by exact_mod_cast hd)
      exact ((hfar i (idx f) ht).smul_left Complex.I).eq
    · exact_mod_cast Finset.card_image_le.trans (neighbors_card i.1 R)
    · intro j hj hne
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hj
      have ht : 2*R < taxi i.1 z := by
        by_contra! hz
        exact hne (Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩))
      exact (((hfar i (g z) ht).smul_left Complex.I).smul_right Complex.I).eq
    · intro j hj
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hj
      have hv' := (Finset.mem_filter.mp hz).2
      have hg' := taxi_triangle i.1 z f.1
      dsimp [δ,g]
      exact_mod_cast (show taxi i.1 f.1 - 2*R ≤ taxi z f.1 - 2*R + 2*R by omega)
  · intro e f
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) ha

end Pinch
