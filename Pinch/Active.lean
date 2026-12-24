module

public import Pinch.LayerSums

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {L N d R : ℕ} {J : ℝ}
    {u : Fin N → Cell L} {T : Cell L → Matrix (Config L d) (Config L d) ℂ}
    {n : Cell L → Fin d → ℝ}
variable {r : ℕ}

def nearby (u : Fin N → Cell L) (k : Fin (r+1)) :=
  ((squareLayer L k) ×ˢ (Finset.univ : Finset (Fin N))).image (fun x => x.1-u x.2)

lemma nearby_card (u : Fin N → Cell L) (k : Fin r) : (nearby u k.succ).card ≤ 4*r*N := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (layer_bound L k)

lemma mem_nearby {a : Cell L} {k : Fin (r+1)} {b : Fin N}
    (h : depth r (a+u b) = k) : a ∈ nearby u k :=
  Finset.mem_image.mpr ⟨(a+u b,b),Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,Finset.mem_univ _⟩,add_sub_cancel_right _ _⟩

lemma row_est (h : CellTerms T n u R J) (hJ : 0 < J) (i : Config L d) (S : Finset (Cell L)) :
    (∑ j, ‖(∑ a ∈ S, T a) i j‖) ≤ S.card * ((d:ℝ)^N * J) := by
  simp_rw [Matrix.sum_apply]
  refine (Finset.sum_le_sum fun j _ => norm_sum_le _ _).trans ?_
  rw [Finset.sum_comm]
  simpa using Finset.sum_le_sum (s:=S) fun a _ => h.row hJ a i

lemma layer_row (h : CellTerms T n u R J) (hJ : 0 < J) (i : Config L d) (k : Fin r) :
    (∑ j, if layerSum r n i k.succ = layerSum r n j k.succ then 0 else
      ‖(∑ z, T z) i j‖) ≤ (4*N*(d:ℝ)^N*J)*r := by
  refine le_trans (b:=(∑ j, ‖(∑ a ∈ nearby u k.succ, T a) i j‖)) ?_
    ((row_est h hJ i _).trans ?_)
  · refine Finset.sum_le_sum (fun j _ => ?_)
    split
    · exact norm_nonneg _
    · rename_i hn
      rw [Matrix.sum_apply,Matrix.sum_apply]
      apply le_of_eq
      congr 1
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro a _ ha
      by_contra hij
      apply hn
      refine Finset.sum_congr rfl fun z hz => ?_
      have he : i z = j z := (h.localTerm a).outside hij fun b hb =>
        ha (mem_nearby (hb.symm ▸ (Finset.mem_filter.mp hz).2 : depth r (a+u b) = k.succ))
      rw [he]
  · have hb := Nat.cast_le (α:=ℝ) |>.mpr (nearby_card u k)
    push_cast at hb
    exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (d:ℝ)^N*J)).trans_eq (by ring)

end Pinch
