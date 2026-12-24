module

public import Pinch.Active

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {L N d R : ℕ} {J : ℝ}
    {u : Fin N → Cell L} {T : Cell L → Matrix (Config L d) (Config L d) ℂ}
    {n : Cell L → Fin d → ℝ}
variable {r : ℕ} {a : Cell L} {i j : Config L d}

lemma conserved (h : CellTerms T n u R J) (hij : T a i j ≠ 0) :
    (∑ z, n z (i z)) = ∑ z, n z (j z) := by
  have ht := congrArg (fun B => B i j) (h.2.2.2 a).2.2.1.eq
  simp only [Finset.mul_sum,Finset.sum_mul,Matrix.sum_apply,cellQ,Matrix.diagonal_mul,
    Matrix.mul_diagonal] at ht
  rw [← Finset.sum_mul,← Finset.mul_sum,mul_comm (T a i j),mul_left_inj' hij] at ht
  exact_mod_cast ht.symm

lemma depth_weight (h : CellTerms T n u R J) (hJ : 0 < J)
    (hr : r ≤ L+1) (hij : T a i j ≠ 0) :
    ∑ k, |(k.val:ℝ)-(depth r a).val| * |layerSum r n i k - layerSum r n j k| ≤
      2 * R * N * J := by
  let f := fun z => |((depth r z).val:ℝ)-(depth r a).val| * |n z (i z)-n z (j z)|
  let S := Finset.univ.image (fun b => a+u b)
  have he : ∑ k, |(k.val:ℝ)-(depth r a).val| * |layerSum r n i k - layerSum r n j k|
      ≤ ∑ z, f z := by
    rw [← sum_layers r f]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [layerSum,layerSum,← Finset.sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z hz => by simp only [f,(Finset.mem_filter.mp hz).2]
  refine he.trans ?_
  have hS : ∑ z, f z = ∑ z ∈ S, f z := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro z _ hz
    have ho : i z = j z := (h.localTerm a).outside hij fun b hb =>
      hz (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,hb⟩)
    simp [f,ho]
  have hf (z) (hz : z ∈ S) : f z ≤ R * (J + J) := by
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hz
    exact mul_le_mul (depth_spread hr (by rw [taxi_shift]; exact h.2.1 b))
      ((abs_sub _ _).trans (add_le_add (h.2.2.1 _ _) (h.2.2.1 _ _))) (abs_nonneg _) (by positivity)
  rw [hS]
  refine (Finset.sum_le_sum hf).trans ?_
  have hc : (S.card:ℝ) ≤ N := by
    exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_univ.trans (Fintype.card_fin N)) :
      S.card ≤ N)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ R*(J+J))).trans_eq (by ring)

def layerBudget (N d R : ℕ) (J : ℝ) :=
  1+4*J+4*N*(d:ℝ)^N*J+2*R*N*J

lemma layerBudget_pos (N d R : ℕ) (hJ : 0 < J) : 0 < layerBudget N d R J := by
  unfold layerBudget
  positivity

lemma CellTerms.layers (h : CellTerms T n u R J) (hJ : 0 < J) (hr : r ≤ L+1) :
    Layers (∑ z, T z) (totalIn r n) r (layerBudget N d R J) := by
  have h₁ : 0 ≤ 4*N*(d:ℝ)^N*J := by positivity
  have h₂ : 0 ≤ 2*(R:ℝ)*N*J := by positivity
  refine ⟨layerSum r n,layer_total r n,fun i k => (layer_abs h hJ i k).trans ?_,
    fun i k => (layer_row h hJ i k).trans ?_,fun i j hij => ?_⟩
  · exact mul_le_mul_of_nonneg_right (by unfold layerBudget; linarith) (by positivity)
  · exact mul_le_mul_of_nonneg_right (by unfold layerBudget; linarith) (by positivity)
  rw [Matrix.sum_apply] at hij
  obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  refine ⟨?_,(depth r a).val,(depth_weight h hJ hr ha).trans (by unfold layerBudget; linarith)⟩
  rw [Finset.sum_sub_distrib]
  unfold layerSum
  rw [sum_layers,sum_layers,conserved h ha,sub_self]

end Pinch
