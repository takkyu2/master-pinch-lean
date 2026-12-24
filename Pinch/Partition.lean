module

public import Pinch.CutTensor
public import Pinch.EnergyFloor

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

open scoped Classical
open Matrix

variable {L N d R : ℕ} {J : ℝ}
    {u : Fin N → Cell L} {T : Cell L → Matrix (Config L d) (Config L d) ℂ}
    {n : Cell L → Fin d → ℝ}
variable {r : ℕ}

def inTerms (r : ℕ) (u : Fin N → Cell L) :=
  Finset.univ.filter (fun a => ∀ b, inside r (a+u b))

def outsideTerms (r : ℕ) (u : Fin N → Cell L) :=
  Finset.univ.filter (fun a => a ∉ inTerms r u ∧ ∀ b, ¬inside r (a+u b))

def crosses (r : ℕ) (u : Fin N → Cell L) :=
  Finset.univ.filter (fun a => (∃ b, inside r (a+u b)) ∧ (∃ b, ¬inside r (a+u b)))

lemma open_eq (r : ℕ) (u : Fin N → Cell L) (T : Cell L → Matrix (Config L d) (Config L d) ℂ) :
    openBox r u T = ∑ a ∈ inTerms r u, T a := by
  rw [inTerms,Finset.sum_filter]
  rfl

lemma split_cell (r : ℕ) (u : Fin N → Cell L) (T : Cell L → Matrix (Config L d) (Config L d) ℂ) :
    ∑ a, T a = openBox r u T + (∑ a ∈ outsideTerms r u, T a) + ∑ a ∈ crosses r u, T a := by
  rw [open_eq, outsideTerms,crosses,Finset.sum_filter,Finset.sum_filter,
    inTerms,Finset.sum_filter,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases ha : ∀ b, inside r (a+u b)
  · rw [ite_eq_left ha,ite_eq_right (fun he => he.1 ha),
      ite_eq_right (fun he => he.2.choose_spec (ha he.2.choose))]
    simp
  · have hn := not_forall.mp ha
    rw [ite_eq_right ha]
    by_cases he : ∃ b, inside r (a+u b)
    · rw [ite_eq_right (fun hh => hh.2 he.choose he.choose_spec),ite_eq_left ⟨he,hn⟩]
      simp
    · rw [ite_eq_left ⟨ha,not_exists.mp he⟩,ite_eq_right (fun hh => he hh.1)]
      simp


lemma crosses_card (h : ∀ b, taxi 0 (u b) ≤ R) (hr : r ≤ L+1) :
    (crosses r u).card ≤ 2*R*(4*r*N) := by
  let F := Finset.univ.filter (fun k : Fin r => k.val < 2*R)
  have hc : F.card ≤ 2*R := by
    rw [← Finset.card_range (2*R)]
    refine Finset.card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn
    exact fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
  have hs : crosses r u ⊆ F.biUnion (fun k => nearby u k.succ) := by
    intro a ha
    obtain ⟨⟨b,hb⟩,⟨c,hc'⟩⟩ := (Finset.mem_filter.mp ha).2
    rw [depth_pos] at hb hc'
    have ht := depth_lip hr (a+u b) (a+u c)
    have hh := taxi_triangle (a+u b) a (a+u c)
    rw [taxi_comm (a+u b) a,taxi_shift,taxi_shift] at hh
    have h₁ := h b
    have h₂ := h c
    let k : Fin r := ⟨(depth r (a+u b)).val-1,by omega⟩
    have hk : depth r (a+u b) = k.succ := Fin.ext (by simp only [k,Fin.val_succ]; omega)
    refine Finset.mem_biUnion.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,mem_nearby hk⟩
    dsimp [k]
    omega
  refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum fun k _ => nearby_card u k).trans ?_
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hc

lemma boundary_est (h : CellTerms T n u R J) (hJ : 0 < J) (hr : r ≤ L+1) (i : Config L d) :
    (∑ j, ‖(∑ a ∈ crosses r u, T a) i j‖) ≤ (8*R*N*(d:ℝ)^N*J) * r := by
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (crosses_card h.2.1 hr)
  push_cast at hc
  exact (row_est h hJ i _).trans
    ((mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (d:ℝ)^N*J)).trans_eq (by ring))

lemma CellTerms.partial_hermitian (h : CellTerms T n u R J) (A : Finset (Cell L)) :
    (∑ a ∈ A, T a).IsHermitian := by
  rw [IsHermitian,conjTranspose_sum]
  exact Finset.sum_congr rfl fun a _ => (h.2.2.2 a).1

end Pinch
