module

public import Pinch.CellNorm

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {L r : ℕ}

def level (r x : ℕ) := min (x+1) (r-x)

def depth (r : ℕ) (a : Cell L) : Fin (r+1) :=
  ⟨min (level r a.1.val) (level r a.2.val), by unfold level; omega⟩

lemma depth_pos {z : Cell L} : inside r z ↔ 0 < (depth r z).val := by
  simp only [inside,depth,level]
  omega

lemma level_lip (hr : r ≤ L+1) (a b : ZMod (L+1)) :
    level r a.val ≤ level r b.val + (b-a).valMinAbs.natAbs := by
  have ha := a.val_lt
  have hb := b.val_lt
  unfold level
  rcases le_total a.val b.val with h|h
  · rw [ZMod.valMinAbs_natAbs_eq_min,ZMod.val_sub h]
    omega
  · rw [← neg_sub a,ZMod.natAbs_valMinAbs_neg,ZMod.valMinAbs_natAbs_eq_min,ZMod.val_sub h]
    omega

lemma depth_lip (hr : r ≤ L+1) (a b : Cell L) :
    (depth r a).val ≤ (depth r b).val + taxi a b := by
  have h := level_lip hr a.1 b.1
  have g := level_lip hr a.2 b.2
  dsimp only [depth,taxi]
  omega

lemma depth_spread {a b : Cell L} {R : ℕ} (hr : r ≤ L+1) (h : taxi a b ≤ R) :
    |((depth r b).val:ℝ) - (depth r a).val| ≤ R := by
  have h₁ := depth_lip hr a b
  have h₂ := depth_lip hr b a
  rw [taxi_comm] at h₂
  rw [abs_le,neg_le_sub_iff_le_add,sub_le_iff_le_add]
  exact_mod_cast (show (depth r a).val ≤ (depth r b).val + R ∧
    (depth r b).val ≤ R+(depth r a).val by omega)

def squareLayer (L : ℕ) (k : Fin (r+1)) :=
  Finset.univ.filter (fun z : Cell L => depth r z = k)

lemma layer_bound (L : ℕ) (k : Fin r) : (squareLayer L k.succ).card ≤ 4*r := by
  let S := squareLayer L k.succ
  have hd (z : ↥S) : min (level r z.val.1.val) (level r z.val.2.val) = k.val+1 :=
    congrArg Fin.val ((Finset.mem_filter.mp z.property).2)
  let f : ↥S → Bool × Bool × Fin r := fun z =>
    if _hx : level r z.val.1.val = k.val+1 then
      (true,decide (z.val.1.val=k.val),⟨z.val.2.val,by have := hd z; unfold level at *; omega⟩)
    else (false,decide (z.val.2.val=k.val),⟨z.val.1.val,by have := hd z; unfold level at *; omega⟩)
  have he : Function.Injective f := by
    intro z w hw
    have hz := hd z
    have hy := hd w
    dsimp [f] at hw
    apply Subtype.ext
    apply Prod.ext
    all_goals
      apply ZMod.val_injective
      split_ifs at hw <;> simp [Fin.mk.injEq] at hw <;>
        unfold level at * <;> omega
  have hh := Fintype.card_le_of_injective f he
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at hh
  exact hh.trans_eq (by ring)

end Pinch
