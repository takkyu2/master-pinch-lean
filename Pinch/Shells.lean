module

public import Pinch.Square

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {L R m N : ℕ} {a b c : Cell L}

abbrev ShellCode (R m : ℕ) := Fin (m+2*R+1) × Fin (2*R+1) × Bool × Bool

/-- Injective encoding of a torus displacement shell by horizontal distance, excess length,
and coordinate signs, using the canonical minimal representative at the antipode. -/
def shellCode (a b : Cell L) (R m : ℕ) (h : taxi a b - 2*R = m) : ShellCode R m :=
  (⟨(b.1-a.1).valMinAbs.natAbs,by unfold taxi at h; omega⟩,⟨taxi a b - m,by omega⟩,
    decide (0 ≤ (b.1-a.1).valMinAbs),decide (0 ≤ (b.2-a.2).valMinAbs))

lemma signed_len {x y : ZMod (L+1)}
    (hl : x.valMinAbs.natAbs = y.valMinAbs.natAbs)
    (hs : decide (0 ≤ x.valMinAbs) = decide (0 ≤ y.valMinAbs)) : x = y := by
  apply ZMod.injective_valMinAbs
  by_cases hx : 0 ≤ x.valMinAbs <;> by_cases hy : 0 ≤ y.valMinAbs <;>
    simp [hx,hy] at hs <;> omega

lemma code_inj {hb : taxi a b - 2*R = m} {hc : taxi a c - 2*R = m}
    (he : shellCode a b R m hb = shellCode a c R m hc) : b = c := by
  simp only [shellCode,Prod.mk.injEq,Fin.mk.injEq] at he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := he
  have hlen : (b.2-a.2).valMinAbs.natAbs = (c.2-a.2).valMinAbs.natAbs := by
    unfold taxi at *
    omega
  exact Prod.ext (sub_left_injective (signed_len h₁ h₃))
    (sub_left_injective (signed_len hlen h₄))

def countBall (R : ℕ) := (2*R+1)^2*4

lemma card_bound (R m : ℕ) : Fintype.card (ShellCode R m) ≤ countBall R * (m+1) := by
  simp only [ShellCode,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,countBall]
  nlinarith [Nat.zero_le (R*m),Nat.zero_le (R^2*m)]

def neighbors (a : Cell L) (R : ℕ) := Finset.univ.filter (fun b => taxi a b ≤ 2*R)

lemma neighbors_card (a : Cell L) (R : ℕ) : (neighbors a R).card ≤ countBall R := by
  have h (b : ↥(neighbors a R)) : taxi a b - 2*R = 0 :=
    Nat.sub_eq_zero_of_le (Finset.mem_filter.mp b.property).2
  have hn := Fintype.card_le_of_injective (fun b : ↥(neighbors a R) => shellCode a b R 0 (h b))
    (fun _ _ he => Subtype.ext (code_inj he))
  simpa using hn.trans (card_bound R 0)

def radius (R : ℕ) (e : (Cell L × Fin N) × (Cell L × Fin N)) :=
  taxi e.1.1 e.2.1 - 2*R

lemma shell_card (L N R m : ℕ) :
    (Finset.univ.filter (fun e => radius (L:=L) (N:=N) R e = m)).card ≤
      (N^2 * countBall R) * ((L+1)^2) * (m+1) := by
  let S := Finset.univ.filter (fun e => radius (L:=L) (N:=N) R e = m)
  let f : ↥S → (Cell L × Fin N) × Fin N × ShellCode R m :=
    fun e => (e.val.1,e.val.2.2,shellCode e.val.1.1 e.val.2.1 R m
      (Finset.mem_filter.mp e.property).2)
  have hi : Function.Injective f := by
    rintro ⟨⟨x,y,i⟩,hx⟩ ⟨⟨z,w,j⟩,hz⟩ he
    simp only [f,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,he⟩ := he
    have := code_inj he
    subst w
    rfl
  have hh := Fintype.card_le_of_injective f hi
  have hc := card_bound R m
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Cell,ZMod.card] at hh hc
  refine hh.trans (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) ?_)
  exact le_of_eq (by ring)

end Pinch
