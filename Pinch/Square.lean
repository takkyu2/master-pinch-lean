module

public import Pinch.Defs

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {L R : ℕ} {a b c : Cell L}

lemma taxi_comm (a b : Cell L) : taxi a b = taxi b a := by
  unfold taxi
  rw [← neg_sub a.1,← neg_sub a.2, ZMod.natAbs_valMinAbs_neg, ZMod.natAbs_valMinAbs_neg]

lemma taxi_triangle (a b c : Cell L) : taxi a c ≤ taxi a b + taxi b c := by
  have step (x y z : ZMod (L+1)) : (z-x).valMinAbs.natAbs ≤
      (y-x).valMinAbs.natAbs + (z-y).valMinAbs.natAbs := by
    calc
      _ = (y-x+(z-y)).valMinAbs.natAbs := by rw [show y-x+(z-y) = z-x by abel]
      _ ≤ _ := le_trans (ZMod.natAbs_valMinAbs_add_le _ _) (Int.natAbs_add_le _ _)
  unfold taxi
  have h := step a.1 b.1 c.1
  have g := step a.2 b.2 c.2
  omega

lemma taxi_shift (a b : Cell L) : taxi a (a+b) = taxi 0 b := by simp [taxi]

lemma taxi_disjoint {N : ℕ} {u : Fin N → Cell L} (hu : ∀ i, taxi 0 (u i) ≤ R)
    (h : 2*R < taxi a b) (i j : Fin N) : a+u i ≠ b+u j := by
  intro he
  have ht := taxi_triangle a (a+u i) b
  rw [taxi_shift,he,taxi_comm (b+u j),taxi_shift] at ht
  have := hu i
  have := hu j
  omega

end Pinch
