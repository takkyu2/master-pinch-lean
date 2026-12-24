module

public import Pinch.BoxLayers

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

open scoped Classical
open Matrix

variable {L N d : ℕ} {u : Fin N → Cell L}
    {S : Set (Cell L)} {a : Cell L}
    {A : Matrix (Config L d) (Config L d) ℂ}

def paste (S : Set (Cell L)) (i j : Config L d) : Config L d :=
  fun z => if z ∈ S then i z else j z

def relabelSites (S : Set (Cell L)) (i j : Config L d) : Equiv.Perm (Config L d) :=
  Equiv.piCongrRight (fun z => if z ∈ S then Equiv.refl _ else Equiv.swap (i z) (j z))

lemma relabel_in (i j k : Config L d) {z : Cell L} (hz : z ∈ S) :
    relabelSites S i j k z = k z := by simp [relabelSites,hz]

lemma relabel_out (i j : Config L d) : relabelSites S i j i = paste S i j := by
  funext z
  by_cases hz : z ∈ S <;> simp [relabelSites,paste,hz]

lemma Lives.relabel (h : Lives u a A) (hs : ∀ b, a+u b ∈ S)
    (i j k l : Config L d) :
    A (relabelSites S i j k) (relabelSites S i j l) = A k l := by
  obtain ⟨B,hB⟩ := h
  have he (z : Cell L) : relabelSites S i j k z = relabelSites S i j l z ↔ k z = l z := by
    by_cases hz : z ∈ S <;> simp [relabelSites,hz]
  rw [hB,hB]
  simp_rw [he,relabel_in _ _ _ (hs _)]

def joined (S : Set (Cell L)) (x y : Config L d → ℂ) (i j : Config L d)
    (k : Config L d) := x (paste S k i) * y (paste Sᶜ k j)

lemma join_compl (S : Set (Cell L)) (x y : Config L d → ℂ) (i j : Config L d) :
    joined S x y i j = joined Sᶜ y x j i := by
  funext k
  simp [joined,mul_comm]

lemma Lives.action (h : Lives u a A) (hs : ∀ b, a+u b ∈ S)
    (x y : Config L d → ℂ) (i j k : Config L d) :
    (A *ᵥ joined S x y i j) k = (A *ᵥ x) (paste S k i) * y (paste Sᶜ k j) := by
  change (∑ l, A k l * joined S x y i j l) =
    (∑ l, A (paste S k i) l * x l) * y (paste Sᶜ k j)
  rw [← relabel_out, ← Equiv.sum_comp (relabelSites S k i) (fun l =>
    A (relabelSites S k i k) l * x l), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [h.relabel hs]
  by_cases hk : A k l = 0
  · simp [hk]
  have hz (z) (hne : z ∉ S) : k z = l z :=
    h.outside hk (fun b hb => hne (hb ▸ hs b))
  have h₁ : relabelSites S k i l = paste S l i := by
    funext z
    by_cases hu : z ∈ S
    · simp [relabel_in _ _ _ hu,paste,hu]
    · simp [relabelSites,paste,hu,← hz z hu]
  have h₂ : paste Sᶜ k j = paste Sᶜ l j := by
    funext z
    by_cases hu : z ∈ S
    · simp [paste,hu]
    · simp [paste,hu,hz z hu]
  rw [h₁,h₂,mul_assoc]
  rfl

end Pinch
