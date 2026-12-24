module

public import Pinch.Partition

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

open Matrix
open scoped Classical

variable {L N d R : ℕ} {J : ℝ}
    {u : Fin N → Cell L} {T : Cell L → Matrix (Config L d) (Config L d) ℂ}
    {n : Cell L → Fin d → ℝ}

lemma part_eigen (h : CellTerms T n u R J) {S : Set (Cell L)} {F : Finset (Cell L)}
    (hf : ∀ a ∈ F, ∀ b, a+u b ∈ S)
    {x : Config L d → ℂ} {e : ℝ} (hx : (∑ a ∈ F, T a) *ᵥ x = (e:ℂ) • x)
    (y : Config L d → ℂ) (i j : Config L d) :
    (∑ a ∈ F, T a) *ᵥ joined S x y i j = (e:ℂ) • joined S x y i j := by
  ext k
  have ho := congrFun hx (paste S k i)
  simp only [sum_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at ho ⊢
  rw [joined,← mul_assoc,← ho,Finset.sum_mul]
  exact Finset.sum_congr rfl fun a ha => (h.localTerm a).action (hf a ha) x y i j k

lemma joined_ne {S : Set (Cell L)} {x y : Config L d → ℂ}
    (hx : sqMass x = 1) (hy : sqMass y = 1) : ∃ i j, joined S x y i j ≠ 0 := by
  have hn (v : Config L d → ℂ) (hv : sqMass v = 1) : ∃ i, v i ≠ 0 := by
    by_contra! he
    simp [sqMass,he] at hv
  obtain ⟨i,hi⟩ := hn x hx
  obtain ⟨j,hj⟩ := hn y hy
  refine ⟨i,j,fun h => ?_⟩
  have h' := congrFun h (paste S i j)
  have hx' : paste S (paste S i j) i = i := by
    funext z
    by_cases hz : z ∈ S <;> simp [paste,hz]
  have hy' : paste Sᶜ (paste S i j) j = j := by
    funext z
    by_cases hz : z ∈ S <;> simp [paste,hz]
  exact mul_ne_zero hi hj (by simpa only [joined,hx',hy',Pi.zero_apply] using h')

lemma split_trial [NeZero d] (h : CellTerms T n u R J) (r : ℕ) :
    let I := openBox r u T
    let O := ∑ a ∈ outsideTerms r u, T a
    ∃ y, sqMass y = 1 ∧ energyQ I y + energyQ O y ≤ bottomEnergy I + bottomEnergy O := by
  intro I O
  let S := {z : Cell L | inside r z}
  have hi : I.IsHermitian := by unfold I; rw [open_eq]; exact h.partial_hermitian _
  have ho : O.IsHermitian := h.partial_hermitian _
  obtain ⟨x,hx,he⟩ := (ground_energy hi).2
  obtain ⟨y,hy,hf⟩ := (ground_energy ho).2
  obtain ⟨i,j,hn⟩ := joined_ne (S:=S) hx hy
  have hp : I *ᵥ joined S x y i j = (bottomEnergy I:ℂ) • joined S x y i j := by
    have hh : I = ∑ a ∈ inTerms r u, T a := open_eq r u T
    rw [hh] at he ⊢
    exact part_eigen (S:=S) (F:=inTerms r u) (e:=bottomEnergy (∑ a ∈ inTerms r u, T a)) h
      (fun _ ha => (Finset.mem_filter.mp ha).2) he y i j
  have hq : O *ᵥ joined S x y i j = (bottomEnergy O:ℂ) • joined S x y i j := by
    rw [join_compl]
    exact part_eigen (S:=Sᶜ) (F:=outsideTerms r u) (e:=bottomEnergy O) h
      (fun _ ha => (Finset.mem_filter.mp ha).2.2) hf x j i
  have hu : (I+O) *ᵥ joined S x y i j =
      (↑(bottomEnergy I + bottomEnergy O):ℂ) • joined S x y i j := by
    rw [add_mulVec,hp,hq,Complex.ofReal_add,add_smul]
  obtain ⟨z,hz,hq'⟩ := normalize_eigen hn hu
  rw [energy_add] at hq'
  exact ⟨z,hz,hq'.le⟩

end Pinch
