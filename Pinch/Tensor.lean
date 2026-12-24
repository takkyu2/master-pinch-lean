module

public import Pinch.Square

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {L N d : ℕ} {a b : Cell L} {u : Fin N → Cell L}
    {T : Cell L → Matrix (Config L d) (Config L d) ℂ} {n : Cell L → Fin d → ℝ}
    {R : ℕ} {J : ℝ}
    {A D : Matrix (Config L d) (Config L d) ℂ}

def Lives (u : Fin N → Cell L) (a : Cell L)
    (A : Matrix (Config L d) (Config L d) ℂ) :=
  ∃ B : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ, ∀ i j,
    A i j = (if ∀ z, (∀ b, a+u b ≠ z) → i z = j z then
      B (fun b => i (a+u b)) (fun b => j (a+u b)) else 0)

lemma CellTerms.localTerm (h : CellTerms T n u R J) (a) : Lives u a (T a) :=
  (h.2.2.2 a).2.2.2

lemma Lives.outside (h : Lives u a A) {i j} (hij : A i j ≠ 0)
    {z} (hz : ∀ k, a + u k ≠ z) : i z = j z := by
  obtain ⟨_,hb⟩ := h
  rw [hb] at hij
  split at hij
  · exact ‹∀ t, (∀ k, a+u k ≠ t) → i t = j t› z hz
  · contradiction

lemma Lives.charge (h : Lives u a A) {z} (hz : ∀ k, a + u k ≠ z) (n : Cell L → Fin d → ℝ) :
    Commute A (cellQ n z) := by
  show A * _ = _ * A
  ext i j : 1
  rw [cellQ, Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hij : A i j = 0
  · simp [hij]
  rw [h.outside hij hz,mul_comm]

lemma Lives.current (h : Lives u a A) (n : Cell L → Fin d → ℝ) (k : Fin N) :
    Lives u a (localCurrent A (onsite n u a k)) := by
  obtain ⟨B,hB⟩ := h
  let q := fun i : Fin N → Fin d => (n (a + u k) (i k) : ℂ)
  refine ⟨fun i j => Complex.I * (B i j * q j - q i * B i j), fun i j => ?_⟩
  simp only [localCurrent,bracket,onsite,cellQ,Matrix.smul_apply,Matrix.sub_apply,
    Matrix.mul_diagonal,Matrix.diagonal_mul,hB,smul_eq_mul]
  split <;> simp [q]

def glue (u : Fin N → Cell L) (a : Cell L) (i j : Config L d) : Config L d :=
  fun z => if ∀ t, a+u t ≠ z then i z else j z

lemma glue_inside (u : Fin N → Cell L) (a : Cell L) (i j : Config L d) (k : Fin N) :
    glue u a i j (a+u k) = j (a+u k) := ite_eq_right (fun h => h k rfl)

lemma Lives.commute (ha : Lives u a A) (hb : Lives u b D)
    (h : ∀ i j, a + u i ≠ b + u j) : Commute A D := by
  show A * D = D * A
  ext i j : 1
  let x := glue u a i j
  let y := glue u a j i
  have h₁ : A i x = A y j := by
    obtain ⟨B,hB⟩ := ha
    rw [hB,hB,ite_eq_left (by intro z hz; exact (ite_eq_left hz : x z = i z).symm),
      ite_eq_left (by intro z hz; exact (ite_eq_left hz : y z = j z))]
    simp only [x,y,glue_inside]
  have h₂ : D x j = D i y := by
    obtain ⟨B,hB⟩ := hb
    have he : (∀ z, (∀ t, b+u t ≠ z) → x z = j z) ↔
        (∀ z, (∀ t, b+u t ≠ z) → i z = y z) := by
      have hg (z) : x z = j z ↔ i z = y z := by
        by_cases hz : ∀ t, a+u t ≠ z <;> simp [x,y,glue,hz]
      simp_rw [hg]
    rw [hB,hB,if_congr he rfl rfl]
    have hx (k) : x (b+u k) = i (b+u k) := ite_eq_left (fun t => h t k)
    have hy (k) : y (b+u k) = j (b+u k) := ite_eq_left (fun t => h t k)
    simp only [hx,hy]
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.sum_eq_single_of_mem x (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem y (Finset.mem_univ _),h₁,h₂,mul_comm]
  · intro k _ hk
    by_contra hn
    obtain ⟨hD,hA⟩ := mul_ne_zero_iff.mp hn
    apply hk
    funext z
    dsimp [y,glue]
    split
    · exact ha.outside hA ‹_›
    · rename_i hu
      push Not at hu
      obtain ⟨t,rfl⟩ := hu
      exact (hb.outside hD (fun s => (h t s).symm)).symm
  · intro k _ hk
    by_contra hn
    obtain ⟨hA,hD⟩ := mul_ne_zero_iff.mp hn
    apply hk
    funext z
    dsimp [x,glue]
    split
    · exact (ha.outside hA ‹_›).symm
    · rename_i hu
      push Not at hu
      obtain ⟨t,rfl⟩ := hu
      exact hb.outside hD (fun s => (h t s).symm)

end Pinch
