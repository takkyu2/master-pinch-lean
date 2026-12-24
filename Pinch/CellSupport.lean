module

public import Pinch.CellLR
public import Pinch.Wave

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {L N d R : ℕ} {J : ℝ}
    {u : Fin N → Cell L} {T : Cell L → Matrix (Config L d) (Config L d) ℂ}
    {n : Cell L → Fin d → ℝ}

lemma CellTerms.remainder (h : CellTerms T n u R J) (a : Cell L) (f : Cell L → ℂ) :
    Commute (T a) ((∑ z, f z • cellQ n z) - ∑ b, f (a+u b) • onsite n u a b) := by
  let g := fun b => a + u b
  have hg : Function.Injective g := fun i j e => h.1 (add_left_cancel e)
  have he : (∑ z ∈ Finset.univ.image g, f z • cellQ n z) =
      ∑ b, f (a+u b) • onsite n u a b := Finset.sum_image hg.injOn
  rw [← he,← Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
  apply Commute.sum_right
  intro z hz
  exact ((h.localTerm a).charge (fun b hb =>
    (Finset.mem_sdiff.mp hz).2 (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,hb⟩)) n).smul_right _

lemma wave_sum (n : Cell L → Fin d → ℝ) (p : ℝ) :
    Matrix.diagonal (waveQ n p) = ∑ z, plane (posX z) p • cellQ n z := by
  ext i j : 1
  rw [Matrix.sum_apply]
  by_cases h : i = j
  · subst j
    simp [cellQ,waveQ,rho]
  · simp [cellQ,h]

lemma CellTerms.supported (h : CellTerms T n u R J) (a : Cell L) {p : ℝ}
    (hp : p ∈ Set.range (harmonic L)) :
    Supported (T a) (onsite n u a) (Matrix.diagonal (waveQ n p))
      (posX a) (fun i => deltaX u (a,i)) p := by
  refine ⟨(h.2.2.2 a).1,fun _ => cellQ_star _ _,fun i j => Matrix.commute_diagonal _ _,
    fun b => ?_,?_,?_⟩
  · rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose]
    exact Matrix.commute_diagonal _ _
  · have he := h.remainder a (fun _ => 1)
    simp only [one_smul] at he
    have ht := ((h.2.2.2 a).2.2.1).sub_right he
    rwa [sub_sub_cancel] at ht
  · rw [wave_sum]
    have he := h.remainder a (fun z => plane (posX z) p)
    simp_rw [phase_add _ _ hp] at he
    exact he

end Pinch
