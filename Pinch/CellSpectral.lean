module

public import Pinch.CellPlanar
public import Pinch.Closed

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {L N d R : ℕ} {K J : ℝ} {s : ℝ → Measure ℝ} {j : Measure ℝ}

lemma waveQ_neg (n : Cell L → Fin d → ℝ) (p : ℝ) : waveQ n (-p) = star (waveQ n p) := by
  funext i
  simp only [waveQ,rho,Pi.star_apply,Complex.star_def,map_sum,map_mul,Complex.conj_ofReal,plane_conj]
  apply Finset.sum_congr rfl
  intro z _
  simp [plane]

lemma interchange_lines {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {E : ι → ℝ} {V : ℝ} (hE : ∀ i, 0 ≤ E i) (hV : 0 < V)
    (A B : ι → ℂ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ e, f e ∂lines E V B A) = ∫ e, f e ∂lines E V A B := by
  let g := (Ioi (0:ℝ)).indicator f
  have hg : Measurable g := hf.indicator measurableSet_Ioi
  have hz : g 0 = 0 := by simp [g]
  have he (x y) : (∫ e, f e ∂lines E V x y) = ∫ e, g e ∂lines E V x y :=
    integral_congr_ae ((lines_regular E V x y).1.1.mono fun e he =>
      (Set.indicator_of_mem he f).symm)
  rw [he,he A B,lines_eq hE hV _ _ hg hz,lines_eq hE hV _ _ hg hz,add_comm]

lemma SquareBox.reflect (h : SquareBox L N d R J K s j) (p : ℝ)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ e, f e ∂s (-p)) = ∫ e, f e ∂s p := by
  obtain ⟨u,n,T,U,E,ψ,_,he,_,_,hs⟩ := h
  rw [hs,hs,boxS,boxS,waveQ_neg,star_star]
  exact interchange_lines he.2.2.2.1 (by positivity) _ _ hf

def cellBound (N R : ℕ) (J : ℝ) :=
  (exp (2*R)+1)^2*exp (2*R) + (N:ℝ)^2*countBall R +
    2*(J+2*J^2)^2 + 4*N^2*J^3

lemma cellBound_pos (N R : ℕ) {J : ℝ} (hJ : 0 < J) : 0 < cellBound N R J := by
  unfold cellBound
  positivity

theorem SquareBox.toTorus (h : SquareBox L N d R J K s j) (hJ : 0 < J) :
    Torus (Set.range (harmonic L)) s j K (((L:ℝ)+1)^2)
      (1/(8*cellSpeed R J)) (cellBound N R J) (cellSpeed R J) := by
  obtain ⟨u,n,T,U,E,ψ,ht,he,hK,hj,hs⟩ := h
  have hv := cellSpeed_pos R hJ
  have h₁ : 0 < (exp (2*R)+1)^2*exp (2*R) := by positivity
  have h₂ : 0 ≤ (N:ℝ)^2*countBall R := by positivity
  have h₃ : 0 < 2*(J+2*J^2)^2 := by positivity
  have h₄ : 0 ≤ 4*(N:ℝ)^2*J^3 := by positivity
  refine ⟨Config L d,Cell L,Fin N,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,T,onsite n u,U,E,ψ,waveQ n,posX,deltaX u,pairLift,radius R,
    by positivity,grid_zero _,he,cellPlanar ht.2.1 ?_ ?_,ht.pairLocal hJ ?_ le_rfl ?_,?_,
    ?_,hj,fun p hp => ⟨hs p,fun z => ht.supported z hp,fun e => phase_pair _ _ hp⟩⟩
  · unfold cellBound; linarith
  · unfold cellBound; linarith
  · unfold cellBound; linarith
  · exact le_of_eq (by field_simp)
  · apply (ht.total_bound hJ).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold cellBound
    linarith
  · rw [hK]
    exact cellContact ht ψ _

end Pinch
