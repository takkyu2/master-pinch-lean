module

public import Pinch.CellSpectral

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {s : ℝ → Measure ℝ} {j : Measure ℝ} {K : ℝ}

lemma SquareLimit.toClosed (h : SquareLimit s j K) :
    ∃ a C v, 0 < a ∧ 0 < C ∧ 0 < v ∧ ClosedSystem s j K a C v := by
  obtain ⟨L,N,d,R,B,k,S,J,hL,hB,hb,hk,hj,hs⟩ := h
  have hv := cellSpeed_pos R hB
  have ht : Tendsto (fun i => ((L i:ℝ)+1)^2) atTop atTop := by
    have h : Tendsto (fun i => ((L i+1:ℕ):ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hL)
    simpa [Function.comp_def] using (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp h
  refine ⟨1/(8*cellSpeed R B),cellBound N R B,cellSpeed R B,by positivity,
    cellBound_pos N R hB,hv,fun i => Set.range (harmonic (L i)),S,J,k,_,ht,
    fun i => (hb i).toTorus hB,hk,hj,?_⟩
  intro p hp hp'
  have hz := hs |p| ⟨abs_pos.mpr hp,hp'⟩
  rcases hp.lt_or_gt with hn|hn
  · let q := fun i => snapped (L i) |p|
    have hq : Tendsto (fun i => -(q i)) atTop (𝓝 p) := by
      simpa only [q,abs_of_neg hn,neg_neg] using (snapped_limit hL |p|).neg
    refine ⟨_,.of_forall fun i => ?_,hq,hz.1,hz.2.1,fun f hf hf' => ?_⟩
    · obtain ⟨m,hm⟩ := snapped_grid (L i) |p|
      exact ⟨-m,by change _ = -snapped (L i) |p|; rw [← hm]; simp [harmonic]⟩
    exact (hz.2.2 f hf hf').congr' (.of_forall fun i =>
      ((hb i).reflect _ hf.measurable).symm)
  · rw [abs_of_pos hn] at hz ⊢
    exact ⟨_,.of_forall fun i => snapped_grid (L i) p,snapped_limit hL p,hz⟩

end Pinch
