module

public import Pinch.Discrete

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

lemma pure_atoms {q : ℝ → ℝ} (hm : Measurable q) {s : Set ℝ} (hs : s.Countable)
    (h : ∀ x, q x ∈ s) :
    IsProbabilityMeasure (rounded q) ∧ (∃ t : Set ℝ, t.Countable ∧ rounded q tᶜ = 0) ∧
    ¬ rounded q ≪ volume := by
  refine ⟨⟨?_⟩,⟨s,hs,?_⟩,(rounded_countable hm hs h).2⟩
  · rw [rounded,Measure.map_apply hm MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ,
      Real.volume_Ioc]
    simp
  · rw [rounded, Measure.map_apply hm hs.measurableSet.compl, preimage_compl,
      show q ⁻¹' s = univ from eq_univ_of_forall h,
      compl_univ,measure_empty]

lemma dyad_atomic :
    IsProbabilityMeasure (rounded dyad) ∧
    (∃ t : Set ℝ, t.Countable ∧ rounded dyad tᶜ = 0) ∧ ¬ rounded dyad ≪ volume :=
  pure_atoms dyad_meas (countable_range (fun i : ℤ => (2:ℝ)^i)) (fun x => ⟨⌊logb 2 x⌋,rfl⟩)

lemma recip_atomic :
    IsProbabilityMeasure (rounded recip) ∧
    (∃ t : Set ℝ, t.Countable ∧ rounded recip tᶜ = 0) ∧ ¬ rounded recip ≪ volume :=
  pure_atoms recip_meas (countable_range (fun n : ℕ => (n:ℝ)⁻¹)) (fun x => ⟨⌊x⁻¹⌋₊,rfl⟩)

end Pinch
