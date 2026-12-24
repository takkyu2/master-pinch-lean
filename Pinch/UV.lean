module

public import Pinch.Basic

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {μ : Measure ℝ}

lemma optical_of_finite [IsFiniteMeasure μ] (h : ∀ᵐ x ∂μ, 0 < x) : Optical μ := by
  refine ⟨h,Integrable.of_bound (by apply Measurable.aestronglyMeasurable; fun_prop) 1 ?_⟩
  filter_upwards [h] with x hx
  rw [Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  linarith

theorem ultraviolet :
    Optical μ ↔ (∀ᵐ E ∂μ, 0 < E) ∧ μ (Ioc 0 1) < ⊤ ∧
      IntegrableOn (fun E : ℝ => 1/E) (Ici 1) μ := by
  constructor
  · intro ho
    refine ⟨ho.1,lt_top_iff_ne_top.mpr (ho.finite _),?_⟩
    refine (ho.2.restrict.const_mul 2).mono'
      (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici,ae_restrict_of_ae ho.1] with E hE he
    change 1 ≤ E at hE
    rw [Real.norm_of_nonneg (by positivity),← mul_div_assoc,div_le_div_iff₀ he (by positivity)]
    linarith
  · rintro ⟨h,hf,hu⟩
    refine ⟨h, ?_⟩
    rw [← integrableOn_univ, ← (show Iic (1:ℝ) ∪ Ioi 1 = univ from Iic_union_Ioi)]
    have hi : μ (Iic 1) < ⊤ := lt_of_le_of_lt (measure_mono_ae
      (h.mono fun _ hx hy => mem_Ioc.mpr ⟨hx,hy⟩)) hf
    have hm : Measurable (fun x : ℝ => 1/(1+x)) := by fun_prop
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_const (C := (1:ℝ)) hi.ne).mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_of_ae h] with x hx
      rw [Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
      linarith
    · refine (hu.mono_set Ioi_subset_Ici_self).mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_of_ae h] with x hx
      rw [Real.norm_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le hx (by linarith)

lemma no_regular_atom (ho : Optical μ) : μ {0} = 0 := by
  apply measure_mono_null (t := {x : ℝ | ¬0 < x}) ?_ (ae_iff.mp ho.1)
  simp

end Pinch
