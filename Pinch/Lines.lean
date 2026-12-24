module

public import Pinch.Probe

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {m : Measure ι} {E : ι → ℝ} {V : ℝ} {f : ℝ → ℝ}

lemma finite_modes [IsFiniteMeasure m] (E : ι → ℝ) (A : ι → ℂ) :
    Inelastic (spectrum m E A) ∧ Integrable (fun e => 1/e) (spectrum m E A) := by
  have he := measurable_of_countable E
  have ha := measurable_of_countable A
  have hi (g : ℝ → ℝ) (hg : Measurable g) : Integrable g (spectrum m E A) :=
    (spectrum_int_iff he ha hg).mpr Integrable.of_finite
  refine ⟨⟨?_,(integrable_const_iff_isFiniteMeasure one_ne_zero).mp (hi (fun _ => 1)
      measurable_const),hi _ measurable_id⟩,hi _ (by fun_prop)⟩
  unfold spectrum
  rw [ae_map_iff he.aemeasurable measurableSet_Ioi]
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (measurableSet_lt measurable_const he))

lemma lines_regular (E : ι → ℝ) (V : ℝ) (A B : ι → ℂ) :
    Inelastic (lines E V A B) ∧ Integrable (fun e => 1/e) (lines E V A B) := by
  unfold lines
  have : IsFiniteMeasure (ENNReal.ofReal (1/(2*V)) • (Measure.count : Measure (Bool × ι))) := by
    constructor
    change ENNReal.ofReal (1/(2*V)) * Measure.count (univ : Set (Bool × ι)) < ⊤
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  apply finite_modes

lemma finite_formula (m : Measure ι) (he : ∀ i, 0 ≤ E i) (A : ι → ℂ)
    (hf : Measurable f) (hz : f 0 = 0) :
    (∫ e, f e ∂spectrum m E A) = ∫ i, ‖A i‖^2 * f (E i) ∂m := by
  have hE := measurable_of_countable E
  rw [spectrum_integral m hE (measurable_of_countable A) hf,
    ← integral_indicator (measurableSet_lt measurable_const hE)]
  refine integral_congr_ae (.of_forall fun i => ?_)
  rcases (he i).eq_or_lt with h|h
  · simp [← h,hz]
  · simp [h]

theorem lines_eq (he : ∀ i, 0 ≤ E i) (hv : 0 < V) (A B : ι → ℂ)
    (hf : Measurable f) (hz : f 0 = 0) :
    (∫ e, f e ∂lines E V A B) =
      (1/(2*V)) * ((∑ i, ‖A i‖^2 * f (E i)) + ∑ i, ‖B i‖^2 * f (E i)) := by
  unfold lines
  rw [finite_formula (E:=fun x : Bool × ι => E x.2) _ (fun x => he x.2) _ hf hz,integral_smul_measure,integral_count,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul,Fintype.sum_prod_type,Fintype.sum_bool]
  simp

end Pinch
