module

public import Pinch.Cauchy

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open scoped ComplexConjugate

variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} {E : Ω → ℝ}
  {A B : Ω → ℂ} {p ν : ℝ} {f : ℝ → ℝ}

lemma spectrum_int_iff (he : Measurable E) (ha : Measurable A) (hf : Measurable f) :
    Integrable f (spectrum m E A) ↔
      IntegrableOn (fun x => ‖A x‖^2 * f (E x)) {x | 0 < E x} m := by
  have hw : Measurable (fun x => ‖A x‖₊^2) := by fun_prop
  unfold spectrum IntegrableOn
  rw [integrable_map_measure hf.aestronglyMeasurable he.aemeasurable,
    integrable_withDensity_iff_integrable_coe_smul₀ hw.aemeasurable]
  simp

lemma spectrum_integral (m : Measure Ω) (he : Measurable E) (ha : Measurable A)
    (hf : Measurable f) :
    (∫ e, f e ∂spectrum m E A) = ∫ x in {x | 0 < E x}, ‖A x‖^2 * f (E x) ∂m := by
  have hw : Measurable (fun x => ‖A x‖₊^2) := by fun_prop
  unfold spectrum
  rw [integral_map he.aemeasurable hf.aestronglyMeasurable,integral_withDensity_eq_integral_smul hw]
  simp [NNReal.smul_def]

lemma imag_sq (a b : ℂ) : (conj a * b).im ^ 2 ≤ ‖a‖^2 * ‖b‖^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (conj a * b)) 2
  rwa [sq_abs,Complex.norm_mul,Complex.norm_conj,mul_pow] at h

lemma probe_estimate (he : Measurable E) (ha : Measurable A) (hb : Measurable B)
    (hs : Inelastic (spectrum m E A)) (ht : Inelastic (spectrum m E B))
    (hi : Integrable (fun e => 1/e) (spectrum m E B)) (hp : p ≠ 0) (hn : 0 < ν) :
    (comm (m.restrict {x | 0 < E x}) A B)^2 ≤ p^2 * ward (spectrum m E A) p ν *
      (staticX (spectrum m E B) + m1 (spectrum m E B) / ν^2) := by
  let g (e : ℝ) := 1/e+e/ν^2
  have mg : Measurable g := by unfold g; fun_prop
  have mw : Measurable (weight ν) := by unfold weight; fun_prop
  have ig : Integrable g (spectrum m E B) := hi.add (ht.2.2.div_const _)
  have hc := (overlap_cs ((spectrum_int_iff he ha mw).mp (weight_int hs hn))
    ((spectrum_int_iff he hb mg).mp ig) (f := fun x => (conj (A x) * B x).im)
    (by apply Measurable.aestronglyMeasurable; fun_prop) (by
      filter_upwards [ae_restrict_mem (μ:=m) (measurableSet_lt measurable_const he)] with x hx
      change 0 < E x at hx
      have hw := weight_pos hn hx
      have hg : 0 < g (E x) := by unfold g; positivity
      refine ⟨by positivity,by positivity,le_trans (imag_sq _ _) ?_⟩
      have hid : weight ν (E x) * g (E x) = 1 := weight_inv hn hx
      rw [mul_mul_mul_comm _ (weight ν (E x)),hid,mul_one])).2
  rw [← spectrum_integral m he ha mw,← spectrum_integral m he hb mg] at hc
  unfold g at hc
  rw [integral_add hi (ht.2.2.div_const _),integral_div] at hc
  rw [ward_id _ hp,m1,staticX,comm]
  linear_combination 4 * hc

lemma comm_sub_elastic (he : Measurable E) (he0 : ∀ x, 0 ≤ E x)
    (hi : Integrable (fun x => (conj (A x) * B x).im) m) :
    comm m A B - comm (m.restrict {x | E x = 0}) A B =
      comm (m.restrict {x | 0 < E x}) A B := by
  have h := integral_add_compl (s := {x | 0 < E x}) (measurableSet_lt measurable_const he) hi
  have heq : {x | 0 < E x}ᶜ = {x | E x = 0} := by
    ext x
    simp only [mem_compl_iff,mem_ofPred_eq,not_lt]
    exact ⟨fun h => le_antisymm h (he0 x),fun h => h.le⟩
  rw [heq] at h
  unfold comm
  linarith

/-- Counterexample with a single zero-energy coordinate whose positive-energy spectra vanish while the full commutator is nonzero. -/
lemma elastic_pair :
    ∃ (m : Measure Unit) (E : Unit → ℝ) (A B : Unit → ℂ),
      (∀ x, E x = 0) ∧ spectrum m E A = 0 ∧ spectrum m E B = 0 ∧ comm m A B = 2 := by
  refine ⟨Measure.dirac (), fun _ => 0, fun _ => 1, fun _ => Complex.I, ?_⟩
  simp [spectrum,comm]

end Pinch
