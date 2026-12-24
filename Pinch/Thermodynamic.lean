module

public import Pinch.Moves

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {s : Measure ℝ} {p ν C : ℝ}

lemma weight_tends (E : ℝ) : Tendsto (fun ν => weight ν E) atTop (𝓝 E) := by
  have h₁ : Tendsto (fun ν : ℝ => ν^2+E^2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop (by norm_num))
  have h := (h₁.const_div_atTop (E^3)).const_sub E
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with ν hn
  unfold weight
  field_simp
  ring

lemma weight_finite [IsFiniteMeasure s] (h : ∀ᵐ E ∂s, 0 < E) (hn : 0 < ν) :
    Integrable (weight ν) s := by
  refine (integrable_const ν).mono' (by unfold weight; apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [h] with E he
  rw [Real.norm_of_nonneg (weight_pos hn he).le,weight]
  field_simp
  nlinarith [sq_nonneg (E-ν),sq_nonneg E,sq_nonneg ν]

lemma weight_chi (s : Measure ℝ) (ν : ℝ) :
    2 * (∫ E, weight ν E ∂s) = ν^2 * chi s ν := by
  unfold weight chi
  rw [integral_const_mul]
  ring

theorem energy_fatou [IsFiniteMeasure s] (h : ∀ᵐ E ∂s, 0 < E)
    (hc : 0 ≤ C) (hu : ∀ ν : ℝ, 0 < ν → ν^2 * chi s ν ≤ C) :
    Inelastic s ∧ m1 s ≤ C := by
  have h₀ : 0 ≤ᵐ[s] fun E : ℝ => E := h.mono fun _ he => he.le
  have hb : (∫⁻ E, ENNReal.ofReal E ∂s) ≤ ENNReal.ofReal (C/2) := by
    have hm : ∀ ν : ℝ, Measurable (fun E => ENNReal.ofReal (weight ν E)) := by
      intro ν
      unfold weight
      fun_prop
    have he : ∀ E : ℝ, liminf (fun ν => ENNReal.ofReal (weight ν E)) atTop =
        ENNReal.ofReal E := fun E => (ENNReal.tendsto_ofReal (weight_tends E)).liminf_eq
    have hlim := lintegral_liminf_le (μ:=s) (u:=atTop) hm
    simp_rw [he] at hlim
    apply hlim.trans
    apply le_trans (liminf_le_limsup ..)
    apply limsup_le_of_le (h:=?_)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with ν hn
    rw [← ofReal_integral_eq_lintegral_ofReal (weight_finite h hn)
      (h.mono fun _ hx => (weight_pos hn hx).le)]
    apply ENNReal.ofReal_le_ofReal
    linarith [weight_chi s ν,hu ν hn]
  have hi : Integrable (fun E => E) s := ⟨by fun_prop,
    (hasFiniteIntegral_iff_ofReal h₀).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨⟨h,inferInstance,hi⟩,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi h₀,ENNReal.ofReal_le_ofReal_iff
    (by positivity : 0 ≤ C/2)] at hb
  unfold m1
  linarith

/-- Fixed imaginary frequencies are tested before taking the high-frequency
limit. No uniform integrability of the finite-box energy moments is needed. -/
theorem energy_transfer [IsFiniteMeasure s] (h : ∀ᵐ E ∂s, 0 < E) (hc : 0 ≤ C)
    {S : ℕ → Measure ℝ} {P : ℕ → ℝ}
    (hf : ∀ᶠ j in atTop, Inelastic (S j) ∧ m1 (S j) ≤ C*(P j)^2)
    (hp : Tendsto P atTop (𝓝 p))
    (ht : ∀ ν : ℝ, 0 < ν → Tendsto (fun j => chi (S j) ν) atTop (𝓝 (chi s ν))) :
    Inelastic s ∧ m1 s ≤ C*p^2 := by
  refine energy_fatou h (by positivity) (fun ν hn => ?_)
  apply le_of_tendsto_of_tendsto ((ht ν hn).const_mul (ν^2)) ((hp.pow 2).const_mul C)
  filter_upwards [hf] with j hj
  rw [← weight_chi]
  refine le_trans ?_ hj.2
  exact mul_le_mul_of_nonneg_left (integral_mono_ae (weight_int hj.1 hn) hj.1.2.2
    (hj.1.1.mono fun _ he => weight_le hn he)) (by norm_num)

lemma chi_restrict (h : ∀ᵐ E ∂s, 0 ≤ E) (ν : ℝ) : chi (s.restrict (Ioi 0)) ν = chi s ν := by
  unfold chi
  rw [← integral_indicator measurableSet_Ioi]
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with E he
  rcases he.eq_or_lt with h|h
  · simp [← h]
  · simp [h]

lemma chi_weak (h : ∀ᵐ E ∂s, 0 ≤ E) {S : ℕ → Measure ℝ}
    (hw : ∀ f : ℝ → ℝ, Continuous f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
      Tendsto (fun j => ∫ E, f E ∂S j) atTop (𝓝 (∫ E, f E ∂s))) (hn : 0 < ν) :
    Tendsto (fun n => chi (S n) ν) atTop (𝓝 (chi (s.restrict (Ioi 0)) ν)) := by
  rw [chi_restrict h]
  let f := fun E : ℝ => E/(ν^2+E^2)
  have hf' : Continuous f := continuous_id.div (by fun_prop) (by intro x; positivity)
  have hB : ∀ E : ℝ, |f E| ≤ 1/ν := by
    intro E
    unfold f
    rw [abs_div,abs_of_pos (by positivity : 0 < ν^2+E^2)]
    field_simp
    nlinarith [sq_nonneg (|E|-ν),sq_abs E,sq_nonneg E,sq_nonneg ν]
  exact (hw f hf' ⟨_,hB⟩).const_mul 2

theorem energy_weak [IsFiniteMeasure s] (h : ∀ᵐ E ∂s, 0 ≤ E) (hc : 0 ≤ C)
    {S : ℕ → Measure ℝ} {P : ℕ → ℝ}
    (hf : ∀ᶠ j in atTop, Inelastic (S j) ∧ m1 (S j) ≤ C*(P j)^2)
    (hp : Tendsto P atTop (𝓝 p))
    (hw : ∀ f : ℝ → ℝ, Continuous f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
      Tendsto (fun j => ∫ E, f E ∂S j) atTop (𝓝 (∫ E, f E ∂s))) :
    Inelastic (s.restrict (Ioi 0)) ∧ m1 (s.restrict (Ioi 0)) ≤ C*p^2 := by
  exact energy_transfer (ae_restrict_mem measurableSet_Ioi) hc hf hp (fun _ => chi_weak h hw)

end Pinch
