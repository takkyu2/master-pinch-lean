module

public import Pinch.MovingTest

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

/-!
This module proves an elementary Laplace Tauberian equivalence by testing
rescaled optical measures against polynomials in exp(-t E) and pulling
compactly supported energy tests back to the compact interval [0, 1].
-/

variable {μ : Measure ℝ} {t r σ : ℝ} {g : ℝ → ℝ}

lemma Optical.heat_int (ho : Optical μ) (ht : 0 < t) :
    Integrable (fun E => exp (-(t*E))) μ := by
  have hi := (heat_positive.sample_int ho (inv_pos.mpr ht)).mul_const t⁻¹
  refine hi.congr ?_
  filter_upwards with E
  rw [div_mul_cancel₀ _ (by positivity),heatTest,div_inv_eq_mul,mul_comm]

def heatForm (μ : Measure ℝ) (t : ℝ) (f : ℝ → ℝ) :=
  ∫ E, (t * exp (-(t*E))) * f (min 1 (exp (-(t*E)))) ∂μ

lemma heatForm_bound {B : ℝ} (ht : 0 < t)
    (hi : Integrable (fun E => exp (-(t*E))) μ) (hb : t*densityTime μ t ≤ B) :
    UnitForm (heatForm μ t) B := by
  refine UnitForm.integral (hi.const_mul t) (Eventually.of_forall fun _ => by positivity)
    (by fun_prop : Continuous (fun E => min 1 (exp (-(t*E))))) ?_ ?_
  · exact fun _ => ⟨by positivity,min_le_left ..⟩
  rwa [integral_const_mul]

lemma heatForm_power (h : ∀ᵐ E ∂μ, 0 < E) (ht : 0 < t) (n : ℕ) :
    heatForm μ t (fun x => x^n) = t*densityTime μ (((n:ℝ)+1)*t) := by
  rw [heatForm,densityTime,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h] with E he
  rw [min_eq_right (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : 0 ≤ t*E))),
    ← exp_nat_mul,mul_assoc,← exp_add]
  ring_nf

lemma heatForm_vol (n : ℕ) :
    heatForm half 1 (fun x => x^n) = 1/((n:ℝ)+1) := by
  rw [heatForm_power half_pos one_pos,densityTime,one_mul,mul_one,half]
  simp_rw [← neg_mul]
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (by positivity))]
  rw [mul_zero,exp_zero,neg_div_neg_eq]

def heatGap (μ : Measure ℝ) (σ r : ℝ) (f : ℝ → ℝ) :=
  heatForm μ r⁻¹ f - σ*heatForm half 1 f

lemma heatGap_bound (ho : Optical μ)
    (h : Tendsto (fun t => t*densityTime μ t) atTop (𝓝 σ)) : BddForms (heatGap μ σ) := by
  obtain ⟨B,hB,hb⟩ := bounded_of_limit (time_inv.mp h)
  have hh : Integrable (fun E => exp (-(1*E))) half := by
    simpa [half] using (show Integrable (fun E => exp (-E)) half from integrableOn_exp_neg_Ioi 0)
  have h' : 1*densityTime half 1 ≤ 1 := by
    simp only [one_mul,densityTime]; exact le_of_eq integral_exp_neg_Ioi_zero
  refine ⟨B + |σ| * 1, by positivity,?_⟩
  filter_upwards [hb,self_mem_nhdsWithin] with r h (hr : 0 < r)
  exact (heatForm_bound (inv_pos.mpr hr) (ho.heat_int (inv_pos.mpr hr)) h).diff
    (heatForm_bound one_pos hh h') σ

lemma heatGap_power (ho : Optical μ)
    (h : Tendsto (fun t => t*densityTime μ t) atTop (𝓝 σ)) (n : ℕ) :
    Vanishes (heatGap μ σ) (fun x => x^n) := by
  let a := (n:ℝ)+1
  have ha : 0 < a := by unfold a; positivity
  have ht := (h.comp ((tendsto_const_mul_atTop_of_pos ha).mpr
    tendsto_inv_nhdsGT_zero)).div_const a
  have ht' := ht.sub_const (σ/a)
  rw [sub_self] at ht'
  refine ⟨by fun_prop,ht'.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [heatGap,heatForm_power ho.1 (inv_pos.mpr hr),heatForm_vol]
  change a*r⁻¹*densityTime μ (a*r⁻¹)/a - σ/a = r⁻¹*densityTime μ (a*r⁻¹) - σ*(1/a)
  field_simp

def heatLift (g : ℝ → ℝ) (y : ℝ) := g (-log y) / y

lemma heatLift_cont (hg : Continuous g) (hc : HasCompactSupport g) :
    ContinuousOn (heatLift g) (Icc 0 1) := by
  intro y hy
  by_cases h : y = 0
  · subst y
    have h₀ : ContinuousWithinAt (heatLift g) (Ioi 0) 0 := by
      obtain ⟨b,hb⟩ := hc.isCompact.bddAbove
      unfold ContinuousWithinAt
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero).eventually
        (eventually_gt_atTop b)] with u hu
      have hz : g (-log u) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => (show b < -log u from hu).not_ge (hb h)
      simp [heatLift,hz]
    have h₁ := h₀.insert
    rw [insert_Ioi] at h₁
    exact h₁.mono Icc_subset_Ici_self
  apply ContinuousAt.continuousWithinAt
  unfold heatLift
  fun_prop (disch := assumption)

lemma heatForm_lift (h : ∀ᵐ E ∂μ, 0 < E) (ht : 0 < t) (g : ℝ → ℝ) :
    heatForm μ t (heatLift g) = t * ∫ E, g (t*E) ∂μ := by
  rw [heatForm,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h] with E he
  rw [min_eq_right (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : 0 ≤ t*E))),
    heatLift,log_exp,neg_neg]
  field_simp

lemma heat_reverse (ho : Optical μ)
    (h : Tendsto (fun t => t*densityTime μ t) atTop (𝓝 σ)) :
    Tendsto (fun r => F μ 0 r/r) (𝓝[>] 0) (𝓝 σ) := by
  refine slope_limit_iff.mpr (abelian ho (mass_of_weak ho ?_))
  intro g hg hc
  have ht := (Vanishes.polynomial (heatGap_bound ho h) (heatGap_power ho h)
    (heatLift_cont hg hc)).2
  have ht' := ht.add_const (σ*∫ x, g x ∂half)
  rw [zero_add] at ht'
  refine ht'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [heatGap,heatForm_lift ho.1 (inv_pos.mpr hr),heatForm_lift half_pos one_pos]
  simp only [one_mul,div_eq_inv_mul,sub_add_cancel]

theorem heat_limit_iff (ho : Optical μ) :
    Tendsto (fun r => F μ 0 r/r) (𝓝[>] 0) (𝓝 σ) ↔
      Tendsto (fun t => t*densityTime μ t) atTop (𝓝 σ) := by
  refine ⟨fun h => time_inv.mpr ?_,heat_reverse ho⟩
  have hl := weak_limit ho (slope_limit_iff.mp h) heat_positive.1 heat_positive.2.1
  rw [show (∫ x in Ioi (0:ℝ), heatTest x) = 1 from integral_exp_neg_Ioi_zero,mul_one] at hl
  exact hl.congr' (Eventually.of_forall fun r => heat_optical μ r)

end Pinch
