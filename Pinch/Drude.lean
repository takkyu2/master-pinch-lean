module

public import Pinch.UV
public import Pinch.Atom

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {μ : Measure ℝ} {ν D : ℝ}

/-- Extended-real limits avoid spurious finite limsup values of unbounded functions. -/
lemma pinched_iff_ereal (f : ℝ → ℝ) :
    Pinched f ↔ 0 < liminf (fun r => (f r : EReal)) (𝓝[>] 0) ∧
      limsup (fun r => (f r : EReal)) (𝓝[>] 0) < ⊤ := by
  constructor
  · rintro ⟨c,C,hc,_,h⟩
    refine ⟨(EReal.coe_pos.mpr hc).trans_le (le_liminf_of_le (h:=?_)),
      (limsup_le_of_le (h:=?_)).trans_lt (EReal.coe_lt_top C)⟩
    · exact h.mono fun _ hx => EReal.coe_le_coe_iff.mpr hx.1
    · exact h.mono fun _ hx => EReal.coe_le_coe_iff.mpr hx.2
  · rintro ⟨hl,hu⟩
    obtain ⟨c,hc,hc'⟩ := EReal.exists_between_coe_real hl
    obtain ⟨C,hC,_⟩ := EReal.exists_between_coe_real hu
    have hp := hl.trans_le (liminf_le_limsup ..)
    refine ⟨c,C,EReal.coe_pos.mp hc,EReal.coe_pos.mp (hp.trans hC),?_⟩
    filter_upwards [eventually_lt_of_lt_liminf hc',eventually_lt_of_limsup_lt hC]
      with r hr hr'
    exact ⟨EReal.coe_le_coe_iff.mp hr.le,EReal.coe_le_coe_iff.mp hr'.le⟩

lemma atom_finite (hi : Integrable (fun E => 1/(1+E)) μ) : μ {0} < ⊤ := by
  refine lt_of_le_of_lt (measure_mono ?_) (hi.measure_ge_lt_top zero_lt_one)
  rintro E (rfl : E = 0)
  simp

lemma restrict_positive (hi : Integrable (fun E => 1/(1+E)) μ) :
    Optical (μ.restrict (Ioi 0)) := ⟨ae_restrict_mem measurableSet_Ioi,hi.restrict⟩

lemma split_F (h : ∀ᵐ E ∂μ, 0 ≤ E) (hi : Integrable (fun E => 1/(1+E)) μ)
    (D : ℝ) (hn : 0 < ν) :
    F μ D ν = F (μ.restrict (Ioi 0)) (D+2/π*μ.real {0}) ν := by
  let g := fun E : ℝ => ν^2 / (E^2+ν^2)
  have hr : Integrable (fun E => (Ioi (0:ℝ)).indicator g E) μ := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    have he : g = fun E => ν * kernel ν E := by
      funext E
      unfold g kernel
      ring
    rw [he]
    exact ((restrict_positive hi).int_kernel hn).const_mul ν
  have hz : Integrable (({0} : Set ℝ).indicator (fun _ => (1:ℝ))) μ :=
    (integrable_indicator_iff (measurableSet_singleton _)).mpr
      (integrableOn_const (atom_finite hi).ne)
  have he : g =ᵐ[μ] fun E => ({0} : Set ℝ).indicator (fun _ => (1:ℝ)) E +
      (Ioi (0:ℝ)).indicator g E := by
    filter_upwards [h] with E hE
    rcases hE.eq_or_lt with rfl|he
    · simp [g, hn.ne']
    · simp [he,he.ne']
  change D + 2/π * (∫ E, g E ∂μ) =
    D + 2/π * μ.real {0} + 2/π * (∫ E in Ioi 0, g E ∂μ)
  rw [integral_congr_ae he,integral_add hz hr,
    integral_indicator (measurableSet_singleton _),setIntegral_const,
    integral_indicator measurableSet_Ioi,smul_eq_mul]
  ring

lemma atom_bm (h : ∀ᵐ E ∂μ, 0 ≤ E) (hi : Integrable (fun E => 1/(1+E)) μ)
    (hd : 0 ≤ D) :
    BM4 μ D ↔ D = 0 ∧ μ {0} = 0 ∧ Pinched (fun r => mass μ r/r) := by
  have he : BM4 μ D ↔ BM4 (μ.restrict (Ioi 0)) (D+2/π*μ.real {0}) := by
    unfold BM4 Pinched
    refine exists_congr fun c => exists_congr fun C => and_congr_right fun _ =>
      and_congr_right fun _ => eventually_congr ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [split_F h hi D hx]
  have hr : mass (μ.restrict (Ioi 0)) = mass μ := by
    funext x
    rw [mass,mass,Measure.real,Measure.real,Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
  rw [he,bands_iff (restrict_positive hi) (by positivity),hr,
    add_eq_zero_iff_of_nonneg hd (by positivity),mul_eq_zero,
    or_iff_right (by positivity : (2:ℝ)/π ≠ 0),measureReal_eq_zero_iff (atom_finite hi).ne,
    and_assoc]

lemma weak_optics {S : ℕ → Measure ℝ} {d : ℕ → ℝ}
    (h : ∀ᵐ E ∂μ, 0 ≤ E) (hi : Integrable (fun E => 1/(1+E)) μ)
    (hw : ∀ f : ℝ → ℝ, Continuous f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
      Tendsto (fun j => ∫ E, f E ∂S j) atTop (𝓝 (∫ E, f E ∂μ)))
    (hd : Tendsto d atTop (𝓝 D)) (hn : 0 < ν) :
    Tendsto (fun j => F (S j) (d j) ν) atTop
      (𝓝 (F (μ.restrict (Ioi 0)) (D+2/π*μ.real {0}) ν)) := by
  rw [← split_F h hi D hn]
  refine hd.add ((hw (fun E => ν^2/(E^2+ν^2)) (Continuous.div (by fun_prop) (by fun_prop) (by intro x; positivity))
    ⟨1,fun E => ?_⟩).const_mul (2/π))
  rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg E]

end Pinch
