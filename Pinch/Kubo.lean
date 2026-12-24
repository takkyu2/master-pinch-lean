module

public import Pinch.Spectral
public import Pinch.UV
public import Pinch.Band

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {j : Measure ℝ} {K ν : ℝ}

def osc (ν E : ℝ) := E / (ν^2+E^2)

lemma osc_int [IsFiniteMeasure j] (h : ∀ᵐ E ∂j, 0 < E) (hn : 0 < ν) :
    Integrable (osc ν) j := by
  refine (integrable_const (1/ν)).mono' (by unfold osc; apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [h] with E he
  unfold osc
  rw [Real.norm_of_nonneg (by positivity)]
  field_simp
  nlinarith [sq_nonneg (E-ν),sq_nonneg E,sq_nonneg ν]

lemma passivity [IsFiniteMeasure j] (h : ∀ᵐ E ∂j, 0 < E)
    (hu : ∀ᶠ ν in 𝓝[>] (0:ℝ), chi j ν ≤ K) :
    Integrable (fun E => 1/E) j ∧ staticX j ≤ K := by
  have hpos (ν : ℝ) : 0 ≤ᵐ[j] osc ν :=
    h.mono fun _ he => (kernel_pos he ν).le
  have hk : 0 ≤ K := by
    obtain ⟨ν,hν⟩ := hu.exists
    exact le_trans (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (integral_nonneg_of_ae (hpos ν))) hν
  have h₀ : 0 ≤ᵐ[j] fun E => 1/E := h.mono fun _ he => by positivity
  have hb : (∫⁻ E, ENNReal.ofReal (1/E) ∂j) ≤ ENNReal.ofReal (K/2) := by
    have hm : ∀ ν : ℝ, Measurable (fun E => ENNReal.ofReal (osc ν E)) :=
      fun ν => by unfold osc; fun_prop
    have hlim := lintegral_liminf_le (μ:=j) (u:=𝓝[>] (0:ℝ)) hm
    refine le_trans ?_ (le_trans hlim ?_)
    · apply lintegral_mono_ae
      filter_upwards [h] with E he
      have ht : ContinuousAt (fun ν : ℝ => osc ν E) 0 := by
        unfold osc
        fun_prop (disch:=positivity)
      have hx := (ENNReal.tendsto_ofReal (ht.tendsto.mono_left
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))).liminf_eq
      rw [hx]
      exact le_of_eq (congrArg ENNReal.ofReal (by unfold osc; field_simp; ring))
    · apply le_trans (liminf_le_limsup ..)
      apply limsup_le_of_le (h:=?_)
      filter_upwards [hu,self_mem_nhdsWithin] with ν hν (hn : 0 < ν)
      rw [← ofReal_integral_eq_lintegral_ofReal (osc_int h hn) (hpos ν)]
      apply ENNReal.ofReal_le_ofReal
      change 2 * (∫ E, osc ν E ∂j) ≤ K at hν
      linarith
  have hi : Integrable (fun E => 1/E) j := ⟨by apply Measurable.aestronglyMeasurable; fun_prop,
    (hasFiniteIntegral_iff_ofReal h₀).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi h₀,ENNReal.ofReal_le_ofReal_iff
    (by positivity : 0 ≤ K/2)] at hb
  exact ⟨hi,by unfold staticX; linarith⟩

lemma absorption_regular (h : ∀ᵐ E ∂j, 0 < E) (hi : Integrable (fun E => 1/E) j) :
    Optical (absorption j) ∧ IsFiniteMeasure (absorption j) := by
  have hf : IsFiniteMeasure (absorption j) := by
    constructor
    rw [absorption,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    have hg : Integrable (fun E => π/E) j := by simpa only [mul_one_div] using hi.const_mul π
    exact (hasFiniteIntegral_iff_ofReal (h.mono fun _ he => by positivity)).mp hg.2
  exact ⟨optical_of_finite ((withDensity_absolutelyContinuous _ _).ae_le h),hf⟩

lemma kubo_algebra [IsFiniteMeasure j] (h : ∀ᵐ E ∂j, 0 < E)
    (hi : Integrable (fun E => 1/E) j) (K : ℝ) (hn : 0 < ν) :
    K - chi j ν = F (absorption j) (K-staticX j) ν := by
  have ht : (∫ E, ν^2 / (E^2+ν^2) ∂absorption j) =
      π * ((∫ E, 1/E ∂j) - ∫ E, osc ν E ∂j) := by
    rw [absorption,integral_withDensity_eq_integral_toReal_smul
      (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top),
      ← integral_sub hi (osc_int h hn), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h] with E he
    rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul,osc,add_comm (ν^2)]
    field_simp
    ring
  rw [F,ht,staticX,chi]
  unfold osc
  field_simp
  ring

lemma kubo_BM [IsFiniteMeasure j] (h : ∀ᵐ E ∂j, 0 < E)
    (hb : Pinched (fun ν => (K-chi j ν)/ν)) :
    Optical (absorption j) ∧ IsFiniteMeasure (absorption j) ∧
    Integrable (fun E => 1/E) j ∧ K = staticX j ∧ BM4 (absorption j) 0 := by
  obtain ⟨c,C,hc,hC,H⟩ := hb
  have hp : ∀ᶠ ν in 𝓝[>] (0:ℝ), chi j ν ≤ K := by
    filter_upwards [H,self_mem_nhdsWithin] with ν hh (hn : 0 < ν)
    linarith [(le_div_iff₀ hn).mp hh.1,mul_pos hc hn]
  obtain ⟨hi,hs⟩ := passivity h hp
  have H' : BM4 (absorption j) (K-staticX j) := by
    refine ⟨c,C,hc,hC,?_⟩
    filter_upwards [H,self_mem_nhdsWithin] with ν hh (hn : 0 < ν)
    rwa [← kubo_algebra h hi K hn]
  have he := H'.noAtom (sub_nonneg.mpr hs)
  rw [he] at H'
  exact ⟨(absorption_regular h hi).1,(absorption_regular h hi).2,hi,sub_eq_zero.mp he,H'⟩

end Pinch
