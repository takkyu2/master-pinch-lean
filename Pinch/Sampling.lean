module

public import Pinch.Probes

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {s : ℝ → Measure ℝ} {m μ : Measure ℝ} {P g : ℝ → ℝ} {c r p E : ℝ}

/-- Finite optical measure (π E / p²) dm associated with an inelastic density spectrum at nonzero momentum p. -/
def atMomentum (m : Measure ℝ) (p : ℝ) :=
  m.withDensity fun E => ENNReal.ofReal (π*E/p^2)

lemma Inelastic.optics (hm : Inelastic m) (hp : 0 < p) :
    Optical (atMomentum m p) ∧ IsFiniteMeasure (atMomentum m p) := by
  have hf : IsFiniteMeasure (atMomentum m p) := by
    constructor
    rw [atMomentum,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    have hi := (hm.2.2.const_mul π).div_const (p^2)
    exact (hasFiniteIntegral_iff_ofReal (hm.1.mono fun _ he => by positivity)).mp hi.2
  exact ⟨optical_of_finite ((withDensity_absolutelyContinuous _ _).ae_le hm.1),hf⟩

lemma Inelastic.convert (hm : Inelastic m) (hp : 0 < p) (f : ℝ → ℝ) :
    (∫ E, f E ∂atMomentum m p) = ∫ E, π*E/p^2 * f E ∂m := by
  rw [atMomentum,integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hm.1] with E he
  rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul]

lemma Inelastic.ward_F (hm : Inelastic m) (hp : 0 < p) (r : ℝ) :
    F (atMomentum m p) 0 r = ward m p r := by
  rw [F,zero_add,hm.convert hp,← integral_const_mul]
  apply mul_left_cancel₀ (sq_pos_of_ne_zero hp.ne').ne'
  rw [ward_id _ hp.ne',← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hm.1] with E he
  unfold weight
  rw [add_comm (r^2)]
  field_simp

def sample (μ : Measure ℝ) (r : ℝ) (g : ℝ → ℝ) := (∫ E, g (E/r) ∂μ)/r

/-- Admissible positive continuous filter functions decaying faster than (1 + x²)⁻¹ at infinity. -/
def PositiveTest (g : ℝ → ℝ) := Continuous g ∧
  Tendsto (fun x => (1+x^2)*g x) atTop (𝓝 0) ∧ ∀ x, 0 ≤ x → 0 < g x

lemma PositiveTest.lift (h : PositiveTest g) : ContinuousOn (liftTest g) (Icc 0 1) :=
  continuous_lift h.1 h.2.1

lemma PositiveTest.sample_int (h : PositiveTest g) (ho : Optical μ) (hr : 0 < r) :
    Integrable (fun E => g (E/r)/r) μ := by
  apply (A_int hr (ho.int_kernel hr) h.lift).congr
  filter_upwards [ho.1] with E he
  exact lift_integrand g hr he

lemma PositiveTest.upper (h : PositiveTest g) :
    ∃ B : ℝ, 0 < B ∧ ∀ μ : Measure ℝ, Optical μ → ∀ r > 0,
      sample μ r g ≤ B*(F μ 0 r/r) := by
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn h.lift
  let B := |M| + 1
  have hb : 0 < B := by unfold B; positivity
  refine ⟨B*(π/2),by positivity,?_⟩
  intro μ ho r hr
  rw [slope_eq _ hr,show B*(π/2)*(2/π * J μ r) = J μ r*B by field_simp,
    sample,← A_lift ho.1 _ hr,J,A,← integral_mul_const]
  apply integral_mono (A_int hr (ho.int_kernel hr) h.lift) ((ho.int_kernel hr).mul_const B)
  intro E
  apply mul_le_mul_of_nonneg_left _ (kernel_pos hr E).le
  have hu := hm _ (z_mem (E/r))
  rw [Real.norm_eq_abs] at hu
  exact (le_abs_self _).trans (hu.trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)))

lemma kernel_tail (hc : 0 < c) (hr : 0 < r) (he : 0 < E) (hle : c*r ≤ E) :
    kernel r E ≤ 2/c * kernel (c*r) E := by
  unfold kernel
  field_simp
  nlinarith [pow_le_pow_left₀ (mul_pos hc hr).le hle 2]

lemma PositiveTest.split (h : PositiveTest g) (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ μ : Measure ℝ, Optical μ → ∀ r > 0,
      F μ 0 r/r ≤ B * sample μ r g + (2/c)*(F μ 0 (c*r)/(c*r)) := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hc.le) h.1.continuousOn
  have hx₀ := h.2.2 x hx.1
  let b := (g x)⁻¹
  have hb : 0 < b := by unfold b; positivity
  refine ⟨2/π*b,by positivity,?_⟩
  intro μ ho r hr
  rw [slope_eq _ hr,slope_eq _ (mul_pos hc hr),mul_assoc,mul_left_comm (2/c),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sample,← integral_div,J,J,← integral_const_mul,← integral_const_mul,
    ← integral_add ((h.sample_int ho hr).const_mul b)
      ((ho.int_kernel (mul_pos hc hr)).const_mul (2/c))]
  apply integral_mono_ae (ho.int_kernel hr)
    (((h.sample_int ho hr).const_mul b).add ((ho.int_kernel (mul_pos hc hr)).const_mul _))
  filter_upwards [ho.1] with E he
  rcases le_total (c*r) E with he'|he'
  · exact le_add_of_nonneg_of_le
      (by have := h.2.2 (E/r) (by positivity); positivity) (kernel_tail hc hr he he')
  have hg := hmin (show E/r ∈ Icc 0 c from ⟨by positivity,(div_le_iff₀ hr).mpr he'⟩)
  apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (kernel_pos (mul_pos hc hr) _).le)
  refine (kernel_le_inv hr E).trans ?_
  change 1/r ≤ b * (g (E/r)/r)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((inv_mul_cancel₀ hx₀.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left hg hb.le)) hr.le

def moving (s : ℝ → Measure ℝ) (P : ℝ → ℝ) (r : ℝ) := atMomentum (s (P r)) (P r)

variable {H : ℝ → ℝ}

lemma Densities.moving (hs : Densities s) (hp : FastPath P) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Optical (Pinch.moving s P r) ∧
      ∀ ν, F (Pinch.moving s P r) 0 ν = bulkF s H ν (P r) := by
  filter_upwards [hp.small one_pos] with r h
  have hi := hs _ h
  exact ⟨(hi.optics h.1).1,fun ν => (hi.ward_F h.1 ν).trans (bulk_pos _ _ _ h.1).symm⟩

lemma AxisSystem.from_sample (hs : AxisSystem s H) (hp : FastPath P) (hg : PositiveTest g)
    (hu : UpperAt (fun r => sample (moving s P r) r g)) : UniformSlope (bulkF s H) := by
  obtain ⟨B,hB,hsplit⟩ := hg.split (by norm_num : (0:ℝ) < 64)
  obtain ⟨M,hm,hu⟩ := hu
  apply hs.propagate
  refine ⟨B*M,P,by positivity,hp.2,?_⟩
  filter_upwards [hp.1,hu,hs.1.moving (H:=H) hp,self_mem_nhdsWithin]
    with r hpr h ⟨ho,he⟩ (hr : 0 < r)
  refine ⟨hpr.le,?_⟩
  have hh := hsplit _ ho r hr
  rw [he,he] at hh
  have h₁ := hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left h hB.le) _)
  refine ((div_le_iff₀ hr).mp h₁).trans_eq ?_
  field_simp

lemma UniformSlope.moving_close (hs : Densities s) (hp : FastPath P)
    (hu : UniformSlope (bulkF s H)) (hc : 0 < c) :
    Tendsto (fun r => F (moving s P r) 0 (c*r)/(c*r) - H (c*r)/(c*r))
      (𝓝[>] 0) (𝓝 0) := by
  refine (hu.transport hp hc).congr' ?_
  filter_upwards [hs.moving (H:=H) hp] with r hh
  rw [hh.2,bulk_zero]

lemma UniformSlope.moving_upper (hs : Densities s) (hp : FastPath P)
    (hu : UniformSlope (bulkF s H)) :
    ∃ M : ℝ, 0 < M ∧ ∀ c : ℝ, 0 < c →
      ∀ᶠ r in 𝓝[>] (0:ℝ), F (moving s P r) 0 (c*r)/(c*r) ≤ M := by
  obtain ⟨M,hm,hh⟩ := hu.upper
  simp only [bulk_zero] at hh
  refine ⟨M+1,by positivity,fun c hc => ?_⟩
  filter_upwards [(T_mul hc).eventually hh,(hu.moving_close hs hp hc).eventually_lt_const one_pos]
    with r hu hv
  linarith

lemma UniformSlope.first_close (hs : Densities s) (hp : FastPath P)
    (hu : UniformSlope (bulkF s H)) :
    Tendsto (fun r => F (moving s P r) 0 r/r - H r/r) (𝓝[>] 0) (𝓝 0) := by
  simpa using hu.moving_close hs hp one_pos

theorem AxisSystem.detect (hs : AxisSystem s H) (hp : FastPath P) (hg : PositiveTest g) :
    Pinched (fun r => sample (moving s P r) r g) ↔ Pinched (fun r => H r/r) := by
  obtain ⟨B,hB,hb⟩ := hg.upper
  have ho := (hs.1.moving (H:=H) hp).mono fun _ h => h.1
  constructor
  · intro h
    have hu := hs.from_sample hp hg h.upper
    obtain ⟨M,hm,hM⟩ := hu.upper
    simp only [bulk_zero] at hM
    obtain ⟨a,_,ha,_,hh⟩ := h
    have hl := hu.first_close hs.1 hp
    refine ⟨a/B/2,M,by positivity,hm,?_⟩
    filter_upwards [hM,ho,hh,hl.eventually_lt_const
      (show 0 < a/B/2 by positivity),self_mem_nhdsWithin] with r h₁ h₂ h₃ h₄ (hr : 0 < r)
    have h₅ : a/B ≤ F (moving s P r) 0 r/r :=
      (div_le_iff₀ hB).mpr (by rw [mul_comm]; exact h₃.1.trans (hb _ h₂ r hr))
    exact ⟨by linarith,h₁⟩
  · intro h
    have hu := hs.from_optics h.upper
    obtain ⟨M,hm,hM⟩ := hu.moving_upper hs.1 hp
    have h₁ := hM 1 one_pos
    simp only [one_mul] at h₁
    obtain ⟨a,_,ha,_,hh⟩ := h
    let c := 8*M/a
    have hc : 0 < c := by unfold c; positivity
    obtain ⟨D,hD,hd⟩ := hg.split hc
    have h₂ : 2/c*M = a/4 := by unfold c; field_simp; norm_num
    have hl := hu.first_close hs.1 hp
    refine ⟨a/4/D,B*M,by positivity,by positivity,?_⟩
    filter_upwards [h₁,hM c hc,ho,hh,hl.eventually_const_lt
      (show -(a/2) < 0 by linarith),self_mem_nhdsWithin] with r h₁ h₃ h₄ h₅ h₆ (hr : 0 < r)
    refine ⟨(div_le_iff₀ hD).mpr ?_,(hb _ h₄ r hr).trans (mul_le_mul_of_nonneg_left h₁ hB.le)⟩
    have h₇ := (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 2/c)).trans_eq h₂
    linarith [hd _ h₄ r hr,h₅.1]

end Pinch
