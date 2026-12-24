module

public import Pinch.Weak

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {μ ν : Measure ℝ} {x r σ : ℝ}

instance halfLocal : IsLocallyFiniteMeasure half := by unfold half; infer_instance

/-- Tonelli interchange for real nonnegative product kernels, establishing joint integrability
before invoking the real-valued Fubini theorem. -/
lemma tonelli_pos [SFinite ν] {f : ℝ → ℝ → ℝ}
    (hm : Measurable (Function.uncurry f))
    (hn : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 ≤ f x y)
    (hi : ∀ᵐ x ∂μ, Integrable (f x) ν)
    (hj : Integrable (fun x => ∫ y, f x y ∂ν) μ) :
    Integrable (Function.uncurry f) (μ.prod ν) := by
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨hi,hj.congr ?_⟩
  filter_upwards [hn] with x hx
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  exact (Real.norm_of_nonneg hy).symm

def density (u : ℝ) := 2*u/(1+u^2)^2

lemma density_pos (hx : 0 < x) : 0 < density x := by unfold density; positivity

lemma density_int : Integrable density half := by
  refine (integrable_inv_one_add_sq.restrict (s := Ioi (0:ℝ))).mono'
    (by unfold density; apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [half_pos] with u hu
  rw [Real.norm_of_nonneg (density_pos hu).le, density, ← one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (show 0 ≤ 1+u^2 by positivity) (sq_nonneg (1-u))]

lemma density_tail (hx : 0 < x) :
    (∫ u in Ici x, density u ∂half) = z x := by
  have hsub : Ici x ⊆ Ioi 0 := fun _ hu => lt_of_lt_of_le hx hu
  rw [half, Measure.restrict_restrict_of_subset hsub, integral_Ici_eq_integral_Ioi]
  have hd : ∀ u ∈ Ici x, HasDerivAt (fun t => -z t) (density u) u := by
    intro u _
    have ht : HasDerivAt (fun t : ℝ => 1+t^2) (2*u) u := by
      simpa using (((hasDerivAt_id' u).pow 2).const_add (1:ℝ))
    simpa [density, z, neg_div, Pi.inv_def, Pi.neg_def] using
      (ht.inv (by positivity)).neg
  have hi : IntegrableOn density (Ioi x) volume :=
    (show IntegrableOn density (Ioi 0) volume from density_int).mono_set (Ioi_subset_Ioi hx.le)
  have hl : Tendsto z atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1
      (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)))
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hl.neg

def layer (r E : ℝ) : ℝ → ℝ := (Ici (E/r)).indicator (fun u => density u / r)

lemma layer_at (hr : 0 < r) (hx : 0 < x) :
    (∫ u, layer r x u ∂half) = kernel r x := by
  rw [layer, integral_indicator measurableSet_Ici, integral_div, density_tail (div_pos hx hr)]
  unfold z kernel
  field_simp
  ring

lemma layer_mass (hn : ∀ᵐ E ∂μ, 0 < E) (hr : 0 < r) (u : ℝ) :
    (∫ E, layer r E u ∂μ) = density u * (mass μ (u*r) / r) := by
  rw [mass_eq, ← integral_div, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hn] with E he
  by_cases h : E ≤ u*r
  · rw [layer, indicator_of_mem (mem_Ici.mpr ((div_le_iff₀ hr).mpr h)),
      indicator_of_mem (mem_Ioc.mpr ⟨he,h⟩)]
    ring
  · rw [layer, indicator_of_notMem (mt (fun hv : u ∈ Ici (E/r) => (div_le_iff₀ hr).mp hv) h),
      indicator_of_notMem (mt (fun hv : E ∈ Ioc 0 (u*r) => hv.2) h)]
    simp

lemma layer_formula [SFinite μ] (hn : ∀ᵐ E ∂μ, 0 < E)
    (hr : 0 < r) (hi : Integrable (kernel r) μ) :
    J μ r = ∫ u, density u * (mass μ (u*r) / r) ∂half := by
  have he : kernel r =ᵐ[μ] fun E => ∫ u, layer r E u ∂half :=
    hn.mono fun _ h => (layer_at hr h).symm
  have hm : Measurable (Function.uncurry (layer r)) := by
    have h : MeasurableSet {p : ℝ × ℝ | p.1 / r ≤ p.2} :=
      measurableSet_le (by fun_prop) (by fun_prop)
    exact (show Measurable (fun p : ℝ × ℝ => density p.2 / r) by
      unfold density; fun_prop).indicator h
  have hprod : Integrable (Function.uncurry (layer r)) (μ.prod half) := by
    refine tonelli_pos hm (.of_forall (fun E => ?_)) (.of_forall (fun E => ?_)) (hi.congr he)
    · filter_upwards [half_pos] with u hu
      unfold layer
      by_cases h : u ∈ Ici (E/r)
      · rw [indicator_of_mem h]; exact div_nonneg (density_pos hu).le hr.le
      · rw [indicator_of_notMem h]
    · exact (density_int.div_const _).indicator measurableSet_Ici
  rw [J, integral_congr_ae he, integral_integral_swap hprod]
  exact integral_congr_ae (.of_forall (layer_mass hn hr))

lemma density_moment : (∫ u, density u * u ∂half) = π/2 := by
  have hl := layer_formula half_pos one_pos (kernel_int_half one_pos)
  rw [J_half one_pos] at hl
  rw [hl]
  apply integral_congr_ae
  filter_upwards [half_pos] with u hu
  rw [mul_one, div_one, half_mass hu.le]

lemma density_moment_int : Integrable (fun u => density u * u) half := by
  by_contra h
  have H := density_moment
  rw [integral_undef h] at H
  linarith [Real.pi_pos]

theorem abelian (ho : Optical μ)
    (hs : Tendsto (fun r => mass μ r / r) (𝓝[>] 0) (𝓝 σ)) :
    Tendsto (J μ) (𝓝[>] 0) (𝓝 (σ*(π/2))) := by
  have : IsLocallyFiniteMeasure μ := ho.locallyFinite
  have hσ : 0 ≤ σ := ge_of_tendsto hs (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg (mass_nonneg ..) (le_of_lt hr))
  obtain ⟨C,hc,hg⟩ := global_mass ho (show 0 < σ+1 by linarith)
    ((hs.eventually_lt_const (show σ < σ+1 by linarith)).mono fun _ h => h.le)
  let f (r u : ℝ) := density u * (mass μ (u*r) / r)
  have H : Tendsto (fun r => ∫ u, f r u ∂half) (𝓝[>] (0:ℝ))
      (𝓝 (∫ u, σ * (density u * u) ∂half)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => C * (density u * u)) ?_ ?_ (density_moment_int.const_mul C) ?_
    · refine .of_forall (fun r => ?_)
      apply Measurable.aestronglyMeasurable
      have hm := (mass_mono ho).measurable
      unfold f density
      fun_prop
    · filter_upwards [self_mem_nhdsWithin] with r hr
      change 0 < r at hr
      filter_upwards [half_pos] with u hu
      have h₀ := density_pos hu
      unfold f
      rw [Real.norm_of_nonneg (mul_nonneg h₀.le (div_nonneg (mass_nonneg ..) hr.le))]
      have h' : mass μ (u*r)/r ≤ C*u := (div_le_iff₀ hr).mpr (by
        rw [mul_assoc]; exact hg _ (by positivity))
      linarith [mul_le_mul_of_nonneg_left h' h₀.le]
    · filter_upwards [half_pos] with u hu
      have t := (scaled_mass_limit hs hu.le).const_mul (density u)
      rw [show density u * (u*σ) = σ * (density u*u) by ring] at t
      exact t
  rw [integral_const_mul, density_moment] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (layer_formula ho.1 hr (ho.int_kernel hr)).symm

end Pinch
