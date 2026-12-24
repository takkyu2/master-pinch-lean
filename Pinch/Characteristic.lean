module

public import Pinch.Bulk

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open ProbabilityTheory

def tested (θ y : ℝ) := y^2 * sinc (θ*y/2)^2

lemma tested_le (θ y : ℝ) : ‖tested θ y‖ ≤ y^2 := by
  unfold tested
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (sq_nonneg _) (by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _))

lemma tested_id (θ y : ℝ) : θ^2 * tested θ y = 2*(1-cos (θ*y)) := by
  unfold tested
  have hh := cos_two_mul (θ*y/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
  have he : θ*y/2 * sinc (θ*y/2) = sin (θ*y/2) := by
    by_cases h : θ*y/2 = 0
    · simp [h]
    rw [sinc_of_ne_zero h,mul_div_cancel₀ _ h]
  rw [hh]
  nlinarith only [sin_sq_add_cos_sq (θ*y/2),congrArg (fun t : ℝ => t^2) he]

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {Y : Ω → ℝ}

lemma cosine_variance (hy : MemLp Y 2 ρ) :
    Tendsto (fun θ => 2*(1-ctest ρ Y θ)/θ^2) (𝓝[>] (0:ℝ)) (𝓝 (variance Y ρ)) := by
  let Z := fun ω => Y ω - ∫ v, Y v ∂ρ
  have hz : MemLp Z 2 ρ := hy.sub (memLp_const _)
  have hm := hz.aemeasurable
  have hi : Integrable (fun ω => Z ω ^ 2) ρ := hz.integrable_sq
  have htest (θ : ℝ) : Integrable (fun ω => tested θ (Z ω)) ρ :=
    hi.mono' ((hi.aestronglyMeasurable).mul
      ((continuous_sinc.comp_aestronglyMeasurable
        ((hm.const_mul θ).div_const 2).aestronglyMeasurable).pow 2)) (.of_forall fun ω => tested_le θ _)
  rw [variance_eq_integral hy.aemeasurable]
  have ht : Tendsto (fun θ => ∫ ω, tested θ (Z ω) ∂ρ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ ω, Z ω ^ 2 ∂ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun θ => (htest θ).1) (.of_forall fun θ =>
        .of_forall fun ω => tested_le θ _) hi (.of_forall fun ω => ?_)
    have h : Continuous (fun θ => tested θ (Z ω)) := by
      unfold tested
      exact continuous_const.mul ((continuous_sinc.comp (by fun_prop)).pow _)
    simpa [tested] using (h.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  have hc : Integrable (fun ω => cos (θ*Z ω)) ρ :=
    Integrable.of_bound (continuous_cos.comp_aestronglyMeasurable
      (hm.const_mul θ).aestronglyMeasurable) 1 (.of_forall fun ω => by
        rw [Real.norm_eq_abs]; apply abs_cos_le_one)
  rw [eq_div_iff (by positivity : θ^2 ≠ 0),mul_comm,← integral_const_mul]
  simp_rw [tested_id,integral_const_mul,integral_sub (integrable_const _) hc]
  simp [ctest,Z]

end Pinch
