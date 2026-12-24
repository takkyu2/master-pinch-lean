module

public import Pinch.DensityCriterion
public import Pinch.PureAtoms

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

def dyadPoint (n : ℕ) := (1/2:ℝ)^(n+1)
def dyadSet (n : ℕ) : Set ℝ := {dyadPoint n}

lemma dyadSet_disjoint : Pairwise (Function.onFun Disjoint dyadSet) := by
  intro i j h
  change Disjoint {dyadPoint i} {dyadPoint j}
  rw [disjoint_singleton]
  intro he
  have hh := (pow_right_strictAnti₀ (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).injective he
  exact h (Nat.succ.inj hh)

lemma dyadSet_ae : ∀ᵐ E ∂rounded dyad, E ∈ ⋃ n, dyadSet n := by
  have := dyad_atomic.1
  have hh (n : ℕ) : MeasurableSet (dyadSet n) := measurableSet_singleton _
  have h := hasSum_integral_iUnion hh dyadSet_disjoint
    (integrable_const (μ:=rounded dyad) (1:ℝ)).integrableOn
  have he : HasSum dyadPoint 1 := by
    have h' := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)).mul_right (1/2)
    norm_num at h'
    unfold dyadPoint
    simpa [pow_succ,one_div] using h'
  have he' : (rounded dyad).real (⋃ n, dyadSet n) = 1 := by
    simp only [integral_const,smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply_univ] at h
    apply HasSum.unique h
    convert he using 1
    funext n
    exact dyad_size (n+1) (Nat.succ_pos _)
  rw [ae_iff]
  change rounded dyad (⋃ n, dyadSet n)ᶜ = 0
  rw [← measureReal_eq_zero_iff,measureReal_compl (MeasurableSet.iUnion hh),he']
  simp [Measure.real]

lemma dyad_w_sum {t : ℝ} (ht : 0 < t) :
    potential (rounded dyad) (2*t) - potential (rounded dyad) t = 1-exp (-t) := by
  let f := fun n : ℕ => exp (-(t*(1/2:ℝ)^n))
  have h := hasSum_integral_iUnion (fun n => show MeasurableSet (dyadSet n) from
    measurableSet_singleton _) dyadSet_disjoint
    ((dyad_regular.int_w (by positivity : 0 ≤ 2*t)).sub
    (dyad_regular.int_w ht.le)).integrableOn
  rw [Measure.restrict_eq_self_of_ae_mem dyadSet_ae] at h
  erw [integral_sub (dyad_regular.int_w (by positivity : 0 ≤ 2*t)) (dyad_regular.int_w ht.le)] at h
  have hstep (n : ℕ) : (∫ E in dyadSet n, (w (2*t) - w t) E ∂rounded dyad) =
      f (n+1) - f n := by
    rw [dyadSet,integral_singleton,smul_eq_mul,Pi.sub_apply,dyadPoint,
      dyad_size _ (Nat.succ_pos _)]
    have he : 2*t*(1/2:ℝ)^(n+1) = t*(1/2:ℝ)^n := by rw [pow_succ]; ring
    unfold f w
    rw [he]
    field_simp
    ring
  have hlim : Tendsto f atTop (𝓝 1) := by
    have ht' := (((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).const_mul t).neg)
    unfold f
    simpa only [mul_zero,neg_zero,exp_zero,Function.comp_def] using
      (Real.continuous_exp.tendsto _).comp ht'
  have hv : Tendsto (fun n => f n-f 0) atTop (𝓝 (1-exp (-t))) := by
    simpa [f] using hlim.sub_const (f 0)
  have hh := h.tendsto_sum_nat
  simp_rw [hstep,Finset.sum_range_sub] at hh
  exact tendsto_nhds_unique hh hv

lemma dyad_ratio {t : ℝ} (ht : 0 < t) :
    opticalRatio (rounded dyad) 2 t = (1 - exp (-t))/log 2 := by
  rw [ratio_increment,dyad_w_sum ht]

lemma dyad_ratio_limit :
    Tendsto (opticalRatio (rounded dyad) 2) atTop (𝓝 (1/log 2)) := by
  have h := ((tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_sub 1).div_const (log 2)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (dyad_ratio ht).symm

lemma dyad_three_fails :
    ¬ ∃ σ : ℝ, Tendsto (opticalRatio (rounded dyad) 3) atTop (𝓝 σ) := by
  rintro ⟨σ,h⟩
  exact dyad_no_slope ⟨_,(dyad_regular.two_limits (by norm_num) (by norm_num)
    irrational_two_three dyad_ratio_limit h).2⟩

end Pinch
