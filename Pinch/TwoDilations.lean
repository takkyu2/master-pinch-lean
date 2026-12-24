module

public import Pinch.TimeSlope

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

/-!
This module proves that convergence of two optical pulse dilations with
incommensurable log ratio forces the rescaled Laplace transform to be Cauchy
via the dense additive subgroup of convergent log-steps, and therefore implies
equality of the two limits.
-/

variable {μ : Measure ℝ} {a b d σ τ : ℝ}

lemma scale_top (ha : 0 < a) : Tendsto (fun t => a*t) atTop atTop :=
  (tendsto_const_mul_atTop_of_pos ha).mpr tendsto_id

def logSteps (μ : Measure ℝ) : AddSubgroup ℝ where
  carrier := {d | ∃ L : ℝ, Tendsto (fun t => potential μ (exp d*t) - potential μ t) atTop (𝓝 L)}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    refine ⟨x+y,((hx.comp (scale_top (exp_pos b))).add hy).congr' ?_⟩
    filter_upwards with t
    simp only [Function.comp_apply,exp_add,mul_assoc]
    ring
  neg_mem' := by
    rintro a ⟨x,hx⟩
    refine ⟨-x,(hx.comp (scale_top (exp_pos (-a)))).neg.congr' ?_⟩
    filter_upwards with t
    simp only [Function.comp_apply,exp_neg,mul_inv_cancel_left₀ (exp_pos a).ne',neg_sub]

lemma logSteps.mem (ha : 1 < a) (h : Tendsto (opticalRatio μ a) atTop (𝓝 σ)) :
    log a ∈ logSteps μ := by
  refine ⟨σ*log a,(h.mul_const _).congr' ?_⟩
  filter_upwards with t
  rw [ratio_increment,div_mul_cancel₀ _ (log_pos ha).ne',exp_log (one_pos.trans ha)]

lemma logSteps.chord (hd : d ∈ logSteps μ) :
    ∃ L : ℝ, Tendsto (chordRatio μ (exp d)) atTop (𝓝 L) := by
  obtain ⟨L,hL⟩ := hd
  exact ⟨_,hL.div_const (exp d-1)⟩

lemma logSteps.dense (ha : 1 < a) (hb : 1 < b) (hi : Irrational (log a/log b))
    (h : Tendsto (opticalRatio μ a) atTop (𝓝 σ))
    (h' : Tendsto (opticalRatio μ b) atTop (𝓝 τ)) :
    Dense (logSteps μ : Set ℝ) := by
  apply (dense_addSubgroupClosure_pair_iff.mpr hi).mono
  rw [SetLike.coe_subset_coe,AddSubgroup.closure_le,pair_subset_iff]
  exact ⟨logSteps.mem ha h,logSteps.mem hb h'⟩

lemma irrational_two_three : Irrational (log 2/log 3) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h₃ : 0 < log 3 := log_pos (by norm_num)
  rw [irrational_iff_ne_rational]
  intro m n hn he
  have h := congrArg abs ((div_eq_div_iff h₃.ne' (by exact_mod_cast hn)).mp he)
  have hc (x : ℤ) : |(x:ℝ)| = (x.natAbs:ℝ) := by
    cases x <;> simp
    rw [abs_of_nonpos (by exact add_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg _)))]
    ring
  simp only [abs_mul,abs_of_pos h₂,abs_of_pos h₃,hc] at h
  have hh : (2:ℝ)^n.natAbs = 3^m.natAbs := by
    apply Real.log_injOn_pos (by exact show (0:ℝ) < _ by positivity)
      (by exact show (0:ℝ) < _ by positivity)
    rw [Real.log_pow,Real.log_pow,mul_comm]; exact h
  have hnat : (2:ℕ)^n.natAbs = 3^m.natAbs := by exact_mod_cast hh
  have hd : (2:ℕ) ∣ 3^m.natAbs := hnat ▸ dvd_pow_self _ (Int.natAbs_pos.mpr hn).ne'
  exact (by decide : ¬(2:ℕ) ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hd)

lemma Optical.chord_strip (ho : Optical μ) (hd : d ∈ logSteps μ) (hpos : 0 < d) :
    ∃ L : ℝ, Tendsto (chordRatio μ (exp d)) atTop (𝓝 L) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
        t*densityTime μ t ∈ Ioo (L-ε) (exp d*L+ε) := by
  obtain ⟨L,hL⟩ := logSteps.chord hd
  refine ⟨L,hL,fun ε he => ?_⟩
  have ha := one_lt_exp_iff.mpr hpos
  have hh := (hL.comp (scale_top (inv_pos.mpr (exp_pos d)))).const_mul (exp d)
  filter_upwards [hL.eventually_const_lt (sub_lt_self _ he),
    hh.eventually_lt_const (lt_add_of_pos_right _ he),eventually_gt_atTop (0:ℝ)] with t hl hu ht
  exact ⟨hl.trans_le (ho.chord_ratio ha ht).2,(ho.chord_shift ha ht).trans_lt hu⟩

lemma Optical.cauchy_heat (ho : Optical μ) (hd : Dense (logSteps μ : Set ℝ)) :
    ∃ σ : ℝ, Tendsto (fun t => t*densityTime μ t) atTop (𝓝 σ) := by
  obtain ⟨d₀,hd₀,h₀⟩ := hd.exists_between zero_lt_one
  obtain ⟨A,_,hA⟩ := ho.chord_strip hd₀ h₀.1
  let B := exp d₀ * |A| + 1
  have hb : 0 < B := by unfold B; positivity
  have hB : ∀ᶠ t in atTop, t*densityTime μ t ≤ B := by
    filter_upwards [hA 1 one_pos] with t ht
    exact ht.2.le.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (le_abs_self _) (exp_pos _).le) 1)
  rw [← cauchy_map_iff_exists_tendsto,Metric.cauchy_iff]
  refine ⟨inferInstance,?_⟩
  intro ε he
  have h₁ : 0 < log (1+ε/(2*B)) := log_pos (lt_add_of_pos_right _ (by positivity))
  obtain ⟨d,hd',hd''⟩ := hd.exists_between h₁
  obtain ⟨L,hL,hstrip⟩ := ho.chord_strip hd' hd''.1
  have ha := one_lt_exp_iff.mpr hd''.1
  have hl : L ≤ B := by
    apply le_of_tendsto hL
    filter_upwards [hB,eventually_gt_atTop (0:ℝ)] with t h ht
    exact (ho.chord_ratio ha ht).2.trans h
  have hx := exp_lt_exp.mpr hd''.2
  rw [exp_log (by positivity)] at hx
  have h₃ : (exp d-1)*L < ε/2 := by
    refine (mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ exp d-1)).trans_lt ?_
    have hy : exp d-1 < ε/(2*B) := by linarith
    linarith [(lt_div_iff₀ (by positivity : 0 < 2*B)).mp hy]
  refine ⟨Ioo (L-ε/4) (exp d*L+ε/4),hstrip _ (by positivity),?_⟩
  intro x hx y hy
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩

theorem Optical.two_limits (ho : Optical μ) (ha : 1 < a) (hb : 1 < b)
    (hi : Irrational (log a/log b))
    (h : Tendsto (opticalRatio μ a) atTop (𝓝 σ))
    (h' : Tendsto (opticalRatio μ b) atTop (𝓝 τ)) :
    σ = τ ∧ Tendsto (fun r => F μ 0 r/r) (𝓝[>] 0) (𝓝 σ) := by
  obtain ⟨L,hL⟩ := ho.cauchy_heat (logSteps.dense ha hb hi h h')
  have hg := heat_reverse ho hL
  have he := tendsto_nhds_unique h (ho.ratio_limit ha hg)
  have he' := tendsto_nhds_unique h' (ho.ratio_limit hb hg)
  exact ⟨he.trans he'.symm,he.symm ▸ hg⟩

end Pinch
