module

public import Pinch.Tail

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open ProbabilityTheory
variable {μ : Measure ℝ} {D Δ : ℝ} {c : ℕ → ℝ}

def inc (μ : Measure ℝ) (D Δ : ℝ) (n : ℕ) :=
  W μ D (((n:ℝ)+1)*Δ) - W μ D (n*Δ)

lemma W_zero (μ : Measure ℝ) (D : ℝ) : W μ D 0 = 0 := by simp [W]

lemma inc_rep (ho : Optical μ) (hd : 0 < Δ) (D : ℝ) (n : ℕ) :
    inc μ D Δ n = D*Δ + 2/π *
      ∫ E, exp (-(n*Δ*E)) * w Δ E ∂μ := by
  have hi : (∫ E, exp (-(n*Δ*E)) * w Δ E ∂μ) =
      (∫ E, w (((n:ℝ)+1)*Δ) E ∂μ) - ∫ E, w (n*Δ) E ∂μ := by
    rw [← integral_sub (ho.int_w (by positivity)) (ho.int_w (by positivity))]
    refine integral_congr_ae (.of_forall fun E => ?_)
    simp only [w]
    rw [show -(((n:ℝ)+1)*Δ*E) = -(n*Δ*E) + -(Δ*E) by ring, exp_add]
    ring
  rw [hi]
  unfold inc W w
  ring

lemma inc_limit (ho : Optical μ) (hd : 0 < Δ) (D : ℝ) :
    Tendsto (inc μ D Δ) atTop (𝓝 (D*Δ)) := by
  have ht : Tendsto (fun n : ℕ => ∫ E, exp (-(n*Δ*E)) * w Δ E ∂μ)
      atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (w Δ)
      (fun n => by unfold w; fun_prop) (ho.int_w hd.le) ?_ ?_
    · intro n
      filter_upwards [ho.1] with E he
      have hw := w_nonneg hd.le he
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left hw (exp_le_one_iff.mpr (by simp; positivity))
    · filter_upwards [ho.1] with E he
      have ht : Tendsto (fun n : ℕ => -(n*Δ*E)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop.atTop_mul_const hd).atTop_mul_const he)
      simpa only [zero_mul, Function.comp_apply] using (tendsto_exp_atBot.comp ht).mul_const (w Δ E)
  rw [integral_zero] at ht
  have h := (ht.const_mul (2/π)).const_add (D*Δ)
  rw [mul_zero,add_zero] at h
  exact h.congr' (.of_forall fun n => (inc_rep ho hd D n).symm)

lemma agrees.nonpos (h : agrees μ D Δ c) (ho : Optical μ) (n : ℕ) : c (n+1) ≤ 0 := by
  rw [h.2 n, neg_nonpos,negCov]
  exact mul_nonneg (by positivity)
    (integral_nonneg_of_ae (ho.1.mono fun _ he => q_nonneg _ _ he))

lemma agrees.diff (h : agrees μ D Δ c) (ho : Optical μ) (hd : 0 < Δ) (n : ℕ) :
    inc μ D Δ (n+1) - inc μ D Δ n = 2*c (n+1) := by
  rw [h.2]
  unfold inc
  push_cast
  rw [show (n:ℝ)+1+1 = n+2 by ring]
  linarith [q_W ho hd D n]

lemma agrees.partial (h : agrees μ D Δ c) (ho : Optical μ) (hd : 0 < Δ) (n : ℕ) :
    inc μ D Δ n = c 0 + 2 * ∑ i ∈ Finset.range n, c (i+1) := by
  have h₀ : inc μ D Δ 0 = c 0 := by simp [inc,W_zero,h.1]
  have hs := Finset.sum_range_sub (inc μ D Δ) n
  simp_rw [h.diff ho hd,← Finset.mul_sum,h₀] at hs
  linarith

theorem agrees.hasSum (h : agrees μ D Δ c) (ho : Optical μ) (hd : 0 < Δ) :
    HasSum (fun n => c (n+1)) ((D*Δ-c 0)/2) := by
  have hn : HasSum (fun n => -c (n+1)) (-((D*Δ-c 0)/2)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => neg_nonneg.mpr (h.nonpos ho i))]
    refine (((inc_limit ho hd D).sub_const (c 0)).div_const 2).neg.congr' (.of_forall fun n => ?_)
    simp only [h.partial ho hd n,Finset.sum_neg_distrib]
    ring
  simpa only [neg_neg] using hn.neg

theorem agrees.finite (h : agrees μ D Δ c) (ho : Optical μ) (hd : 0 < Δ) (n : ℕ) :
    W μ D (n*Δ) = n*c 0 +
      2 * ∑ i ∈ Finset.range n, ((n:ℝ)-(i+1))*c (i+1) := by
  induction n with
  | zero => simp [W_zero]
  | succ n ih =>
    have hi := h.partial ho hd n
    unfold inc at hi
    rw [Nat.cast_succ,Finset.sum_range_succ,sub_self,zero_mul,add_zero]
    simp_rw [show ∀ i : ℕ, ((n:ℝ)+1-(i+1))*c (i+1) =
        (n-(i+1))*c (i+1) + c (i+1) from fun i => by ring,Finset.sum_add_distrib]
    linarith

lemma agrees.remainder (h : agrees μ D Δ c) (ho : Optical μ) (hd : 0 < Δ) (n : ℕ) :
    W μ D (n*Δ) - n*(D*Δ) = 2 * (
      (∑ i ∈ Finset.range n, ((i:ℝ)+1)*|c (i+1)|) +
      ∑' i : ℕ, (n:ℝ)*|c (i+n+1)|) := by
  have hs := h.hasSum ho hd
  have ht := hs.summable.sum_add_tsum_nat_add n
  rw [hs.tsum_eq] at ht
  rw [h.finite ho hd n]
  simp_rw [abs_of_nonpos (h.nonpos ho _), mul_neg, Finset.sum_neg_distrib, tsum_neg,
    tsum_mul_left, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linear_combination 2 * (n:ℝ) * ht

lemma agrees.bounded (h : agrees μ D Δ c) (ho : Optical μ) (hd : 0 < Δ)
    (hs : Summable (fun i : ℕ => ((i:ℝ)+1)*|c (i+1)|)) (n : ℕ) :
    |W μ D (n*Δ) - n*(D*Δ)| ≤ 2 * ∑' i : ℕ, ((i:ℝ)+1)*|c (i+1)| := by
  rw [h.remainder ho hd n,abs_of_nonneg (by positivity), ← hs.sum_add_tsum_nat_add n]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num)
  have h₁ := (summable_nat_add_iff n).mpr hs
  have h₂ : ∀ i : ℕ, (n:ℝ)*|c (i+n+1)| ≤ ((↑(i+n):ℝ)+1)*|c (i+n+1)| := by
    intro i
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith [(Nat.cast_nonneg (α:=ℝ) i)])
      (abs_nonneg _)
  exact (h₁.of_nonneg_of_le (fun _ => by positivity) h₂).tsum_le_tsum h₂ h₁

lemma agrees.positive (h : agrees μ D Δ c) (ho : Optical μ) (hd : 0 < Δ)
    (hc : ∀ k, 0 ≤ c (k+1)) :
    D*Δ = c 0 ∧ ∀ n : ℕ, W μ D (n*Δ) = n*c 0 := by
  have he (k) := le_antisymm (h.nonpos ho k) (hc k)
  have hs := (h.hasSum ho hd).tsum_eq
  simp only [he,tsum_zero] at hs
  refine ⟨by linarith,fun n => ?_⟩
  simp [h.finite ho hd n,he]

lemma bad_moment {c : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hc : ∀ᶠ k : ℕ in atTop, a/(k:ℝ)^2 ≤ -c k) :
    ¬Summable (fun i : ℕ => ((i:ℝ)+1)*|c (i+1)|) := by
  intro hs
  have hs' : Summable (fun k : ℕ => (k:ℝ)*|c k|/a) := by
    apply (summable_nat_add_iff 1).mp
    simpa using hs.div_const a
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hc.and (eventually_gt_atTop (0:ℕ)))
  apply (lt_irrefl 1 : ¬ (1:ℕ) < 1)
  apply Real.summable_one_div_nat_pow.mp
  apply (summable_nat_add_iff N).mp
  refine ((summable_nat_add_iff N).mpr hs').of_nonneg_of_le (fun n => by positivity) ?_
  intro n
  let k := n+N
  obtain ⟨hl, hk⟩ := hN k (by unfold k; omega)
  have hk' : 0 < (k:ℝ) := by positivity
  have h := hl.trans (neg_le_abs _)
  change 1/(k:ℝ)^1 ≤ (k:ℝ)*|c k|/a
  field_simp at h ⊢
  linarith

end Pinch
