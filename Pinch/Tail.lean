module

public import Pinch.Moment

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {μ : Measure ℝ} {σ t Δ E : ℝ}

def damp (t E : ℝ) := E*exp (-(t*E))

lemma moment_expr (_ht : 0 < t) (E : ℝ) :
    gm (E/t⁻¹)/t⁻¹ = t^2 * damp t E := by
  unfold gm damp
  simp only [div_inv_eq_mul, mul_comm E t]
  ring

lemma damp_int (ho : Optical μ) (ht : 0 < t) : Integrable (damp t) μ := by
  refine ((moment_int ho (inv_pos.mpr ht)).div_const (t^2)).congr ?_
  filter_upwards with E
  rw [moment_expr ht,mul_div_cancel_left₀ _ (by positivity)]

lemma moment_at (μ : Measure ℝ) (ht : 0 < t) :
    moment μ t⁻¹ = t^2 * ∫ E, damp t E ∂μ := by
  rw [moment, ← integral_div, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun E => moment_expr ht E)

lemma q_bounds (hd : 0 < Δ) (n : ℕ) (he : 0 < E) :
    Δ^2*damp (((n:ℝ)+2)*Δ) E ≤ q Δ n E ∧ q Δ n E ≤ Δ^2*damp (n*Δ) E := by
  have heq : q Δ n E = damp (n*Δ) E * (w Δ E)^2 := by
    unfold q w damp
    field_simp
  have h₀ : damp (n*Δ) E ≥ 0 := by unfold damp; positivity
  have hm : damp (((n:ℝ)+2)*Δ) E = damp (n*Δ) E * exp (-(Δ*E))^2 := by
    unfold damp
    rw [show -(((n:ℝ)+2)*Δ*E) = -(n*Δ*E)+(-(Δ*E) + -(Δ*E)) by ring,
      exp_add,exp_add]
    ring
  rw [heq,hm,show Δ^2*(damp (n*Δ) E * exp (-(Δ*E))^2) =
      damp (n*Δ) E * (Δ*exp (-(Δ*E)))^2 by ring, mul_comm (Δ^2) (damp (n*Δ) E)]
  exact ⟨mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (w_lower Δ he) _) h₀,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (w_nonneg hd.le he) (w_le hd.le he) _) h₀⟩

def Q (μ : Measure ℝ) (Δ : ℝ) (n : ℕ) :=
  ((n:ℝ)+1)^2 * ∫ E, q Δ n E ∂μ

def side (μ : Measure ℝ) (Δ d : ℝ) (n : ℕ) :=
  (((n:ℝ)+1)/(n+d))^2 * moment μ (((n:ℝ)+d)*Δ)⁻¹

lemma Q_sides (ho : Optical μ) (hd : 0 < Δ) :
    ∀ᶠ n in atTop, side μ Δ 2 n ≤ Q μ Δ n ∧ Q μ Δ n ≤ side μ Δ 0 n := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 < (n:ℝ) := by positivity
  have h₀ := damp_int ho (mul_pos hp hd)
  have h₂ := damp_int ho (show 0 < ((n:ℝ)+2)*Δ by positivity)
  have hl := integral_mono_ae (h₂.const_mul (Δ^2)) (q_int ho hd n)
    (ho.1.mono fun _ he => (q_bounds hd n he).1)
  have hu := integral_mono_ae (q_int ho hd n) (h₀.const_mul (Δ^2))
    (ho.1.mono fun _ he => (q_bounds hd n he).2)
  rw [integral_const_mul] at hl hu
  unfold side Q
  rw [add_zero,moment_at _ (by positivity),moment_at _ (by positivity)]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (sq_nonneg _))
    apply le_of_eq
    field_simp
  · refine le_trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) ?_
    apply le_of_eq
    field_simp

lemma factor_limit (d : ℝ) :
    Tendsto (fun n : ℕ => (((n:ℝ)+1)/(n+d))^2) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+d) atTop atTop :=
    tendsto_atTop_add_const_right _ d tendsto_natCast_atTop_atTop
  have h := ((ht.const_div_atTop (1-d)).const_add 1).pow 2
  rw [add_zero, one_pow] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  congr 1
  field_simp
  ring

lemma scale_limit (hd : 0 < Δ) (d : ℝ) :
    Tendsto (fun n : ℕ => (((n:ℝ)+d)*Δ)⁻¹) atTop (𝓝[>] 0) :=
  tendsto_inv_atTop_nhdsGT_zero.comp
    ((tendsto_atTop_add_const_right _ d tendsto_natCast_atTop_atTop).atTop_mul_const hd)

lemma Q_limit (ho : Optical μ) (hd : 0 < Δ)
    (hs : Tendsto (fun r => F μ 0 r / r) (𝓝[>] 0) (𝓝 σ)) :
    Tendsto (Q μ Δ) atTop (𝓝 σ) := by
  have h (d : ℝ) : Tendsto (side μ Δ d) atTop (𝓝 σ) := by
    show Tendsto (fun n : ℕ => (((n:ℝ)+1)/(n+d))^2 * moment μ (((n:ℝ)+d)*Δ)⁻¹) _ _
    simpa only [one_mul,Function.comp_apply] using (factor_limit d).mul
      ((moment_limit ho hs).comp (scale_limit hd d))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (h 2) (h 0)
    ((Q_sides ho hd).mono fun _ hh => hh.1)
    ((Q_sides ho hd).mono fun _ hh => hh.2)

lemma Q_pinched (ho : Optical μ) (hd : 0 < Δ) (hb : BM4 μ 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop, c ≤ Q μ Δ n ∧ Q μ Δ n ≤ C := by
  obtain ⟨c,C,hc,hC,h⟩ := moment_pinch ho hb
  refine ⟨1/2*c,2*C,by positivity,by positivity,?_⟩
  filter_upwards [Q_sides ho hd, (factor_limit 2).eventually_const_lt (by norm_num : (1:ℝ)/2 < 1),
    (factor_limit 0).eventually_lt_const (by norm_num : (1:ℝ) < 2),
    (scale_limit hd 2).eventually h,(scale_limit hd 0).eventually h] with n hn hl hu hl' hu'
  exact ⟨le_trans (mul_le_mul hl.le hl'.1 hc.le (sq_nonneg _)) hn.1,
    hn.2.trans (mul_le_mul hu.le hu'.2 (hc.le.trans hu'.1) (by norm_num))⟩

lemma cov_Q (μ : Measure ℝ) (Δ : ℝ) (n : ℕ) :
    ((↑(n+1) : ℝ)^2) * corr μ 0 Δ (n+1) = -Q μ Δ n / π := by
  rw [(corr_agrees μ 0 Δ).2,Q,negCov,Nat.cast_add,Nat.cast_one]
  ring

theorem inverse_square (ho : Optical μ) (hd : 0 < Δ) (hb : BM4 μ 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      c/(k:ℝ)^2 ≤ -corr μ 0 Δ k ∧ -corr μ 0 Δ k ≤ C/(k:ℝ)^2 := by
  obtain ⟨c,C,hc,hC,h⟩ := Q_pinched ho hd hb
  refine ⟨c/π,C/π,by positivity,by positivity,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (N+1)] with k hk
  cases k with
  | zero => omega
  | succ n =>
    have hq := hN n (by omega)
    have he : -corr μ 0 Δ (n+1) * (↑(n+1):ℝ)^2 = Q μ Δ n / π := by
      rw [mul_comm,mul_neg,cov_Q μ Δ,neg_div,neg_neg]
    rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity),he]
    exact ⟨div_le_div_of_nonneg_right hq.1 pi_pos.le, div_le_div_of_nonneg_right hq.2 pi_pos.le⟩

theorem cov_limit (ho : Optical μ) (hd : 0 < Δ)
    (hl : Tendsto (fun r => F μ 0 r / r) (𝓝[>] 0) (𝓝 σ)) :
    Tendsto (fun k : ℕ => (k:ℝ)^2 * corr μ 0 Δ k) atTop (𝓝 (-σ/π)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine ((Q_limit ho hd hl).neg.div_const π).congr' (.of_forall fun n => ?_)
  exact (cov_Q μ Δ n).symm

end Pinch
