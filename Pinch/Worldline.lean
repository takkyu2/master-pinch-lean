module

public import Pinch.Pulse

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {Y : Ω → ℝ} {X : ℕ → Ω → ℝ} {μ : Measure ℝ} {D Δ : ℝ}

theorem curvature_eq (hY : MemLp Y 2 ρ) : curvature ρ Y = variance Y ρ := by
  let f := fun ω => Y ω - ∫ v, Y v ∂ρ
  have hf : MemLp f 2 ρ := hY.sub (memLp_const _)
  have hi : MemLp id (↑(2:ℕ)) (ρ.map f) := by
    rw [memLp_map_measure_iff (by fun_prop) hf.aemeasurable]
    simpa using hf
  change -(iteratedDeriv 2 (charFun (ρ.map f)) 0).re = _
  rw [iteratedDeriv_charFun_zero hi, integral_map hf.aemeasurable (by fun_prop),
    variance_eq_integral hY.aemeasurable, Complex.I_sq]
  simp [f]

lemma variance_response (ho : Optical μ) (hd : 0 < Δ)
    (hs : stationary ρ X) (hm : matchesPulse ρ X μ D Δ) (k n : ℕ) :
    variance (X (n+k) - X k) ρ = W μ D (n*Δ) := by
  rw [(hs.2 k n).variance_eq, ← curvature_eq ((hs.1 n).sub (hs.1 0)), hm n,
    pulse_identity ho (by positivity)]

lemma endpoint_covariance {A B C D : Ω → ℝ}
    (ha : MemLp A 2 ρ) (hb : MemLp B 2 ρ) (hc : MemLp C 2 ρ) (hd : MemLp D 2 ρ) :
    2 * covariance (B-A) (D-C) ρ = variance (D-A) ρ - variance (D-B) ρ -
      variance (C-A) ρ + variance (C-B) ρ := by
  rw [covariance_comm,covariance_sub_sub hd hc hb ha,
    variance_sub hd ha,variance_sub hd hb,variance_sub hc ha,variance_sub hc hb]
  ring

lemma cov_diff (ho : Optical μ) (hd : 0 < Δ) (hs : stationary ρ X)
    (hm : matchesPulse ρ X μ D Δ) (n : ℕ) :
    2 * blockCov ρ X (n+1) =
    W μ D (((n:ℝ)+2)*Δ) - 2 * W μ D (((n:ℝ)+1)*Δ) + W μ D (n*Δ) := by
  have hw := variance_response ho hd hs hm
  unfold blockCov
  rw [endpoint_covariance (hs.1 0) (hs.1 1) (hs.1 (n+1)) (hs.1 (n+1+1))]
  have h₁ := hw 0 (n+1+1)
  have h₂ := hw 1 (n+1)
  have h₃ := hw 0 (n+1)
  have h₄ := hw 1 n
  simp only [Nat.add_zero,Nat.cast_add,Nat.cast_one,show (n:ℝ)+1+1 = n+2 by ring] at h₁ h₂ h₃
  rw [h₁,h₂,h₃,h₄]
  ring

lemma cov_zero (ho : Optical μ) (hd : 0 < Δ) (hs : stationary ρ X)
    (hm : matchesPulse ρ X μ D Δ) :
    blockCov ρ X 0 = W μ D Δ := by
  have hw := variance_response ho hd hs hm 0 1
  simpa [blockCov,covariance_self ((hs.1 1).sub (hs.1 0)).aemeasurable] using hw

def q (Δ : ℝ) (n : ℕ) (E : ℝ) :=
  exp (-(n*Δ*E)) * (1-exp (-(Δ*E)))^2 / E

def negCov (μ : Measure ℝ) (Δ : ℝ) (n : ℕ) := 1/π * ∫ E, q Δ n E ∂μ

lemma q_nonneg (Δ : ℝ) (n : ℕ) {E : ℝ} (he : 0 < E) : 0 ≤ q Δ n E := by
  unfold q
  positivity

lemma q_eq (Δ : ℝ) (n : ℕ) (E : ℝ) :
    w (((n:ℝ)+2)*Δ) E - 2 * w (((n:ℝ)+1)*Δ) E + w (n*Δ) E = - q Δ n E := by
  unfold w q
  rw [show -(((n:ℝ)+2)*Δ*E) = -(n*Δ*E) + (-(Δ*E) + -(Δ*E)) by ring,
    show -(((n:ℝ)+1)*Δ*E) = -(n*Δ*E) + -(Δ*E) by ring, exp_add,exp_add,exp_add]
  ring

lemma q_int (ho : Optical μ) (hd : 0 < Δ) (n : ℕ) : Integrable (q Δ n) μ := by
  have h₀ := ho.int_w (mul_nonneg (Nat.cast_nonneg n) hd.le)
  have h₁ := ho.int_w (show 0 ≤ ((n:ℝ)+1)*Δ by positivity)
  have h₂ := ho.int_w (show 0 ≤ ((n:ℝ)+2)*Δ by positivity)
  refine (((h₂.sub (h₁.const_mul 2)).add h₀).neg).congr (.of_forall fun E => ?_)
  exact neg_eq_iff_eq_neg.mpr (q_eq Δ n E)

lemma q_W (ho : Optical μ) (hd : 0 < Δ) (D : ℝ) (n : ℕ) :
    W μ D (((n:ℝ)+2)*Δ) - 2 * W μ D (((n:ℝ)+1)*Δ) + W μ D (n*Δ) =
    -2 * negCov μ Δ n := by
  have h₀ := ho.int_w (mul_nonneg (Nat.cast_nonneg n) hd.le)
  have h₁ := ho.int_w (show 0 ≤ ((n:ℝ)+1)*Δ by positivity)
  have h₂ := ho.int_w (show 0 ≤ ((n:ℝ)+2)*Δ by positivity)
  have h : (∫ E, w (((n:ℝ)+2)*Δ) E - 2 * w (((n:ℝ)+1)*Δ) E + w (n*Δ) E ∂μ) =
      -(∫ E, q Δ n E ∂μ) := by
    simp_rw [q_eq, integral_neg]
  have hi : Integrable (fun E => w (((n:ℝ)+2)*Δ) E - 2 * w (((n:ℝ)+1)*Δ) E) μ :=
    h₂.sub (h₁.const_mul 2)
  rw [integral_add hi h₀, integral_sub h₂ (h₁.const_mul 2),
    integral_const_mul] at h
  unfold W negCov
  unfold w at h
  linear_combination (2/π) * h

theorem cov_formula (ho : Optical μ) (hd : 0 < Δ) (hs : stationary ρ X)
    (hm : matchesPulse ρ X μ D Δ) (n : ℕ) : blockCov ρ X (n+1) = -negCov μ Δ n := by
  linarith [cov_diff ho hd hs hm n, q_W ho hd D n]

lemma cov_sign (ho : Optical μ) (hd : 0 < Δ) (hs : stationary ρ X)
    (hm : matchesPulse ρ X μ D Δ) (n : ℕ) : blockCov ρ X (n+1) ≤ 0 := by
  rw [cov_formula ho hd hs hm, neg_nonpos,negCov]
  exact mul_nonneg (by positivity)
    (integral_nonneg_of_ae (ho.1.mono fun _ he => q_nonneg _ _ he))

def agrees (μ : Measure ℝ) (D Δ : ℝ) (c : ℕ → ℝ) :=
  c 0 = W μ D Δ ∧ ∀ n, c (n+1) = -negCov μ Δ n

lemma corr_agrees (μ : Measure ℝ) (D Δ : ℝ) : agrees μ D Δ (corr μ D Δ) := by
  refine ⟨by simp [corr], fun n => ?_⟩
  simp [corr,negCov,q]

lemma block_corr (ho : Optical μ) (hd : 0 < Δ) (hs : stationary ρ X)
    (hm : matchesPulse ρ X μ D Δ) : blockCov ρ X = corr μ D Δ := by
  funext k
  rcases k with _ | n
  · exact (cov_zero ho hd hs hm).trans (corr_agrees μ D Δ).1.symm
  · exact (cov_formula ho hd hs hm n).trans ((corr_agrees μ D Δ).2 n).symm

end Pinch
