module

public import Pinch.Retarded

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Metric

variable {μ : Measure ℝ} {s : ℝ → Measure ℝ} {a C v ν : ℝ}
    {d : ℕ → ℕ} {J : ∀ r, Fin (d r) → ℝ → ℂ}
    {H : ∀ r, Fin (d r) → ℂ → ℂ} {D : ℂ → ℂ}

def shell (J : ∀ r, Fin (d r) → ℝ → ℂ) (H : ∀ r, Fin (d r) → ℂ → ℂ)
    (ν : ℝ) (r : ℕ) (z : ℂ) := ∑ i, H r i z * retarded (J r i) ν

def shellBound (a C ν : ℝ) (r : ℕ) := (2*C^3/ν) * (((r:ℝ)+1)*exp (-(2*a*ν))^r)

lemma shell_major (hC : 0 < C) (hn : 0 < ν) (hv : ν ≤ 2*v) (h₁ : 2*a*ν ≤ 1)
    (hd : ∀ r, (d r:ℝ) ≤ C * (r+1))
    (hc : ∀ r i, Channel C v a r (J r i) (H r i))
    (r : ℕ) (z : ℂ) (hz : z ∈ ball (0:ℂ) (2*a*ν)) :
    ‖shell J H ν r z‖ ≤ shellBound a C ν r := by
  rw [mem_ball,dist_zero_right] at hz
  unfold shell
  refine (norm_sum_le _ _).trans ?_
  have h (i) := (hc r i).decay hC hn hv (hz.trans_le h₁) hz.le
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (hd r) (by positivity)).trans_eq ?_
  unfold shellBound
  ring

lemma shell_sum (hC : 0 < C) (ha : 0 < a) (hn : 0 < ν) (h₁ : 2*a*ν ≤ 1) :
    ∃ L, HasSum (shellBound a C ν) L ∧ L ≤ (2*C^3/a^2)/ν^3 := by
  have hx : 0 < 2*a*ν := by positivity
  refine ⟨_,(geo_shell hx).mul_left (2*C^3/ν),?_⟩
  refine (mul_le_mul_of_nonneg_left (geo_le hx h₁) (by positivity : 0 ≤ 2*C^3/ν)).trans_eq ?_
  field_simp
  norm_num

lemma retarded_analytic (hC : 0 < C) (ha : 0 < a) (hn : 0 < ν) (hn' : ν ≤ 1)
    (hv : ν ≤ 2*v) (h₁ : 2*a*ν ≤ 1) (hD : DifferentiableOn ℂ D (ball 0 1))
    (hD' : ∀ z : ℂ, ‖z‖ < 1 → ‖D z‖ ≤ C) (hd : ∀ r, (d r:ℝ) ≤ C * (r+1))
    (hc : ∀ r i, Channel C v a r (J r i) (H r i)) :
    DifferentiableOn ℂ (fun z => D z + ∑' r, shell J H ν r z) (ball 0 (2*a*ν)) ∧
    ∀ z ∈ ball (0:ℂ) (2*a*ν), ‖D z + ∑' r, shell J H ν r z‖ ≤ (C+2*C^3/a^2)/ν^3 := by
  obtain ⟨L,hL,hL'⟩ := shell_sum hC ha hn h₁
  have hb := shell_major hC hn hv h₁ hd hc
  constructor
  · refine (hD.mono (ball_subset_ball h₁)).add
      (Complex.differentiableOn_tsum_of_summable_norm hL.summable ?_ isOpen_ball hb)
    intro r
    exact DifferentiableOn.fun_sum fun i _ =>
      ((hc r i).2.1.mono (ball_subset_ball h₁)).mul_const _
  intro z hz
  have hu := fun r => hb r z hz
  have h₂ := (hL.summable.of_norm_bounded hu).hasSum.norm_le_of_bounded hL hu
  have h₃ : ‖z‖ < 1 := by rw [mem_ball,dist_zero_right] at hz; exact hz.trans_le h₁
  refine (norm_add_le _ _).trans ?_
  rw [add_div]
  refine add_le_add ((hD' z h₃).trans ?_) (h₂.trans hL')
  exact le_div_self hC.le (by positivity) (pow_le_one₀ hn.le hn')

lemma make_disk {f : ℂ → ℂ} {M : ℝ} (ha : 0 < a) (hn : 0 < ν)
    (hf : DifferentiableOn ℂ f (ball 0 (2*a*ν)))
    (hb : ∀ z ∈ ball (0:ℂ) (2*a*ν), ‖f z‖ ≤ M/ν^3)
    (hr : ∀ p : ℝ, |p| ≤ a*ν → ↑(response μ s ν p) = f p) : OnDisk μ s a M ν := by
  let r : ℂ := ↑(a*ν)
  have hmap (z : ℂ) (hz : ‖z‖ ≤ 1) : r*z ∈ ball (0:ℂ) (2*a*ν) := by
    rw [mem_ball,dist_zero_right,norm_mul]
    have h : ‖r‖ = a*ν := by simp only [r,Complex.norm_real,Real.norm_of_nonneg (mul_pos ha hn).le]
    rw [h]
    exact (mul_le_of_le_one_right (by positivity) hz).trans_lt (by nlinarith)
  have hdiff : DifferentiableOn ℂ (fun z => f (r*z)) (closedBall 0 1) :=
    hf.comp (by fun_prop : DifferentiableOn ℂ (fun z => r*z) _) fun _ hz =>
      hmap _ (by simpa using hz)
  refine ⟨fun z => (f (r*z)+f (r*(-z)))/2,?_,?_,?_,?_⟩
  · exact (hdiff.add (hdiff.comp (by fun_prop : DifferentiableOn ℂ (fun z : ℂ => -z) (closedBall 0 1))
      (fun _ hz => by simpa using hz))).div_const _
  · intro z
    simp [add_comm]
  · intro z hz
    rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact (norm_add_le _ _).trans (by
      linarith [hb _ (hmap z hz),hb _ (hmap (-z) (by simpa using hz))])
  · intro x hx
    have hx' : |a*ν*x| ≤ a*ν := by
      rw [abs_mul,abs_of_pos (mul_pos ha hn)]
      exact mul_le_of_le_one_right (by positivity) hx
    have hr' := hr (-(a*ν*x)) (by simpa using hx')
    rw [response_even,Complex.ofReal_neg,Complex.ofReal_mul] at hr'
    have hreq := hr _ hx'
    rw [Complex.ofReal_mul] at hreq
    dsimp only [r]
    rw [mul_neg,← hr',← hreq]
    ring

theorem analytic_disk (ha : 0 < a) (hC : 0 < C) (hv : 0 < v)
    (h : Conical μ s a C v) :
    LocalDisk μ s a (C + 2*C^3/a^2) := by
  obtain ⟨d,J,H,D,hD,hD',hd,hc,h⟩ := h
  filter_upwards [h,Ioo_mem_nhdsGT one_pos,Ioo_mem_nhdsGT (by positivity : 0 < 2*v),
    Ioo_mem_nhdsGT (by positivity : 0 < 1/(2*a))] with ν hg hn hv' h₁
  have hsmall : 2*a*ν ≤ 1 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ (by positivity : 0 < 2*a)).mp h₁.2).le
  obtain ⟨hf,hb⟩ := retarded_analytic hC ha hn.1 hn.2.le hv'.2.le hsmall hD hD' hd hc
  exact make_disk ha hn.1 hf hb fun p hp => hg p
    (hp.trans_lt (by nlinarith [hn.1]))

end Pinch
