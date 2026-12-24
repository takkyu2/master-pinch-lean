module

public import Pinch.Chernoff

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open scoped Matrix

/-- Local pressure with the chemical potential based at zero. The error
is per box area and may depend on the fixed field t. -/
def BoxPressure {ι : ℕ → Type*} [∀ j, Fintype (ι j)] (H : ∀ j, Matrix (ι j) (ι j) ℂ)
    (N : ∀ j, ι j → ℝ) (R : ℕ → ℝ) (P : ℝ → ℝ) :=
  ∀ᶠ t in 𝓝 (0:ℝ), ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : ι j → ℂ,
    (P 0-P t-ε) * R j ^ 2 * sqMass x ≤ energyQ (H j) x - t * meanQ (N j) x

lemma smooth_neg {ι : Type*} [Fintype ι] {H : Matrix ι ι ℂ}
    {N : ι → ℝ} {R ε B : ℝ} (h : SmoothBox H N R ε B) : SmoothBox H (-N) R ε B := by
  obtain ⟨Q,hq,hd,hw⟩ := h
  refine ⟨-Q,fun i => ?_,fun i j hij => ?_,fun i => ?_⟩
  · simpa only [Pi.neg_apply,neg_sub_neg,abs_sub_comm] using hq i
  · simpa only [Pi.neg_apply,neg_sub_neg,abs_sub_comm] using hd i j hij
  · simpa using hw i

lemma deviation_bound {ι : Type*} [Fintype ι] (ψ : ι → ℂ) (N : ι → ℝ) (R l u δ : ℝ) :
    deviation ψ N R l u δ ≤ tailProb ψ N R l δ + tailProb ψ (-N) R (-u) δ := by
  unfold deviation tailProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : -N i / R^2 ≤ -u-δ ↔ u+δ ≤ N i / R^2 := by
    rw [neg_div]
    constructor <;> intro h <;> linarith
  simp only [Pi.neg_apply,he]
  by_cases h : N i/R^2 ≤ l-δ <;> by_cases hh : u+δ ≤ N i/R^2 <;>
    simp [h,hh]

variable {ι : ℕ → Type*} [∀ j, Fintype (ι j)] {H : ∀ j, Matrix (ι j) (ι j) ℂ}
    {ψ : ∀ j, ι j → ℂ} {N : ∀ j, ι j → ℝ} {R : ℕ → ℝ} {P : ℝ → ℝ}
    {l u n B δ : ℝ}

lemma both_secants (hp : HasDerivAt P n 0) :
    Tendsto (fun h => (P 0-P (-h))/h) (𝓝[>] (0:ℝ)) (𝓝 n) ∧
    Tendsto (fun h => (P h-P 0)/h) (𝓝[>] (0:ℝ)) (𝓝 n) := by
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝[≠] 0) := nhdsGT_le_nhdsNE 0
  have hn : Tendsto (fun h : ℝ => -h) (𝓝[>] 0) (𝓝[≠] 0) := by
    have hh : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hh.neg,?_⟩
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact neg_ne_zero.mpr hh.ne'
  have h := hp.tendsto_slope_zero
  constructor
  · refine (h.comp hn).congr' (.of_forall fun x => ?_)
    simp [div_eq_mul_inv]
    ring
  · simpa [Function.comp_def,smul_eq_mul,div_eq_inv_mul] using h.comp ht

lemma trial_from_pressure (hP : BoxPressure H N R P) (hδ : 0 < δ)
    (hl : Tendsto (fun h => (P 0-P (-h))/h) (𝓝[>] (0:ℝ)) (𝓝 l))
    (hu : Tendsto (fun h => (P h-P 0)/h) (𝓝[>] (0:ℝ)) (𝓝 u)) :
    ∃ h : ℝ, 0 < h ∧ ∀ᶠ j in atTop,
      (∀ x, h*((l-δ/4)*R j^2*sqMass x - meanQ (N j) x) ≤ energyQ (H j) x) ∧
      (∀ x, h*((-u-δ/4)*R j^2*sqMass x - meanQ (-(N j)) x) ≤ energyQ (H j) x) := by
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hn : Tendsto (fun x : ℝ => -x) (𝓝[>] 0) (𝓝 0) := by simpa using ht.neg
  obtain ⟨h,h₀,h₁,h₂,h₃,h₄⟩ :=
    ((show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).and
      ((hl.eventually_const_lt (show l-δ/8 < l by linarith)).and
      ((hu.eventually_lt_const (show u < u+δ/8 by linarith)).and
      ((ht.eventually hP).and (hn.eventually hP))))).exists
  have hε : 0 < h*δ/8 := by positivity
  refine ⟨h,h₀,?_⟩
  filter_upwards [h₃ _ hε,h₄ _ hε] with j hj hk
  constructor
  · intro x
    have hle := (lt_div_iff₀ h₀).mp h₁
    linarith [hk x, mul_le_mul_of_nonneg_right hle.le
      (mul_nonneg (sq_nonneg (R j)) (sqMass_nn x))]
  · intro x
    rw [show meanQ (-(N j)) x = -meanQ (N j) x by simp [meanQ, Finset.sum_neg_distrib]]
    have hle := (div_lt_iff₀ h₀).mp h₂
    linarith [hj x, mul_le_mul_of_nonneg_right hle.le
      (mul_nonneg (sq_nonneg (R j)) (sqMass_nn x))]

theorem box_tails (hr : Tendsto R atTop atTop) (hP : BoxPressure H N R P)
    (hl : Tendsto (fun h => (P 0-P (-h))/h) (𝓝[>] (0:ℝ)) (𝓝 l))
    (hu : Tendsto (fun h => (P h-P 0)/h) (𝓝[>] (0:ℝ)) (𝓝 u))
    (hδ : 0 < δ) (hB : 0 < B)
    (hg : ∀ᶠ j in atTop, (H j)ᴴ = H j ∧ H j *ᵥ ψ j = 0 ∧ sqMass (ψ j) = 1 ∧
      SmoothBox (H j) (N j) (R j) (δ/8) B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, deviation (ψ j) (N j) (R j) l u δ ≤
      2 * exp (-(c * R j^3)) := by
  obtain ⟨h,hh,ht⟩ := trial_from_pressure hP hδ hl hu
  obtain ⟨c,hc,hc'⟩ := one_tail hB hh hδ
  refine ⟨c,hc,?_⟩
  filter_upwards [hg,ht,hr.eventually (eventually_gt_atTop 0)] with j hj h₁ hr'
  obtain ⟨hs,he,hψ,hq⟩ := hj
  rw [two_mul]
  exact (deviation_bound _ _ _ _ _ _).trans (add_le_add
    (hc' _ hr' _ _ _ _ hs he hψ hq h₁.1)
    (hc' _ hr' _ _ _ _ hs he hψ (smooth_neg hq) h₁.2))

end Pinch
