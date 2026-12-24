module

public import Pinch.Tilt

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

def tailProb {ι : Type*} [Fintype ι] (ψ : ι → ℂ) (N : ι → ℝ) (R n δ : ℝ) :=
  ∑ i, if N i / R^2 ≤ n-δ then ‖ψ i‖^2 else 0

open Matrix
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] {H : Matrix ι ι ℂ} {Q N : ι → ℝ} {ψ : ι → ℂ}
    {t R B b ε h δ n : ℝ}

lemma linear_exp (Q : ι → ℝ) (ψ : ι → ℂ) (t b : ℝ) :
    sqMass (tilt Q t b ψ) + 2*b*(meanQ Q (tilt Q t b ψ) - t*sqMass (tilt Q t b ψ)) ≤
      sqMass ψ := by
  unfold sqMass meanQ
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*b*(Q i-t)))
    (sq_nonneg ‖tilt Q t b ψ i‖)
  have hh : exp (2*b*(Q i-t))*‖tilt Q t b ψ i‖^2 = ‖ψ i‖^2 := by
    rw [tilt_size,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
  rw [hh] at he
  linarith

lemma mean_compare (hn : ∀ i, |Q i-N i| ≤ ε) (x : ι → ℂ) :
    meanQ N x ≤ meanQ Q x + ε * sqMass x := by
  unfold meanQ sqMass
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hn i)).1]) (sq_nonneg _)

lemma tilt_mass (hs : Hᴴ = H) (hg : H *ᵥ ψ = 0) (hψ : sqMass ψ = 1)
    (hB : 0 < B) (hr : 0 < R) (hb : 0 < b) (hh : 0 < h) (hδ : 0 < δ)
    (hm : ∀ x : ℝ, |x| ≤ b*B → |1-exp x| ≤ (h*δ/8)/B)
    (hd : ∀ i j, H i j ≠ 0 → R*|Q i-Q j| ≤ B)
    (hw : ∀ i, ∑ j, (if Q i = Q j then 0 else ‖H i j‖) ≤ B*R^2)
    (hq : ∀ i, |Q i-N i| ≤ δ/8*R^2)
    (hv : ∀ x, h*((n-δ/4)*R^2*sqMass x - meanQ N x) ≤ energyQ H x) :
    sqMass (tilt Q ((n-δ/2)*R^2) (b*R) ψ) ≤ 1 := by
  let t := (n-δ/2)*R^2
  let x := tilt Q t (b*R) ψ
  have hg' := tilt_energy hs hg hB (by positivity : 0 < h*δ/8) hr hb hm hd hw t
  have hl : t * sqMass x ≤ meanQ Q x := by
    apply le_of_mul_le_mul_left _ hh
    have hu : h*((n-δ/4)*R^2*sqMass x - meanQ N x) ≤ h*δ/8*R^2*sqMass x := (hv x).trans hg'
    unfold t
    linarith [mul_le_mul_of_nonneg_left (mean_compare hq x) hh.le]
  have hs' := mul_nonneg (by positivity : 0 ≤ 2*(b*R)) (sub_nonneg.mpr hl)
  exact (le_add_of_nonneg_right hs').trans ((linear_exp Q ψ t (b*R)).trans_eq hψ)

lemma tilt_markov (hr : 0 < R) (hb : 0 < b) (hδ : 0 < δ)
    (hq : ∀ i, |Q i-N i| ≤ δ/8*R^2)
    (hm : sqMass (tilt Q ((n-δ/2)*R^2) (b*R) ψ) ≤ 1) :
    tailProb ψ N R n δ ≤ exp (-(b*δ/2 * R^3)) := by
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  apply le_trans _ hm
  rw [tailProb,Finset.sum_mul,sqMass]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h
  · rw [tilt_size,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [exp_le_exp]
    have ht : Q i - (n-δ/2)*R^2 ≤ -(δ/4*R^2) := by
      linarith [(div_le_iff₀ (by positivity : 0 < R^2)).mp h,(abs_le.mp (hq i)).2,
        mul_pos hδ (sq_pos_of_pos hr)]
    linarith [mul_le_mul_of_nonneg_left ht (mul_pos hb hr).le]
  · rw [zero_mul]; positivity

theorem one_tail (hB : 0 < B) (hh : 0 < h) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (R : ℝ), 0 < R → ∀ {ι : Type*} [Fintype ι]
      (H : Matrix ι ι ℂ) (ψ : ι → ℂ) (N : ι → ℝ) (n : ℝ),
      Hᴴ = H → H *ᵥ ψ = 0 → sqMass ψ = 1 → SmoothBox H N R (δ/8) B →
      (∀ x, h*((n-δ/4)*R^2*sqMass x - meanQ N x) ≤ energyQ H x) →
      tailProb ψ N R n δ ≤ exp (-(c * R^3)) := by
  obtain ⟨b,hb,hm⟩ := small_exponent hB (by positivity : 0 < h*δ/8)
  refine ⟨b*δ/2,by positivity,?_⟩
  intro R hr ι _ H ψ N n hs hg hψ hq hv
  obtain ⟨Q,hq,hd,hw⟩ := hq
  exact tilt_markov hr hb hδ hq (tilt_mass hs hg hψ hB hr hb hh hδ hm hd hw hq hv)

end Pinch
