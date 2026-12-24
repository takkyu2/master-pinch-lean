module

public import Pinch.Duhamel
public import Pinch.Characteristic

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
open ProbabilityTheory

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {U : Matrix ι ι ℂ} {ψ : ι → ℂ} {E : ι → ℝ}
    {B : α → Matrix ι ι ℂ} {d : α → ℝ} {τ θ : ℝ}


lemma opposite (y θ : ℝ) (z : ℂ) :
    (plane y θ * z).re + (plane y (-θ) * z).re =
      2 * cos (θ*y) * z.re := by
  have hu : plane y θ = Complex.exp (↑(θ*y) * Complex.I) := by
    unfold plane
    rw [Complex.ofReal_mul]
    congr 1
    ring
  have hh : plane y (-θ) = conj (plane y θ) := by
    rw [plane_conj]
    simp [plane]
  rw [hh,hu,Complex.mul_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.exp_ofReal_mul_I_re]
  ring

def testK (B : α → Matrix ι ι ℂ) (d : α → ℝ) (ψ : ι → ℂ) (θ : ℝ) :=
  ∑ e, -tested θ (d e) * (expect ψ (B e)).re

omit [DecidableEq ι] in
lemma testK_cont (B : α → Matrix ι ι ℂ) (d : α → ℝ) (ψ : ι → ℂ) :
    Continuous (testK B d ψ) := by
  apply continuous_finsetSum
  intro e _
  have h : Continuous (fun θ => sinc (θ*d e/2)) := continuous_sinc.comp (by fun_prop)
  unfold tested
  fun_prop

omit [DecidableEq ι] in
lemma testK_zero (B : α → Matrix ι ι ℂ) (d : α → ℝ) (ψ : ι → ℂ) :
    testK B d ψ 0 = jumpK B d ψ := by simp [testK,tested,jumpK]

lemma bare_pair (h : Eigenbox (∑ e, B e) U E ψ) (d : α → ℝ) (θ : ℝ) :
    (expect ψ (tiltedH B d θ)).re + (expect ψ (tiltedH B d (-θ))).re =
      θ^2 * testK B d ψ θ := by
  have hz : (expect ψ (∑ e, B e)).re = 0 := by simp [expect,h.2.2.2.2.1]
  have hw (A : Matrix ι ι ℂ) : expect ψ A = expectation ψ A := rfl
  rw [← sub_zero ((expect ψ (tiltedH B d θ)).re + _),← mul_zero 2,← hz]
  simp only [tiltedH,testK,hw,map_sum,map_smul,smul_eq_mul,Complex.re_sum,
    Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Complex.ofReal_neg,opposite]
  linear_combination (expectation ψ (B e)).re * tested_id θ (d e)

lemma theta_equation (h : Eigenbox (∑ e, B e) U E ψ) (d : α → ℝ) (θ τ : ℝ) :
    let f (t : ℝ) := (expect ψ (NormedSpace.exp (τ • (-tiltedH B d t)))).re
    let r (t : ℝ) := correction ψ (tiltedH B d t) (difference B d t) τ
    2 - (f θ + f (-θ)) = θ^2 * (τ * testK B d ψ θ - (r θ + r (-θ))) := by
  have hs : sqMass ψ = 1 := h.2.2.2.2.2
  dsimp only
  rw [duhamel hs,duhamel hs,second_cancel h,second_cancel h,neg_sq]
  linear_combination τ * bare_pair h d θ

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {Y : Ω → ℝ}

theorem finite_variance (h : Eigenbox (∑ e, B e) U E ψ) (ht : 0 ≤ τ)
    (hy : MemLp Y 2 ρ)
    (hp : ∀ᶠ θ in 𝓝 (0:ℝ), ctest ρ Y θ =
      (expect ψ (NormedSpace.exp (τ • (-tiltedH B d θ)))).re) :
    variance Y ρ = τ * jumpK B d ψ - 2 * correction ψ (∑ e, B e) (jumpJ B d) τ := by
  let r := fun θ => correction ψ (tiltedH B d θ) (difference B d θ) τ
  have hr : Continuous r := correction_continuous ht h.2.2.2.2.2 B d
  have hc : Continuous (fun θ => τ * testK B d ψ θ - (r θ + r (-θ))) :=
    (continuous_const.mul (testK_cont _ _ _)).sub (hr.add (hr.comp continuous_neg))
  have hc' := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have he : tiltedH B d 0 = ∑ e, B e := by simp [tiltedH,plane_zero]
  rw [testK_zero,neg_zero,← two_mul,show r 0 = correction ψ (∑ e, B e) (jumpJ B d) τ by
    unfold r; rw [he,difference_zero]] at hc'
  apply tendsto_nhds_unique (cosine_variance hy)
  refine hc'.congr' ?_
  have ht' : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hp,mem_nhdsWithin_of_mem_nhds (ht'.eventually hp),
    self_mem_nhdsWithin] with θ h₁ h₂ (hθ : 0 < θ)
  have hh : ctest ρ Y (-θ) = ctest ρ Y θ := by simp [ctest,neg_mul]
  have heq := theta_equation h d θ τ
  dsimp only at heq
  rw [← h₁,← h₂,hh] at heq
  rw [eq_div_iff (by positivity : θ^2 ≠ 0),mul_comm]
  exact heq.symm.trans (by ring)

end Pinch
