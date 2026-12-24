module

public import Pinch.Difference
public import Pinch.Window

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

variable {H J : Matrix ι ι ℂ}

lemma imag_expect (h : Eigenbox H U E ψ) (hj : Jᴴ = J) (t : ℝ) :
    (expect ψ (J * NormedSpace.exp (t • (-H)) * J)).re =
      ∑ i, ‖amp U ψ J i‖^2 * exp (-(t * |E i|)) := by
  have he := expect_time h J (-(t:ℂ))
  have hs : (-(t:ℂ)) • H = t • (-H) := by
    rw [neg_smul,smul_neg]
    ext i j
    simp [Complex.real_smul]
  rw [hj,hs,← mul_assoc] at he
  rw [he,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abs_of_nonneg (h.2.2.2.1 i),Complex.re_ofReal_mul,neg_mul,← Complex.ofReal_mul,
    ← Complex.ofReal_neg,← Complex.ofReal_exp,Complex.ofReal_re]

lemma level_correction (h : Eigenbox H U E ψ) (hj : Jᴴ = J) (τ : ℝ) :
    correction ψ H J τ = ∑ i, ‖amp U ψ J i‖^2 * window τ (E i) := by
  simp only [correction,imag_expect h hj,Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [window,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    ring
  · intro i _
    apply Continuous.intervalIntegrable
    fun_prop

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {Y : Ω → ℝ}

theorem jump_formula (h : Eigenbox (∑ e, B e) U E ψ) (hj : (jumpJ B d)ᴴ = jumpJ B d)
    (ht : 0 ≤ τ) (hy : MemLp Y 2 ρ)
    (hp : ∀ᶠ θ in 𝓝 (0:ℝ), ctest ρ Y θ =
      (expect ψ (NormedSpace.exp (τ • (-tiltedH B d θ)))).re) :
    variance Y ρ = τ * jumpK B d ψ -
      2 * ∑ i, ‖amp U ψ (jumpJ B d) i‖^2 * window τ (E i) := by
  rw [finite_variance h ht hy hp,level_correction h hj]

end Pinch
