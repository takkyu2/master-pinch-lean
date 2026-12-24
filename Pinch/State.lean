module

public import Pinch.Laplace

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H U : Matrix ι ι ℂ}
    {E : ι → ℝ} {ψ : ι → ℂ}

lemma norm_expect (hn : sqMass ψ = 1) (T : Matrix ι ι ℂ) : ‖expect ψ T‖ ≤ ‖T‖ := by
  let v := (EuclideanSpace.equiv ι ℂ).symm ψ
  let w := (EuclideanSpace.equiv ι ℂ).symm (T *ᵥ ψ)
  have hs : ‖v‖^2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; exact hn
  have hv : ‖v‖ = 1 := by nlinarith [norm_nonneg v]
  have hh : expect ψ T = inner ℂ v w := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    rfl
  have hw : ‖w‖ ≤ ‖T‖ * ‖v‖ := l2_opNorm_mulVec T v
  rw [hh]
  exact (norm_inner_le_norm v w).trans (by simpa only [hv,mul_one,one_mul] using hw)

def expectation (ψ : ι → ℂ) : Matrix ι ι ℂ →ₗ[ℂ] ℂ where
  toFun := expect ψ
  map_add' := by intro x y; simp [expect,add_mulVec,dotProduct_add]
  map_smul' := by intro c x; simp [expect,smul_mulVec,dotProduct_smul]

lemma state_map (hn : sqMass ψ = 1) :
    ∃ ω : Matrix ι ι ℂ →L[ℂ] ℂ, ‖ω‖ ≤ 1 ∧ ∀ T, ω T = expect ψ T := by
  have hb (T) : ‖expectation ψ T‖ ≤ 1 * ‖T‖ := by
    rw [one_mul]
    exact norm_expect hn T
  exact ⟨(expectation ψ).mkContinuous 1 hb,
    LinearMap.mkContinuous_norm_le _ zero_le_one _,fun _ => rfl⟩

end Pinch
