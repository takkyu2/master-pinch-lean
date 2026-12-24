module

public import Pinch.MatrixProbe
public import Pinch.Evolution

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Matrix
open scoped Matrix ComplexConjugate

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H U : Matrix ι ι ℂ}
  {E : ι → ℝ} {ψ : ι → ℂ}

lemma spec_exp (h : Eigenbox H U E ψ) (z : ℂ) :
    NormedSpace.exp (z • H) =
      U * diagonal (fun i => Complex.exp (z * E i)) * Uᴴ := by
  let u : (Matrix ι ι ℂ)ˣ := ⟨U,Uᴴ,h.2.1,h.1⟩
  have hi := Matrix.exp_units_conj u (diagonal (z • (fun i => (E i : ℂ))))
  change NormedSpace.exp (U * diagonal (z • (fun i => (E i : ℂ))) * Uᴴ) =
    U * NormedSpace.exp (diagonal (z • (fun i => (E i : ℂ)))) * Uᴴ at hi
  rw [Matrix.exp_diagonal,Pi.exp_def] at hi
  rw [h.2.2.1,← smul_mul_assoc,← mul_smul_comm,← diagonal_smul,hi]
  simp only [Complex.exp_eq_exp_ℂ,Pi.smul_apply,smul_eq_mul]

lemma ground_exp (h : Eigenbox H U E ψ) (z : ℂ) :
    NormedSpace.exp (z • H) *ᵥ ψ = ψ := by
  have hi := congrArg (fun x => Uᴴ *ᵥ x) h.2.2.2.2.1
  rw [h.2.2.1,← mulVec_mulVec,← mulVec_mulVec,mulVec_mulVec _ Uᴴ U,h.1,
    one_mulVec,diag_vec,mulVec_zero] at hi
  rw [spec_exp h,← mulVec_mulVec,← mulVec_mulVec,diag_vec]
  suffices (fun i => Complex.exp (z * E i)) * (Uᴴ *ᵥ ψ) = Uᴴ *ᵥ ψ by
    rw [this,mulVec_mulVec,h.2.1,one_mulVec]
  funext i
  have hh := congrFun hi i
  simp only [Pi.mul_apply,Pi.zero_apply,mul_eq_zero] at hh
  rcases hh with hh|hh <;> simp [hh]

lemma left_ground_exp (h : Eigenbox H U E ψ) (z : ℂ) :
    star ψ ᵥ* NormedSpace.exp (z • H) = star ψ := by
  have he := congrArg star (ground_exp h (star z))
  rw [star_mulVec, ← Matrix.exp_conjTranspose,conjTranspose_smul,h.hermitian,
    star_star] at he
  exact he

lemma expect_time (h : Eigenbox H U E ψ) (T : Matrix ι ι ℂ) (z : ℂ) :
    expect ψ (Tᴴ * (NormedSpace.exp (z • H) * T)) =
      ∑ i, (↑(‖amp U ψ T i‖^2) : ℂ) * Complex.exp (z * E i) := by
  rw [expect,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,
    ← star_mulVec, spec_exp h,← mulVec_mulVec,← mulVec_mulVec,diag_vec,dotProduct_mulVec]
  have he : star (T *ᵥ ψ) ᵥ* U = star (amp U ψ T) := by
    rw [amp,star_mulVec,star_mulVec,conjTranspose_conjTranspose,star_mulVec]
  rw [he,dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  change conj (amp U ψ T i) * (_ * amp U ψ T i) = _
  rw [Complex.sq_norm,← Complex.mul_conj]
  ring

lemma rotate (H T : Matrix ι ι ℂ) (t : ℝ) :
    evolve (Complex.I • H) T t =
      NormedSpace.exp ((↑t*Complex.I) • H) * T *
        NormedSpace.exp ((-(↑t*Complex.I)) • H) := by
  rw [evolve,smul_neg,← smul_assoc,Complex.real_smul,neg_smul]

def wave (E t : ℝ) := Complex.exp (↑t * Complex.I * E)

lemma signed_modes (h : Eigenbox H U E ψ) (T : Matrix ι ι ℂ) (t : ℝ) :
    expect ψ (bracket (Complex.I • Tᴴ) (evolve (Complex.I • H) T t)) =
      Complex.I * ((∑ i, (↑(‖amp U ψ T i‖^2) : ℂ)*wave (E i) t) -
        ∑ i, (↑(‖amp U ψ Tᴴ i‖^2) : ℂ)*wave (E i) (-t)) := by
  rw [bracket,rotate,smul_mul_assoc,mul_smul_comm,← smul_sub,expect,smul_mulVec,
    dotProduct_smul,smul_eq_mul,sub_mulVec,dotProduct_sub]
  congr 1
  have hx := expect_time h T (↑t * Complex.I)
  have hy := expect_time h Tᴴ (-(↑t * Complex.I))
  rw [expect,← mulVec_mulVec] at hx
  rw [expect,conjTranspose_conjTranspose,← mulVec_mulVec] at hy
  rw [← mulVec_mulVec,← mulVec_mulVec,ground_exp h,hx,← mulVec_mulVec,
    ← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,left_ground_exp h]
  simp only [wave,Complex.ofReal_neg,neg_mul,← mulVec_mulVec] at hy ⊢
  rw [hy]

end Pinch
