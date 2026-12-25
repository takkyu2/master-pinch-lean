module

public import Pinch.Smooth

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Matrix
open scoped ComplexConjugate

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] {A H N U : Matrix ι ι ℂ}
  {ψ : ι → ℂ}

lemma spectral_form (U : Matrix ι ι ℂ) (e : ι → ℝ) (x : ι → ℂ) :
    energyQ (U * diagonal (fun i => (e i:ℂ)) * Uᴴ) x =
      ∑ i, ‖(Uᴴ *ᵥ x) i‖^2 * e i := by
  rw [energyQ,← mulVec_mulVec,← mulVec_mulVec,diag_vec,dotProduct_mulVec]
  have he : star x ᵥ* U = star (Uᴴ *ᵥ x) := by rw [star_mulVec,conjTranspose_conjTranspose]
  rw [he,dotProduct,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  let v := (Uᴴ *ᵥ x) i
  change (conj v * (↑(e i) * v)).re = ‖v‖^2 * e i
  rw [show conj v * (↑(e i) * v) = (v*conj v)*(e i:ℂ) by ring,Complex.mul_conj,
    ← Complex.ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

lemma spectral_rep (ha : A.IsHermitian) :
    A = (ha.eigenvectorUnitary.val * diagonal (fun i => (ha.eigenvalues i:ℂ)) *
      ha.eigenvectorUnitary.valᴴ) := by
  exact ha.spectral_theorem

lemma abs_form (ha : A.IsHermitian) (x : ι → ℂ) :
    |energyQ A x| ≤ energyQ (ha.cfc (fun u : ℝ => |u|)) x := by
  have he := congrArg (fun G => energyQ G x) (spectral_rep ha)

  rw [he,spectral_form,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
  change _ ≤ energyQ (ha.eigenvectorUnitary.val *
    diagonal (fun i => ((|ha.eigenvalues i| : ℝ):ℂ)) * ha.eigenvectorUnitary.valᴴ) x
  rw [spectral_form]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun i _ => by rw [abs_mul,abs_of_nonneg (sq_nonneg _)]

lemma abs_kernel (ha : A.IsHermitian) (x : ι → ℂ) :
    energyQ (ha.cfc (fun u : ℝ => |u|)) x = 0 ↔ A *ᵥ x = 0 := by
  let U := ha.eigenvectorUnitary.val
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have he := congrArg (fun G => G *ᵥ x) (spectral_rep ha)
  change A *ᵥ x = (U * diagonal (fun i => (ha.eigenvalues i:ℂ)) * Uᴴ) *ᵥ x at he
  rw [he,← mulVec_mulVec,← mulVec_mulVec,diag_vec,Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  change energyQ (U * diagonal (fun i => ((|ha.eigenvalues i| : ℝ):ℂ)) * Uᴴ) x = 0 ↔ _
  rw [spectral_form,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)]
  constructor
  · intro hh
    suffices (fun i => (ha.eigenvalues i:ℂ)) * (Uᴴ *ᵥ x) = 0 by rw [this,mulVec_zero]
    funext i
    have h := hh i (Finset.mem_univ _)
    simp only [mul_eq_zero,pow_eq_zero_iff (by norm_num : 2 ≠ 0),norm_eq_zero,abs_eq_zero] at h
    rcases h with h|h <;> simp [h]
  · intro hh i _
    have h := congrArg (fun y => Uᴴ *ᵥ y) hh

    rw [mulVec_mulVec,hu,one_mulVec,mulVec_zero] at h
    have hi := congrFun h i
    simp only [Pi.mul_apply,Pi.zero_apply,mul_eq_zero,Complex.ofReal_eq_zero] at hi
    rcases hi with hi|hi <;> simp [hi]

omit [DecidableEq ι] in
lemma energy_sum [Fintype α] (A : α → Matrix ι ι ℂ) (x : ι → ℂ) :
    energyQ (∑ j, A j) x = ∑ j, energyQ (A j) x := by
  simp only [energyQ,sum_mulVec,dotProduct_sum,Complex.re_sum]

omit [DecidableEq ι] in
lemma energy_smul (t : ℝ) (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    energyQ (t • A) x = t * energyQ A x := by
  rw [energyQ,smul_mulVec,dotProduct_smul,Complex.smul_re,smul_eq_mul]
  rfl

omit [DecidableEq ι] in
lemma energy_sub (A B : Matrix ι ι ℂ) (x : ι → ℂ) :
    energyQ (A-B) x = energyQ A x - energyQ B x := by
  rw [energyQ,sub_mulVec,dotProduct_sub,Complex.sub_re]
  rfl

variable [Fintype α]

/-- Sum of the functional-calculus absolute values |A_j| of a family of Hermitian matrices. -/
def penalty (A : α → Matrix ι ι ℂ) (ha : ∀ j, (A j).IsHermitian) :=
  ∑ j, (ha j).cfc (fun x : ℝ => |x|)

lemma penalty_le (A : α → Matrix ι ι ℂ) (ha : ∀ j, (A j).IsHermitian) (x : ι → ℂ) :
    |energyQ (∑ j, A j) x| ≤ energyQ (penalty A ha) x := by
  rw [energy_sum,penalty,energy_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => abs_form (ha j) x)

lemma penalty_kernel (A : α → Matrix ι ι ℂ) (ha : ∀ j, (A j).IsHermitian) (x : ι → ℂ) :
    energyQ (penalty A ha) x = 0 ↔ ∀ j, A j *ᵥ x = 0 := by
  rw [penalty,energy_sum,Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => (abs_nonneg _).trans (abs_form (ha j) x))]
  simp [abs_kernel]

theorem plateau (A : α → Matrix ι ι ℂ) (ha : ∀ j, (A j).IsHermitian)
    (hs : ∑ j, A j = N) (hg : ∀ x, 0 ≤ energyQ H x) (hψ : H *ᵥ ψ = 0)
    (h0 : ∀ j, A j *ᵥ ψ = 0) {ε t : ℝ} (ht : |t| < ε) :
    let L := H + ε • penalty A ha - t • N
    energyQ L ψ = 0 ∧
    (∀ x, energyQ H x + (ε-|t|)*|energyQ N x| ≤ energyQ L x) ∧
    ∀ x, energyQ L x = 0 → N *ᵥ x = 0 := by
  intro L
  have hle (x : ι → ℂ) : |energyQ N x| ≤ energyQ (penalty A ha) x := by
    rw [← hs]
    exact penalty_le A ha x
  have lower (x : ι → ℂ) :
      energyQ H x + (ε-|t|)*energyQ (penalty A ha) x ≤ energyQ L x := by
    unfold L
    rw [energy_sub,energy_add,energy_smul,energy_smul]
    have h := (le_abs_self (t*energyQ N x)).trans_eq (abs_mul _ _)
    linarith [mul_le_mul_of_nonneg_left (hle x) (abs_nonneg t)]
  have kill (x : ι → ℂ) (h : ∀ j, A j *ᵥ x = 0) : N *ᵥ x = 0 := by
    rw [← hs,sum_mulVec]
    exact Finset.sum_eq_zero fun j _ => h j
  refine ⟨?_,fun x => le_trans ?_ (lower x),?_⟩
  · unfold L
    rw [energy_sub,energy_add,energy_smul,energy_smul,(penalty_kernel A ha ψ).mpr h0]
    simp [energyQ,hψ,kill ψ h0]
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hle x) (sub_nonneg.mpr ht.le))
  · intro x hx
    apply kill
    rw [← penalty_kernel A ha x]
    have h := (abs_nonneg _).trans (hle x)
    by_contra hn
    have := mul_pos (sub_pos.mpr ht) (lt_of_le_of_ne h (Ne.symm hn))
    linarith [lower x,hg x]

end Pinch
