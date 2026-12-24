module

public import Pinch.Penalty

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Matrix
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A U : Matrix ι ι ℂ} {x : ι → ℂ}

omit [DecidableEq ι] in
lemma mass_inner (x : ι → ℂ) : star x ⬝ᵥ x = (sqMass x : ℂ) := by
  simp only [sqMass,dotProduct,Complex.ofReal_sum,Pi.star_apply,Complex.star_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm,← Complex.mul_conj,mul_comm]

lemma unitary_mass (h : Uᴴ*U = 1) (x : ι → ℂ) : sqMass (U *ᵥ x) = sqMass x := by
  apply Complex.ofReal_injective
  rw [← mass_inner,← mass_inner,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,h,one_mulVec]

lemma ground_energy [Nonempty ι] (ha : A.IsHermitian) :
    (∀ x, bottomEnergy A * sqMass x ≤ energyQ A x) ∧
    ∃ x, sqMass x = 1 ∧ A *ᵥ x = (bottomEnergy A:ℂ) • x := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ ha.eigenvalues Finset.univ_nonempty
  let U := ha.eigenvectorUnitary.val
  have h₁ : Uᴴ*U = 1 := Unitary.coe_star_mul_self _
  have h₂ : U*Uᴴ = 1 := Unitary.coe_mul_star_self _
  let e := ha.eigenvalues i
  have hl (x : ι → ℂ) : e*sqMass x ≤ energyQ A x := by
    have hu : sqMass (Uᴴ *ᵥ x) = sqMass x :=
      unitary_mass (by rw [conjTranspose_conjTranspose]; exact h₂) x
    rw [← hu, spectral_rep ha,spectral_form,sqMass,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) (sq_nonneg _)
  let u : ι → ℂ := Pi.single i (1:ℂ)
  let x := U *ᵥ u
  have hx : sqMass x = 1 := by
    unfold x
    rw [unitary_mass h₁,sqMass]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [u,hj]) (by simp)]
    simp [u]
  have he : A *ᵥ x = (e:ℂ) • x := by
    have hv : (fun j => (ha.eigenvalues j:ℂ)) * u = (e:ℂ) • u := by
      ext j
      by_cases hj : j = i <;> simp [hj,u,e]
    have hq : A = U * diagonal (fun j => (ha.eigenvalues j:ℂ)) * Uᴴ := spectral_rep ha
    rw [hq,← mulVec_mulVec,← mulVec_mulVec]
    change U *ᵥ (diagonal _ *ᵥ (Uᴴ *ᵥ (U *ᵥ u))) = _
    have hr : Uᴴ *ᵥ (U *ᵥ u) = u := by rw [mulVec_mulVec,h₁,one_mulVec]
    rw [hr,diag_vec,hv,mulVec_smul]
  have hmin : IsLeast {y : ℝ | ∃ z, sqMass z = 1 ∧ energyQ A z = y} e := by
    refine ⟨⟨x,hx,?_⟩,?_⟩
    · rw [energyQ,he,dotProduct_smul,mass_inner,hx]
      simp
    · rintro y ⟨z,hz,rfl⟩
      simpa [hz] using hl z
  have hm : bottomEnergy A = e := hmin.csInf_eq
  rw [hm]
  exact ⟨hl,x,hx,he⟩

omit [DecidableEq ι] in
lemma normalize_eigen {e : ℝ} (hx : x ≠ 0) (hh : A *ᵥ x = (e:ℂ) • x) :
    ∃ y, sqMass y = 1 ∧ energyQ A y = e := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  have hm : 0 < sqMass x := Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i,Finset.mem_univ _,by
    exact sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  let t := (√(sqMass x))⁻¹
  let y := (t:ℂ) • x
  have hy : sqMass y = 1 := by
    unfold y sqMass
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      mul_pow,sq_abs,← Finset.mul_sum]
    change t^2*sqMass x = 1
    rw [show t^2 = (sqMass x)⁻¹ by unfold t; rw [inv_pow,sq_sqrt hm.le],inv_mul_cancel₀ hm.ne']
  have he : A *ᵥ y = (e:ℂ) • y := by
    rw [show y = (t:ℂ) • x from rfl,mulVec_smul,hh,smul_comm]
  refine ⟨y,hy,?_⟩
  rw [energyQ,he,dotProduct_smul,mass_inner,hy]
  simp

end Pinch
