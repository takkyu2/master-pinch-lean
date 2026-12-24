module

public import Pinch.Penalty

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Matrix
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H A B U : Matrix ι ι ℂ} {ψ : ι → ℂ} {E : ι → ℝ} {p ν : ℝ}

/-- A nonnegative quadratic form gives a genuine spectral resolution.
The normalized eigenvector need not be a preferred basis vector. -/
lemma make_eigenbox (hh : H.IsHermitian) (hg : ∀ x, 0 ≤ energyQ H x)
    (hψ : H *ᵥ ψ = 0) (hn : sqMass ψ = 1) :
    ∃ U E, Eigenbox H U E ψ := by
  let U := hh.eigenvectorUnitary.val
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  refine ⟨U,hh.eigenvalues,hU,Unitary.coe_mul_star_self _,spectral_rep hh,?_,hψ,hn⟩
  intro i
  let x := fun j => if j = i then (1:ℂ) else 0
  have h := hg (U *ᵥ x)
  have he := congrArg (fun G => energyQ G (U *ᵥ x)) (spectral_rep hh)
  rw [he,spectral_form] at h
  change 0 ≤ ∑ j, ‖(Uᴴ *ᵥ (U *ᵥ x)) j‖^2 * hh.eigenvalues j at h
  rw [mulVec_mulVec,hU,one_mulVec] at h
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [x,hj]) (by simp)] at h
  simpa [x] using h

lemma scalar_in_basis (h : Eigenbox H U E ψ) (ha : A.IsHermitian) (B : Matrix ι ι ℂ) :
    star ψ ⬝ᵥ ((A*B) *ᵥ ψ) =
      ∑ i, conj ((Uᴴ *ᵥ (A *ᵥ ψ)) i) * (Uᴴ *ᵥ (B *ᵥ ψ)) i := by
  change _ = star (Uᴴ *ᵥ (A *ᵥ ψ)) ⬝ᵥ (Uᴴ *ᵥ (B *ᵥ ψ))
  rw [star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec,mulVec_mulVec,
    h.2.1,one_mulVec,star_mulVec,ha.eq,← dotProduct_mulVec,mulVec_mulVec]

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

lemma matrix_comm (h : Eigenbox H U E ψ) (ha : A.IsHermitian) (hb : B.IsHermitian) :
    star ψ ⬝ᵥ ((A*B-B*A) *ᵥ ψ) =
      Complex.I * ↑(comm Measure.count (Uᴴ *ᵥ (A *ᵥ ψ)) (Uᴴ *ᵥ (B *ᵥ ψ))) := by
  rw [sub_mulVec,dotProduct_sub,scalar_in_basis h ha B,scalar_in_basis h hb A,
    comm,integral_count,Complex.ofReal_mul,Complex.ofReal_sum,
    ← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Complex.ext <;> simp <;> ring

lemma matrix_overlap (h : Eigenbox H U E ψ) (ha : A.IsHermitian)
    (hb : B.IsHermitian) (hp : p ≠ 0) (hn : 0 < ν) :
    let a := Uᴴ *ᵥ (A *ᵥ ψ)
    let b := Uᴴ *ᵥ (B *ᵥ ψ)
    let s := spectrum Measure.count E a
    let t := spectrum Measure.count E b
    let z := comm (Measure.count.restrict {i | E i = 0}) a b
    ‖star ψ ⬝ᵥ ((A*B-B*A) *ᵥ ψ) - Complex.I * ↑z‖^2 ≤
      p^2 * ward s p ν * (staticX t + m1 t / ν^2) := by
  intro a b s t z
  rw [matrix_comm h ha hb,← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_I,
    one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  unfold z
  rw [comm_sub_elastic (measurable_of_countable E) h.2.2.2.1 Integrable.of_finite]
  exact probe_estimate (measurable_of_countable E) (measurable_of_countable a)
    (measurable_of_countable b) (finite_modes _ _).1 (finite_modes _ _).1
    (finite_modes _ _).2 hp hn

end Pinch
