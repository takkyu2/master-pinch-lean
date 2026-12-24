module

public import Pinch.Defs

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {A : Type*} [CStarAlgebra A] {G X Y B P Q : A} {t : ℝ}

lemma unitary_t (h : star G = -G) (t : ℝ) : NormedSpace.exp (t • G) ∈ unitary A := by
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    (skewAdjoint.mem_iff.mpr (by simp [star_smul,h]))

lemma evolve_isometry (h : star G = -G) (B : A) (t : ℝ) :
    ‖evolve G B t‖ = ‖B‖ := by
  have hn : star (-G) = -(-G) := by rw [star_neg,h]
  exact (CStarRing.norm_mul_coe_unitary _ ⟨_,unitary_t hn t⟩).trans
    (CStarRing.norm_coe_unitary_mul ⟨_,unitary_t h t⟩ B)

lemma evolve_zero (G B : A) : evolve G B 0 = B := by
  simp [evolve]

lemma evolve_ode (G B : A) (t : ℝ) :
    HasDerivAt (evolve G B) (bracket G (evolve G B t)) t := by
  have h := ((hasDerivAt_exp_smul_const' G t).mul_const B).fun_mul
    (hasDerivAt_exp_smul_const (-G) t)
  convert h using 1
  · rfl
  unfold bracket evolve
  noncomm_ring

lemma moving_frame {f : ℝ → A}
    (hf : HasDerivAt f (bracket P (f t) + Y) t) :
    HasDerivAt (fun s => evolve (-P) (f s) s) (evolve (-P) Y t) t := by
  unfold evolve
  simp only [neg_neg]
  have h := ((hasDerivAt_exp_smul_const (-P) t).fun_mul hf).fun_mul
    (hasDerivAt_exp_smul_const' P t)
  convert h using 1
  unfold bracket
  noncomm_ring

lemma separate_far (h : X * P = P * X) (B : A) :
    bracket X (bracket (P+Q) B) =
      bracket P (bracket X B) + bracket X (bracket Q B) := by
  have hh : bracket X P = 0 := sub_eq_zero.mpr h
  calc
    _ = bracket P (bracket X B) + bracket X (bracket Q B) + bracket (bracket X P) B := by
      unfold bracket
      noncomm_ring
    _ = _ := by rw [hh]; simp [bracket]

/-- Moving-frame derivative removing the portion P of the generator that commutes with X before taking norms. -/
lemma local_ode (h : X * P = P * X) (he : P + Q = G) (B : A) (t : ℝ) :
    HasDerivAt (fun s => evolve (-P) (bracket X (evolve G B s)) s)
      (evolve (-P) (bracket X (bracket Q (evolve G B t))) t) t := by
  apply moving_frame
  rw [← separate_far h,he]
  exact ((evolve_ode G B t).const_mul X).sub ((evolve_ode G B t).mul_const X)

lemma bracket_norm (X B : A) : ‖bracket X B‖ ≤ 2 * ‖X‖ * ‖B‖ := by
  exact (norm_sub_le _ _).trans ((add_le_add (norm_mul_le X B) (norm_mul_le B X)).trans_eq
    (by ring))

lemma bracket_sum {ι : Type*} (X : ι → A) (N : Finset ι) (B : A) :
    bracket (∑ j ∈ N, X j) B = ∑ j ∈ N, bracket (X j) B := by
  simp [bracket,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]

end Pinch
