module

public import Pinch.Pair

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Complex (I)
open scoped ComplexConjugate

variable {β A : Type*} [Fintype β] [CStarAlgebra A] {T ρ : A} {Q : β → A}
    {x p : ℝ} {u : β → ℝ}

lemma local_star (h : Supported T Q ρ x u p) (b : β) :
    star (localCurrent T (Q b)) = localCurrent T (Q b) := by
  rw [localCurrent,bracket,star_smul,star_sub,star_mul,star_mul,h.1,h.2.1,
    Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,neg_sub]

lemma phase_diff (x y : ℝ) :
    plane x p * plane y p - plane x p = (p:ℂ) * coef x y p := by
  by_cases hp : p = 0
  · simp [hp,plane_zero]
  have h : (p:ℂ) ≠ 0 := by exact_mod_cast hp
  rw [coef,vertex_div _ h]
  field_simp

lemma Supported.residual (h : Supported T Q ρ x u p) :
    Commute T (ρ - (p:ℂ) • ∑ b, coef x (u b) p • Q b) := by
  have he : (∑ b, (plane x p * plane (u b) p) • Q b) - plane x p • (∑ b, Q b) =
      (p:ℂ) • ∑ b, coef x (u b) p • Q b := by
    rw [Finset.smul_sum,← Finset.sum_sub_distrib,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul,phase_diff,mul_smul]
  rw [← he,sub_sub_eq_add_sub,add_sub_right_comm]
  exact h.2.2.2.2.2.add_right (h.2.2.2.2.1.smul_right _)

lemma bracket_linear (X : A) (a : β → ℂ) (Y : β → A) :
    bracket X (∑ b, a b • Y b) = ∑ b, a b • bracket X (Y b) := by
  simp only [bracket,Finset.mul_sum,Finset.sum_mul,smul_mul_assoc,mul_smul_comm,
    smul_sub,Finset.sum_sub_distrib]

lemma bracket_linear_left (X : A) (a : β → ℂ) (Y : β → A) :
    bracket (∑ b, a b • Y b) X = ∑ b, a b • bracket (Y b) X := by
  simp only [bracket,Finset.mul_sum,Finset.sum_mul,smul_mul_assoc,mul_smul_comm,
    smul_sub,Finset.sum_sub_distrib]

lemma Supported.current (h : Supported T Q ρ x u p) :
    I • bracket T ρ = (p:ℂ) • ∑ b, coef x (u b) p • localCurrent T (Q b) := by
  have he := h.residual.eq
  rw [mul_sub,sub_mul,sub_eq_sub_iff_sub_eq_sub,mul_smul_comm,smul_mul_assoc,
    ← smul_sub] at he
  change bracket T ρ = (p:ℂ) • bracket T _ at he
  rw [he,bracket_linear,smul_comm I]
  simp only [Finset.smul_sum,localCurrent,smul_comm I]

lemma Supported.residual_star (h : Supported T Q ρ x u p) (b : β) :
    Commute (star ρ - (p:ℂ) • ∑ c, conj (coef x (u c) p) • Q c) (localCurrent T (Q b)) := by
  have he := h.residual.star_star.symm
  simp only [star_sub,star_sum,star_smul,h.1,h.2.1,Complex.star_def,Complex.conj_ofReal] at he
  have he' := (h.2.2.2.1 b).sub_left (Commute.smul_left
    (Commute.sum_left Finset.univ (fun c => conj (coef x (u c) p) • Q c) (Q b)
      (fun c _ => (h.2.2.1 c b).smul_left _)) (p:ℂ))
  exact ((he.mul_right he').sub_right (he'.mul_right he)).smul_right I

lemma Supported.second (h : Supported T Q ρ x u p) (b : β) :
    bracket (star ρ) (localCurrent T (Q b)) =
      (p:ℂ) • ∑ c, conj (coef x (u c) p) • bracket (Q c) (localCurrent T (Q b)) := by
  have he := (h.residual_star b).eq
  rw [sub_mul,mul_sub,sub_eq_sub_iff_sub_eq_sub,smul_mul_assoc,mul_smul_comm,
    ← smul_sub] at he
  rwa [← bracket_linear_left]

lemma coef_pair (x y z p : ℝ) :
    coef x y p * conj (coef x z p) = vertex y p * vertex (-z) p := by
  have hh : plane x p * conj (plane x p) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,plane_unit]
    simp
  rw [coef,coef,map_mul,vertex_conj,mul_mul_mul_comm,hh,one_mul]

lemma Supported.double (h : Supported T Q ρ x u p) :
    bracket (star ρ) (bracket T ρ) = (p:ℂ)^2 •
      ∑ b, ∑ c, (-I * (vertex (u b) p * vertex (-u c) p)) •
        bracket (Q c) (localCurrent T (Q b)) := by
  have hi : (-I) * I = 1 := by rw [neg_mul,← sq,Complex.I_sq,neg_neg]
  have hb (Z X : A) (z : ℂ) : bracket X (z • Z) = z • bracket X Z := by
    rw [bracket,bracket,mul_smul_comm,smul_mul_assoc,smul_sub]
  have he : bracket T ρ = -I • ((p:ℂ) • ∑ b, coef x (u b) p • localCurrent T (Q b)) := by
    rw [← h.current,← mul_smul,hi,one_smul]
  rw [he,hb,hb,bracket_linear]
  simp only [h.second,Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [← mul_smul]
  congr 1
  rw [← coef_pair x]
  ring

end Pinch
