module

public import Pinch.Commutator

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open scoped Matrix

/-- Only moves changing the smoothed charge count toward the row sum. -/
def SmoothBox {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ) (N : ι → ℝ) (R ε B : ℝ) :=
  ∃ Q : ι → ℝ, (∀ i, |Q i-N i| ≤ ε*R^2) ∧
    (∀ i j, H i j ≠ 0 → R*|Q i-Q j| ≤ B) ∧
    (∀ i, ∑ j, (if Q i = Q j then 0 else ‖H i j‖) ≤ B*R^2)

open Matrix
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] {H : Matrix ι ι ℂ} {Q N : ι → ℝ} {ψ : ι → ℂ}
    {t R B b ε h δ n : ℝ}

lemma sqMass_nn (ψ : ι → ℂ) : 0 ≤ sqMass ψ := by unfold sqMass; positivity

lemma row_bound {w : ι → ι → ℝ} (hw : ∀ i j, ‖H i j‖ ≤ w i j)
    (hs : ∀ i j, w i j = w j i) (hr : ∀ i, ∑ j, w i j ≤ B) (ψ : ι → ℂ) :
    |energyQ H ψ| ≤ B * sqMass ψ := by
  refine ((Complex.abs_re_le_norm _).trans (form_abs H ψ)).trans ?_
  have ha : ∑ i, ∑ j, w i j * ‖ψ i‖^2 ≤ B*sqMass ψ := by
    rw [sqMass, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
  have hb : ∑ i, ∑ j, w i j * ‖ψ j‖^2 ≤ B*sqMass ψ := by
    rw [Finset.sum_comm]
    simpa only [hs] using ha
  rw [show B*sqMass ψ = (B*sqMass ψ+B*sqMass ψ)/2 by ring]
  refine le_trans ?_ (div_le_div_of_nonneg_right (add_le_add ha hb) (by norm_num : (0:ℝ) ≤ 2))
  simp only [← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine (mul_le_mul_of_nonneg_right (hw i j) (by positivity : 0 ≤ ‖ψ i‖*‖ψ j‖)).trans ?_
  linarith [mul_nonneg ((norm_nonneg _).trans (hw i j)) (sq_nonneg (‖ψ i‖-‖ψ j‖))]

def tilt (Q : ι → ℝ) (t b : ℝ) (ψ : ι → ℂ) (i : ι) :=
  (↑(exp (-(b*(Q i - t)))) : ℂ) * ψ i

def remnant (H : Matrix ι ι ℂ) (Q : ι → ℝ) (b : ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => H i j * (1 - ↑(exp (-(b*(Q i-Q j)))))

lemma tilted_eq (hg : H *ᵥ ψ = 0) (Q : ι → ℝ) (t b : ℝ) :
    H *ᵥ tilt Q t b ψ = remnant H Q b *ᵥ tilt Q t b ψ := by
  rw [← sub_eq_zero,← sub_mulVec]
  funext i
  have he : ∀ j, (H - remnant H Q b) i j * tilt Q t b ψ j =
      ↑(exp (-(b*(Q i-t)))) * (H i j*ψ j) := by
    intro j
    simp only [remnant,Matrix.sub_apply,Matrix.of_apply,tilt]
    rw [show H i j - H i j * (1 - (↑(exp (-(b*(Q i-Q j)))) : ℂ)) =
        H i j * ↑(exp (-(b*(Q i-Q j)))) by ring]
    rw [show -(b*(Q i-t)) = -(b*(Q i-Q j)) + -(b*(Q j-t)) by ring,
      exp_add, Complex.ofReal_mul]
    ring
  change ∑ j, (H - remnant H Q b) i j * tilt Q t b ψ j = 0
  simp_rw [he,← Finset.mul_sum]
  change _ * (H *ᵥ ψ) i = 0
  simp [hg]

omit [Fintype ι] in
lemma tilt_size (Q : ι → ℝ) (t b : ℝ) (ψ : ι → ℂ) (i : ι) :
    ‖tilt Q t b ψ i‖^2 = exp (-(2*b*(Q i - t))) * ‖ψ i‖^2 := by
  rw [tilt,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,mul_pow,
    sq,← exp_add]
  congr 2
  ring

lemma small_exponent (hB : 0 < B) (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ x : ℝ, |x| ≤ b*B → |1-exp x| ≤ ε/B := by
  obtain ⟨d,hd,hh⟩ := Metric.continuousAt_iff.mp
    (continuous_exp.continuousAt (x:=(0:ℝ))) (ε/B) (by positivity)
  refine ⟨d/2/B,by positivity,fun x hx => ?_⟩
  rw [div_mul_cancel₀ _ hB.ne'] at hx
  have h := hh (x:=x) (by rw [Real.dist_eq,sub_zero]; linarith)
  rw [Real.dist_eq,exp_zero,abs_sub_comm] at h
  exact h.le

omit [Fintype ι] in
lemma hermitian_norm (hs : Hᴴ = H) (i j : ι) : ‖H i j‖ = ‖H j i‖ :=
  (congrArg (fun M : Matrix ι ι ℂ => ‖M i j‖) hs.symm).trans
    (by rw [conjTranspose_apply,norm_star])

lemma tilt_energy (hs : Hᴴ = H) (hg : H *ᵥ ψ = 0) (hB : 0 < B) (he : 0 < ε)
    (hr : 0 < R) (hb : 0 < b)
    (hm : ∀ x : ℝ, |x| ≤ b*B → |1-exp x| ≤ ε/B)
    (hd : ∀ i j, H i j ≠ 0 → R*|Q i-Q j| ≤ B)
    (hw : ∀ i, ∑ j, (if Q i = Q j then 0 else ‖H i j‖) ≤ B*R^2) (t : ℝ) :
    energyQ H (tilt Q t (b*R) ψ) ≤ ε*R^2 * sqMass (tilt Q t (b*R) ψ) := by
  let w := fun i j => ε/B * (if Q i = Q j then 0 else ‖H i j‖)
  have hw' (i j) : ‖remnant H Q (b*R) i j‖ ≤ w i j := by
    simp only [remnant,Matrix.of_apply,norm_mul,w]
    by_cases hq : Q i = Q j
    · simp [hq]
    by_cases hij : H i j = 0
    · simp [hij]
    rw [ite_eq_right hq,mul_comm (ε/B),← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (hm _ ?_) (norm_nonneg _)
    rw [abs_neg,abs_mul,abs_of_pos (mul_pos hb hr),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hd i j hij) hb.le
  have hw₁ (i j) : w i j = w j i := by simp only [w,hermitian_norm hs i j,eq_comm (a:=Q i)]
  have hw₂ (i) : (∑ j, w i j) ≤ ε*R^2 := by
    unfold w
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hw i) (by positivity : 0 ≤ ε/B)).trans_eq (by field_simp)
  unfold energyQ
  rw [tilted_eq hg]
  exact (le_abs_self _).trans (row_bound hw' hw₁ hw₂ _)

end Pinch
