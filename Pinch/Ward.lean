module

public import Pinch.Lines

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Matrix
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H U : Matrix ι ι ℂ} {E : ι → ℝ} {ψ q : ι → ℂ} {p V ν : ℝ}

lemma diag_vec (d x : ι → ℂ) : diagonal d *ᵥ x = d*x := by
  ext i
  simp [mulVec,dotProduct,diagonal_apply]

lemma Eigenbox.hermitian (h : Eigenbox H U E ψ) : Hᴴ = H := by
  have hd : (diagonal (fun i => (E i : ℂ)))ᴴ = diagonal (fun i => (E i : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij,Ne.symm]
  rw [h.2.2.1,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    hd, mul_assoc]

lemma Eigenbox.left_ground (h : Eigenbox H U E ψ) : star ψ ᵥ* H = 0 := by
  have hh := congr_arg star h.2.2.2.2.1
  rwa [star_mulVec,h.hermitian,star_zero] at hh

lemma Eigenbox.transition_current (h : Eigenbox H U E ψ) (q : ι → ℂ) (k : ι) :
    (Uᴴ *ᵥ ((H * diagonal q - diagonal q * H) *ᵥ ψ)) k =
      (E k : ℂ) * transition U ψ q k := by
  have hg := h.2.2.2.2.1
  rw [sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,hg,mulVec_zero,sub_zero,diag_vec,
    h.2.2.1,← mulVec_mulVec,← mulVec_mulVec,mulVec_mulVec _ Uᴴ U,h.1,one_mulVec,diag_vec]
  rfl

lemma Eigenbox.flow_sq (h : Eigenbox H U E ψ) (q : ι → ℂ) (p : ℝ) (k : ι) :
    ‖flow H U ψ q p k‖^2 = (E k)^2 * ‖transition U ψ q k‖^2 / p^2 := by
  rw [flow,h.transition_current,norm_div,norm_mul,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,div_pow,mul_pow,
    sq_abs,sq_abs]

lemma Eigenbox.energy (h : Eigenbox H U E ψ) (q : ι → ℂ) :
    star (q*ψ) ⬝ᵥ H *ᵥ (q*ψ) = ↑(∑ k, ‖transition U ψ q k‖^2 * E k) := by
  rw [h.2.2.1,← mulVec_mulVec,← mulVec_mulVec,diag_vec,dotProduct_mulVec]
  have he : star (q*ψ) ᵥ* U = star (transition U ψ q) := by
    rw [transition,star_mulVec,conjTranspose_conjTranspose]
  rw [he,dotProduct,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  change conj (transition U ψ q i) * ((E i : ℂ) * transition U ψ q i) = _
  rw [Complex.ofReal_mul,Complex.sq_norm,← Complex.mul_conj]
  ring

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma transition_cancel (h : Eigenbox H U E ψ) (hp : p ≠ 0) (hn : 0 < ν) (q : ι → ℂ)
    (k : ι) :
    ‖transition U ψ q k‖^2 * E k / p^2 -
      ‖flow H U ψ q p k‖^2 * (E k/(ν^2+(E k)^2)) =
    ν^2 * (‖transition U ψ q k‖^2 * (E k/(ν^2+(E k)^2))) / p^2 := by
  rw [h.flow_sq]
  field_simp
  ring

theorem closed_ward (h : Eigenbox H U E ψ) (hp : p ≠ 0) (hn : 0 < ν) (hv : 0 < V)
    (q : ι → ℂ) :
    m1 (boxS U E V ψ q)/p^2 - chi (boxJ H U E V ψ q p) ν =
      ward (boxS U E V ψ q) p ν := by
  have he := h.2.2.2.1
  have hu (q : ι → ℂ) := Finset.sum_congr (s₁:=Finset.univ) rfl
    (fun k _ => transition_cancel h hp hn q k)
  simp only [Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum] at hu
  unfold ward m1 chi boxS boxJ
  rw [lines_eq (f:=fun e => e) he hv _ _ measurable_id rfl]
  simp_rw [lines_eq (f:=fun e => e/(ν^2+e^2)) he hv _ _ (by fun_prop) (by simp)]
  linear_combination (1/V) * hu q + (1/V) * hu (star q)

end Pinch
