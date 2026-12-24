module

public import Pinch.Lehmann

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Complex (I)

def wavePair (ν E t : ℝ) : ℂ :=
  ↑(exp (-(ν*t))) * (I * (wave E t - wave E (-t)))

lemma wave_pair (ν E t : ℝ) :
    wavePair ν E t = I * (Complex.exp ((-↑ν + I*↑E) * ↑t) -
      Complex.exp ((-↑ν - I*↑E) * ↑t)) := by
  rw [wavePair,wave,wave,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_mul,
    Complex.ofReal_neg,add_mul,sub_mul,sub_eq_add_neg (-(ν:ℂ) * (t:ℂ)),
    Complex.exp_add,Complex.exp_add]
  ring_nf

lemma pair_laplace {ν : ℝ} (hn : 0 < ν) (E : ℝ) :
    IntegrableOn (wavePair ν E) (Ioi 0) volume ∧
    (∫ t in Ioi (0:ℝ), wavePair ν E t) = -(↑(2*(E/(ν^2+E^2)) : ℝ) : ℂ) := by
  let a : ℂ := -↑ν + I*↑E
  let b : ℂ := -↑ν - I*↑E
  have ha : a.re < 0 := by simp [a,hn]
  have hb : b.re < 0 := by simp [b,hn]
  have hi := integrableOn_exp_mul_complex_Ioi ha 0
  have hj := integrableOn_exp_mul_complex_Ioi hb 0
  rw [show wavePair ν E = (fun t : ℝ => I *
      (Complex.exp (a*↑t)-Complex.exp (b*↑t))) from funext (wave_pair ν E)]
  refine ⟨(hi.sub hj).const_mul I,?_⟩
  rw [integral_const_mul,integral_sub hi hj,integral_exp_mul_complex_Ioi ha,
    integral_exp_mul_complex_Ioi hb,Complex.ofReal_zero,mul_zero,mul_zero,Complex.exp_zero]
  have ha' : a ≠ 0 := fun h => (by simp [h] at ha)
  have hb' : b ≠ 0 := fun h => (by simp [h] at hb)
  have hd : a*b = ↑(ν^2+E^2:ℝ) := by
    unfold a b
    push_cast
    linear_combination -(E:ℂ)^2 * Complex.I_sq
  rw [Complex.ofReal_mul,Complex.ofReal_div,← hd]
  push_cast
  field_simp
  unfold a b
  linear_combination (2:ℂ)*(E:ℂ) * Complex.I_sq

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H U : Matrix ι ι ℂ}
  {E : ι → ℝ} {ψ : ι → ℂ} {ν V : ℝ}

def pairWeight (U : Matrix ι ι ℂ) (ψ : ι → ℂ) (V : ℝ) (T : Matrix ι ι ℂ) (i : ι) : ℝ :=
  (‖amp U ψ T i‖^2+‖amp U ψ Tᴴ i‖^2)/(2*V)

lemma paired_time (h : Eigenbox H U E ψ) (T : Matrix ι ι ℂ) (ν t V : ℝ) :
    (↑(exp (-(ν*t))) : ℂ) * currentTime H ψ V T t =
      ∑ i, (pairWeight U ψ V T i : ℂ) * wavePair ν (E i) t := by
  rw [currentTime,signed_modes h T]
  have hy := signed_modes h Tᴴ t
  rw [conjTranspose_conjTranspose] at hy
  rw [hy]
  simp only [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold pairWeight wavePair
  push_cast
  ring

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

theorem laplace_kubo (h : Eigenbox H U E ψ) (T : Matrix ι ι ℂ) (hn : 0 < ν) (hv : 0 < V) :
    IntegrableOn (fun t => (↑(exp (-(ν*t))) : ℂ) * currentTime H ψ V T t) (Ioi 0) volume ∧
    retarded (currentTime H ψ V T) ν =
      -(↑(chi (lines E V (amp U ψ T) (amp U ψ Tᴴ)) ν) : ℂ) := by
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (fun t => (pairWeight U ψ V T i : ℂ)*wavePair ν (E i) t)
        (volume.restrict (Ioi 0)) :=
    (pair_laplace hn _).1.const_mul _
  unfold retarded chi
  simp_rw [paired_time h T]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,lines_eq (f:=fun e => e/(ν^2+e^2)) h.2.2.2.1 hv _ _
    (by fun_prop) (by simp)]
  simp_rw [integral_const_mul,(pair_laplace hn _).2]
  rw [← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,Complex.ofReal_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold pairWeight
  push_cast
  ring

end Pinch
