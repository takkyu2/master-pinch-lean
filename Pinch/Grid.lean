module

public import Pinch.Planar

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Matrix Metric
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Complex (I)

variable {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    {H : Matrix ι ι ℂ} {ψ : ι → ℂ} {Y : γ → Matrix ι ι ℂ}
    {l : γ × γ → ℝ} {u : γ → ℝ} {r : γ × γ → ℕ} {a C v V ν p : ℝ}


def continuation (H : Matrix ι ι ℂ) (ψ : ι → ℂ) (Y : γ → Matrix ι ι ℂ)
    (l : γ × γ → ℝ) (u : γ → ℝ) (V ν : ℝ) (z : ℂ) :=
  ∑ e, pairCoef l u z e * retarded (pairTime H ψ Y e) ν / ↑V

lemma torus_response (hn : sqMass ψ = 1) (hg : Planar u l r V C)
    (h : PairLocal H Y r a C v) (hY : ∀ e, (Y e)ᴴ = Y e)
    (hC : 0 < C) (hν : 0 < ν) (hv : ν ≤ 2*v) {x : γ → ℝ}
    (hl : ∀ e, plane (l e) p = conj (plane (x e.1) p) * plane (x e.2) p) :
    continuation H ψ Y l u V ν p =
      retarded (currentTime H ψ V (axisCurrent Y x u p)) ν := by
  have hi (e : γ × γ) (_ : e ∈ Finset.univ) :
      IntegrableOn (fun t => pairCoef l u p e * ((↑(exp (-(ν*t))) : ℂ) *
        pairTime H ψ Y e t) / ↑V) (Ioi 0) volume :=
    ((((pair_channel hn hg h e).time hC hν hv).1.const_mul _).div_const _)
  rw [retarded]
  simp_rw [pair_expansion hY u hl,Finset.mul_sum]
  have ht (t : ℝ) (e : γ × γ) :
      (↑(exp (-(ν*t))) : ℂ) * (pairCoef l u p e * pairTime H ψ Y e t / ↑V) =
        pairCoef l u p e * ((↑(exp (-(ν*t))) : ℂ) * pairTime H ψ Y e t) / ↑V := by ring
  simp_rw [ht]
  rw [integral_finsetSum _ hi,continuation]
  simp_rw [integral_div,integral_const_mul,retarded]

lemma continuation_diff (H : Matrix ι ι ℂ) (ψ : ι → ℂ) (Y : γ → Matrix ι ι ℂ)
    (l : γ × γ → ℝ) (u : γ → ℝ) (V ν : ℝ) :
    Differentiable ℂ (continuation H ψ Y l u V ν) :=
  Differentiable.fun_sum fun _ _ => ((pair_diff _ _ _).mul_const _).div_const _

lemma continuation_est (hn : sqMass ψ = 1) (hg : Planar u l r V C)
    (h : PairLocal H Y r a C v) (hC : 0 < C) (hV : 0 < V) (ha : 0 < a)
    (hν : 0 < ν) (hv : ν ≤ 2*v) (h₁ : 2*a*ν ≤ 1)
    (z : ℂ) (hz : ‖z‖ < 2*a*ν) :
    ‖continuation H ψ Y l u V ν z‖ ≤ (2*C^3/a^2)/ν^3 := by
  have hb (e) := (pair_channel hn hg h e).decay hC hν hv (hz.trans_le h₁) hz.le
  unfold continuation
  rw [← Finset.sum_div,norm_div,Complex.norm_real,Real.norm_of_nonneg hV.le,
    div_le_iff₀ hV]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun e _ => hb e).trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hg.count hC hV (by positivity) h₁)
    (by positivity : 0 ≤ 2*C^2/ν)).trans_eq ?_
  field_simp
  norm_num

end Pinch
