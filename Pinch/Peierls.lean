module

public import Pinch.Contact

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Complex (I)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H U Y : Matrix ι ι ℂ} {q ψ : ι → ℂ}
    {p V ν : ℝ} {E : ι → ℝ}

lemma current_amp (hp : p ≠ 0)
    (he : I • bracket H (diagonal q) = (p:ℂ) • Y) (U : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    amp U ψ Y = flow H U ψ q p := by
  have hf := congrArg (fun T => Uᴴ *ᵥ (T *ᵥ ψ)) he
  simp only [smul_mulVec,mulVec_smul] at hf
  funext i
  rw [flow,eq_div_iff (by exact_mod_cast hp : (p:ℂ) ≠ 0),mul_comm]
  exact congrFun hf.symm i

lemma adj_current (h : Hᴴ = H) (he : I • bracket H (diagonal q) = (p:ℂ) • Y) :
    I • bracket H (diagonal (star q)) = (p:ℂ) • Yᴴ := by
  have ha := congrArg star he
  rw [star_smul,bracket,star_sub,star_mul,star_mul,diag_star,
    star_eq_conjTranspose H,h,Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,neg_sub,
    star_smul,Complex.star_def,Complex.conj_ofReal] at ha
  exact ha

variable {α β : Type*} [Fintype α] [Fintype β]
    {T : α → Matrix ι ι ℂ} {Q : α → β → Matrix ι ι ℂ}
    {x : α → ℝ} {u : α × β → ℝ}
    [MeasurableSpace ι] [MeasurableSingletonClass ι]

lemma contact_ward (h : Eigenbox (∑ a, T a) U E ψ) (hv : 0 < V) (hp : p ≠ 0)
    (hc : ∀ a, Supported (T a) (Q a) (diagonal q) (x a) (fun b => u (a,b)) p) :
    contact T Q u ψ V p = ↑(m1 (boxS U E V ψ q) / p^2) := by
  have hh := contact_exact hc ψ V
  rw [expect,fsum_identity h hv q,Complex.ofReal_mul,mul_div_cancel_left₀ _
    (by exact_mod_cast hv.ne' : (V:ℂ) ≠ 0)] at hh
  rw [Complex.ofReal_div,Complex.ofReal_pow,eq_div_iff (by exact_mod_cast pow_ne_zero 2 hp :
    (p:ℂ)^2 ≠ 0),mul_comm]
  exact hh.symm

theorem peierls_ward (h : Eigenbox (∑ a, T a) U E ψ) (hv : 0 < V) (hp : p ≠ 0)
    (hc : ∀ a, Supported (T a) (Q a) (diagonal q) (x a) (fun b => u (a,b)) p)
    (hn : 0 < ν) :
    let Z := axisCurrent (bonds T Q) (fun e => x e.1) u p
    contact T Q u ψ V p + retarded (currentTime (∑ a, T a) ψ V Z) ν =
      ↑(ward (boxS U E V ψ q) p ν) := by
  intro Z
  have he := bond_exact hc
  rw [contact_ward h hv hp hc,(laplace_kubo h Z hn hv).2,
    current_amp hp he,current_amp hp (adj_current h.hermitian he),
    ← sub_eq_add_neg,← Complex.ofReal_sub,← closed_ward h hp hn hv q]
  rfl

end Pinch
