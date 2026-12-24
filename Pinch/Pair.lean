module

public import Pinch.State
public import Pinch.Vertex

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Complex (I)

variable {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
  {H : Matrix ι ι ℂ} {ψ : ι → ℂ} {V ν p : ℝ}

def signal (H : Matrix ι ι ℂ) (ψ : ι → ℂ) (A B : Matrix ι ι ℂ) (t : ℝ) : ℂ :=
  expect ψ (bracket (I • A) (evolve (I • H) B t))

lemma split_signal (H : Matrix ι ι ℂ) (ψ : ι → ℂ) (Y : γ → Matrix ι ι ℂ)
    (a b : γ → ℂ) (t : ℝ) :
    signal H ψ (∑ e, a e • Y e) (∑ f, b f • Y f) t =
      ∑ e, ∑ f, a e * b f * signal H ψ (Y e) (Y f) t := by
  have h (A : Matrix ι ι ℂ) : expect ψ A = expectation ψ A := rfl
  have he : evolve (I • H) (∑ f, b f • Y f) t =
      ∑ f, b f • evolve (I • H) (Y f) t := by
    simp only [evolve,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]
  have hr (T : Matrix ι ι ℂ) (Z : γ → Matrix ι ι ℂ) :
      bracket T (∑ j, Z j) = ∑ j, bracket T (Z j) := by
    simp [bracket,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
  rw [signal,he,Finset.smul_sum,bracket_sum,h,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hr,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [signal,h,smul_comm I (a i)]
  simp only [bracket,smul_mul_assoc,mul_smul_comm,map_sub,map_smul,smul_eq_mul]
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma fourier_adj {Y : γ → Matrix ι ι ℂ} (hY : ∀ e, (Y e)ᴴ = Y e)
    (x u : γ → ℝ) (p : ℝ) :
    (axisCurrent Y x u p)ᴴ = ∑ e, conj (coef (x e) (u e) p) • Y e := by
  simp only [axisCurrent,conjTranspose_sum,conjTranspose_smul,hY]
  rfl

def pairTime (H : Matrix ι ι ℂ) (ψ : ι → ℂ) (Y : γ → Matrix ι ι ℂ)
    (e : γ × γ) := signal H ψ (Y e.1) (Y e.2)

def pairCoef (l : γ × γ → ℝ) (u : γ → ℝ) (z : ℂ) (e : γ × γ) :=
  pairVertex (l e) (u e.1) (u e.2) z

lemma pair_expansion {Y : γ → Matrix ι ι ℂ} (hY : ∀ e, (Y e)ᴴ = Y e)
    {x : γ → ℝ} {l : γ × γ → ℝ} (u : γ → ℝ)
    (hl : ∀ e, plane (l e) p = conj (plane (x e.1) p) * plane (x e.2) p)
    (H : Matrix ι ι ℂ) (ψ : ι → ℂ) (t V : ℝ) :
    currentTime H ψ V (axisCurrent Y x u p) t =
      ∑ e, pairCoef l u p e * pairTime H ψ Y e t / ↑V := by
  let a := fun e => coef (x e) (u e) p
  rw [currentTime,fourier_adj hY]
  change (signal H ψ (∑ e, conj (a e) • Y e) (∑ e, a e • Y e) t +
    signal H ψ (∑ e, a e • Y e) (∑ e, conj (a e) • Y e) t) / _ = _
  rw [split_signal,split_signal,← Finset.sum_add_distrib,Finset.sum_div,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [pairCoef,pair_real (hl (e,f))]
  simp only [pairTime,a]
  ring

end Pinch
