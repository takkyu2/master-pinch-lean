module

public import Pinch.Channels

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Matrix ProbabilityTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Complex (I)

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {U Z : Matrix ι ι ℂ} {ψ : ι → ℂ} {E : ι → ℝ} {Δ V : ℝ}
    {B : α → Matrix ι ι ℂ} {d : α → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {X : ℕ → Ω → ℝ}

/-- In a degenerate zero sector there could be a negative quadratic term.
Arbitrarily long positive pulses rule it out at each finite volume. -/
lemma no_elastic_line (h : Eigenbox (∑ e, B e) U E ψ) (hj : (jumpJ B d)ᴴ = jumpJ B d)
    (hd : 0 < Δ) (hs : stationary ρ X)
    (hp : ∀ n : ℕ, ∀ᶠ θ in 𝓝 (0:ℝ), ctest ρ (X n-X 0) θ =
      (expect ψ (NormedSpace.exp (((n:ℝ)*Δ) • (-tiltedH B d θ)))).re)
    (i : ι) (hi : E i = 0) : ‖amp U ψ (jumpJ B d) i‖^2 = 0 := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)*Δ) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hd
  refine le_antisymm (ge_of_tendsto (ht.const_div_atTop (jumpK B d ψ)) ?_) (sq_nonneg _)
  filter_upwards [ht.eventually (eventually_gt_atTop (0:ℝ))] with n hn
  have hv := variance_nonneg (X n-X 0) ρ
  rw [jump_formula h hj hn.le ((hs.1 n).sub (hs.1 0)) (hp n)] at hv
  apply (le_div_iff₀ hn).mpr
  apply le_of_mul_le_mul_left _ hn
  calc
    _ = 2 * (‖amp U ψ (jumpJ B d) i‖^2 * window (n*Δ) (E i)) := by
      rw [hi,window_zero]; ring
    _ ≤ _ := le_trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f:=fun j => ‖amp U ψ (jumpJ B d) j‖^2 * window (n*Δ) (E j))
        (fun j _ => mul_nonneg (sq_nonneg _) (window_bounds hn.le _).1)
        (Finset.mem_univ i)) (by norm_num)) (sub_nonneg.mp hv)

omit [DecidableEq ι] in
lemma amp_no_phase (U : Matrix ι ι ℂ) (ψ : ι → ℂ) (Z : Matrix ι ι ℂ) (i : ι) :
    ‖amp U ψ (I • Z) i‖ = ‖amp U ψ Z i‖ := by
  simp [amp,Matrix.smul_mulVec,Matrix.mulVec_smul]

omit [DecidableEq ι] in
lemma mode_eq [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (he : ∀ i, 0 ≤ E i) (hv : 0 < V)
    (hj : (jumpJ B d)ᴴ = jumpJ B d) (hz : jumpJ B d = I • Z)
    (hn : ∀ i, E i = 0 → ‖amp U ψ (jumpJ B d) i‖^2 = 0)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ e, f e ∂lines E V (amp U ψ Z) (amp U ψ Zᴴ)) =
      (∑ i, ‖amp U ψ (jumpJ B d) i‖^2 * f (E i))/V := by
  let g := fun e : ℝ => if e = 0 then (0:ℝ) else f e
  have hg : Measurable g := by unfold g; exact Measurable.ite (measurableSet_singleton _) measurable_const hf
  have heq : ∀ᵐ e ∂lines E V (amp U ψ Z) (amp U ψ Zᴴ), f e = g e :=
    (lines_regular E V (amp U ψ Z) (amp U ψ Zᴴ)).1.1.mono fun e h => by simp [g,h.ne']
  have hadj : jumpJ B d = -(I • Zᴴ) := by
    rw [← hj,hz,conjTranspose_smul,Complex.star_def,Complex.conj_I,neg_smul]
  have h₁ (i : ι) : ‖amp U ψ Z i‖ = ‖amp U ψ (jumpJ B d) i‖ := by rw [hz,amp_no_phase]
  have h₂ (i : ι) : ‖amp U ψ Zᴴ i‖ = ‖amp U ψ (jumpJ B d) i‖ := by
    rw [hadj]
    simpa only [amp,Matrix.neg_mulVec,Matrix.mulVec_neg,Pi.neg_apply,norm_neg] using (amp_no_phase U ψ Zᴴ i).symm
  have h₃ (i : ι) : ‖amp U ψ (jumpJ B d) i‖^2 * g (E i) =
      ‖amp U ψ (jumpJ B d) i‖^2 * f (E i) := by
    by_cases hi : E i = 0
    · rw [hn i hi,zero_mul,zero_mul]
    · simp [g,hi]
  rw [integral_congr_ae heq,lines_eq he hv _ _ hg (by simp [g])]
  simp only [h₁,h₂,h₃]
  ring

end Pinch
