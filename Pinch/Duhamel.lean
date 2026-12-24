module

public import Pinch.Support
public import Pinch.Bulk

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

lemma exp_correction {A : Type*} [CStarAlgebra A] (H : A) (τ : ℝ) :
    (∫ t in (0:ℝ)..τ, (τ-t) • (H * NormedSpace.exp (t • (-H)) * H)) =
      NormedSpace.exp (τ • (-H)) - (1 - τ • H) := by
  let F := fun t : ℝ => NormedSpace.exp (t • (-H))
  have hf (t : ℝ) : HasDerivAt F (-H * F t) t := hasDerivAt_exp_smul_const' _ _
  have hg (t : ℝ) : HasDerivAt (fun u => -H * F u) (H * F t * H) t := by
    have h := (hasDerivAt_exp_smul_const (-H) t).const_mul (-H)
    simpa [F,mul_assoc] using h
  have hd (t : ℝ) : HasDerivAt (fun u => F u + (τ-u) • (-H * F u))
      ((τ-t) • (H * F t * H)) t := by
    have h := (hf t).add (((hasDerivAt_id' t).const_sub τ).smul (hg t))
    simpa [Pi.add_def,Pi.smul_def,add_comm,add_left_comm,add_assoc] using h
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=τ) (fun t _ => hd t) (by apply Continuous.intervalIntegrable; fun_prop)
  simpa [F,sub_eq_add_neg] using h

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {H U : Matrix ι ι ℂ} {ψ : ι → ℂ} {E : ι → ℝ}

lemma expect_unit (hψ : sqMass ψ = 1) : expect ψ 1 = 1 := by
  have hh := congrArg Complex.ofReal hψ
  unfold sqMass at hh
  rw [Complex.ofReal_sum,Complex.ofReal_one] at hh
  rw [expect,one_mulVec,dotProduct,← hh]
  refine Finset.sum_congr rfl fun i _ => ?_
  change conj (ψ i) * ψ i = _
  rw [Complex.sq_norm,← Complex.mul_conj,mul_comm]

def correction (ψ : ι → ℂ) (H J : Matrix ι ι ℂ) (τ : ℝ) :=
  ∫ t in (0:ℝ)..τ, (τ-t) * (expect ψ (J * NormedSpace.exp (t • (-H)) * J)).re

lemma duhamel (hψ : sqMass ψ = 1) (T : Matrix ι ι ℂ) (τ : ℝ) :
    (expect ψ (NormedSpace.exp (τ • (-T)))).re =
      1 - τ * (expect ψ T).re + correction ψ T T τ := by
  obtain ⟨ω,_,hw⟩ := state_map hψ
  let L := Complex.reCLM.comp (ω.restrictScalars ℝ)
  have hl (Y : Matrix ι ι ℂ) : (expect ψ Y).re = L Y := by rw [← hw]; rfl
  have hu : L 1 = 1 := by rw [← hl,expect_unit hψ,Complex.one_re]
  have hc : Continuous (fun t : ℝ => NormedSpace.exp (t • (-T))) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const _ _).continuousAt
  have hi := L.intervalIntegral_comp_comm (a:=0) (b:=τ) (μ:=volume)
    (f:=fun t => (τ-t) • (T * NormedSpace.exp (t • (-T)) * T)) (by
      apply Continuous.intervalIntegrable
      fun_prop)
  rw [exp_correction] at hi
  simp only [map_smul,smul_eq_mul,map_sub,hu] at hi
  unfold correction
  simp_rw [hl]
  linarith

def difference (B : α → Matrix ι ι ℂ) (d : α → ℝ) (θ : ℝ) :=
  ∑ e, vertex (d e) θ • B e

omit [Fintype ι] [DecidableEq ι] in
lemma difference_zero (B : α → Matrix ι ι ℂ) (d : α → ℝ) :
    difference B d 0 = jumpJ B d := by
  simp [difference,vertex_zero,jumpJ]

omit [Fintype ι] [DecidableEq ι] in
lemma peierls_diff (B : α → Matrix ι ι ℂ) (d : α → ℝ) (θ : ℝ) :
    tiltedH B d θ = (∑ e, B e) + (θ:ℂ) • difference B d θ := by
  rw [tiltedH,difference,Finset.smul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have he := phase_diff (p:=θ) 0 (d e)
  simp only [coef,plane,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul] at he
  rw [← mul_smul,← he,sub_smul,one_smul]
  simp [plane]

lemma cancel_ground (h : Eigenbox H U E ψ) (P J : Matrix ι ι ℂ) (z : ℂ) :
    expect ψ ((H + z • J) * P * (H + z • J)) = z^2 * expect ψ (J * P * J) := by
  simp only [expect,← mulVec_mulVec,add_mulVec,smul_mulVec,h.2.2.2.2.1,zero_add,
    mulVec_smul,dotProduct_smul,dotProduct_add]
  rw [dotProduct_mulVec (star ψ) H,h.left_ground,zero_dotProduct]
  ring

lemma second_cancel {B : α → Matrix ι ι ℂ} (h : Eigenbox (∑ e, B e) U E ψ)
    (d : α → ℝ) (θ τ : ℝ) :
    correction ψ (tiltedH B d θ) (tiltedH B d θ) τ =
      θ^2 * correction ψ (tiltedH B d θ) (difference B d θ) τ := by
  unfold correction
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [peierls_diff,cancel_ground h,← Complex.ofReal_pow,Complex.re_ofReal_mul]
  ring

lemma correction_continuous {τ : ℝ} (ht : 0 ≤ τ) (hψ : sqMass ψ = 1)
    (B : α → Matrix ι ι ℂ) (d : α → ℝ) :
    Continuous (fun θ => correction ψ (tiltedH B d θ) (difference B d θ) τ) := by
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
  have hd : Continuous (difference B d) :=
    continuous_finsetSum _ fun e _ =>
      (((vertex_deriv _).continuous.comp Complex.continuous_ofReal)).smul continuous_const
  have hh : Continuous (tiltedH B d) :=
    continuous_finsetSum _ fun e _ =>
      (((plane_deriv _).continuous.comp Complex.continuous_ofReal)).smul continuous_const
  have he := NormedSpace.exp_continuous (𝔸:=Matrix ι ι ℂ)
  obtain ⟨ω,_,hw⟩ := state_map hψ
  unfold correction
  simp_rw [intervalIntegral.integral_of_le ht,← integral_Icc_eq_integral_Ioc,← hw]
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  unfold Function.uncurry
  exact (continuous_const.sub continuous_snd).mul (Complex.continuous_re.comp
    (ω.continuous.comp (((hd.comp continuous_fst).mul
      (he.comp (continuous_snd.smul (hh.comp continuous_fst).neg))).mul
        (hd.comp continuous_fst))))

end Pinch
