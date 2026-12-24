module

public import Pinch.WindowWard

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Matrix Metric
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {a b C v ν R V p : ℝ} {k : ℕ} {J : ℝ → ℂ} {W : ℂ → ℂ}

lemma Channel.cut_bound (h : Channel C v a k J W) (hC : 0 < C) (hb : 0 < b)
    (hv : b ≤ 2*v) (hb' : b ≤ 1) (hR : 0 < R) (hn : 0 < ν) :
    IntegrableOn (fun t => (taper R ν t : ℂ) * J t) (Ioc 0 (R/ν)) volume ∧
    ‖cutTime R ν J‖ ≤ C * exp (-4*a*b*k) * exp (2*(R/ν)) := by
  let T := R/ν
  let L := C * exp (-4*a*b*k) * exp T
  have hu : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖(taper R ν t : ℂ) * J t‖ ≤ L := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    obtain ⟨ht₀,ht₁⟩ := taper_range hn ht
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht₀]
    apply (mul_le_of_le_one_left (norm_nonneg _) ht₁).trans
    apply (h.2.2.2 t ht.1).trans
    apply (mul_le_mul_of_nonneg_left (attenuate _ hb hv) hC.le).trans
    unfold L
    rw [mul_assoc C,← exp_add]
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact exp_le_exp.mpr (by nlinarith [ht.1,ht.2])
  have hi : IntegrableOn (fun _ : ℝ => L) (Ioc 0 T) volume :=
    Continuous.integrableOn_Icc continuous_const |>.mono_set Ioc_subset_Icc_self
  have ht : 0 < T := div_pos hR hn
  refine ⟨hi.integrable.mono' ((Complex.continuous_ofReal.comp (taper_cont R ν)).measurable.mul
    h.1).aestronglyMeasurable hu,(norm_integral_le_of_norm_le hi hu).trans ?_⟩
  rw [setIntegral_const,Measure.real,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal ht.le,smul_eq_mul]
  calc
    T*L ≤ exp T * L := mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp T])
      (by unfold L; positivity)
    _ = _ := by change _ = _ * exp (2*T); rw [two_mul,exp_add]; unfold L; ring

lemma Channel.cut_pair (h : Channel C v a k J W) (hC : 0 < C) (hb : 0 < b)
    (hv : b ≤ 2*v) (hb' : b ≤ 1) (hR : 0 < R) (hn : 0 < ν)
    {z : ℂ} (hz : ‖z‖ < 1) (hz' : ‖z‖ ≤ 2*a*b) :
    ‖W z * cutTime R ν J‖ ≤ C^2 * exp (2*(R/ν)) * exp (-(2*a*b))^k := by
  rw [norm_mul]
  refine (mul_le_mul (h.2.2.1 _ hz) (h.cut_bound hC hb hv hb' hR hn).2
    (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul,show C * exp (‖z‖ * k) * (C * exp (-4*a*b*k) * exp (2*(R/ν))) =
    C^2 * exp (2*(R/ν)) * (exp (‖z‖ * k)*exp (-4*a*b*k)) by ring,← exp_add]
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hz' (Nat.cast_nonneg (α:=ℝ) k)]))
    (by positivity)

variable {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    {H : Matrix ι ι ℂ} {ψ : ι → ℂ} {Y : γ → Matrix ι ι ℂ}
    {l : γ × γ → ℝ} {u : γ → ℝ} {r : γ × γ → ℕ}


def shortWave (H : Matrix ι ι ℂ) (ψ : ι → ℂ) (Y : γ → Matrix ι ι ℂ)
    (l : γ × γ → ℝ) (u : γ → ℝ) (V R ν : ℝ) (z : ℂ) :=
  ∑ e, pairCoef l u z e * cutTime R ν (pairTime H ψ Y e) / ↑V

lemma torus_window (hn : sqMass ψ = 1) (hg : Planar u l r V C)
    (h : PairLocal H Y r a C v) (hY : ∀ e, (Y e)ᴴ = Y e)
    (hC : 0 < C) (hν : 0 < ν) (hR : 0 < R) (hb : 0 < b) (hv : b ≤ 2*v) (hb' : b ≤ 1) {x : γ → ℝ}
    (hl : ∀ e, plane (l e) p = conj (plane (x e.1) p) * plane (x e.2) p) :
    shortWave H ψ Y l u V R ν p =
      cutTime R ν (currentTime H ψ V (axisCurrent Y x u p)) := by
  have hi (e : γ × γ) (_ : e ∈ Finset.univ) :
      IntegrableOn (fun t => pairCoef l u p e * ((↑(taper R ν t) : ℂ) *
        pairTime H ψ Y e t) / ↑V) (Ioc 0 (R/ν)) volume :=
    ((((pair_channel hn hg h e).cut_bound hC hb hv hb' hR hν).1.const_mul _).div_const _)
  rw [cutTime]
  simp_rw [pair_expansion hY u hl,Finset.mul_sum]
  have ht (t : ℝ) (e : γ × γ) :
      (↑(taper R ν t) : ℂ) * (pairCoef l u p e * pairTime H ψ Y e t / ↑V) =
        pairCoef l u p e * ((↑(taper R ν t) : ℂ) * pairTime H ψ Y e t) / ↑V := by ring
  simp_rw [ht]
  rw [integral_finsetSum _ hi,shortWave]
  simp_rw [integral_div,integral_const_mul,cutTime]

lemma shortWave_diff (H : Matrix ι ι ℂ) (ψ : ι → ℂ) (Y : γ → Matrix ι ι ℂ)
    (l : γ × γ → ℝ) (u : γ → ℝ) (V R ν : ℝ) :
    Differentiable ℂ (shortWave H ψ Y l u V R ν) :=
  Differentiable.fun_sum fun _ _ => ((pair_diff _ _ _).mul_const _).div_const _

lemma shortWave_est (hn : sqMass ψ = 1) (hg : Planar u l r V C)
    (h : PairLocal H Y r a C v) (hC : 0 < C) (hV : 0 < V) (ha : 0 < a)
    (hν : 0 < ν) (hR : 0 < R) (hb : 0 < b) (hv : b ≤ 2*v) (hb' : b ≤ 1) (h₁ : 2*a*b ≤ 1)
    (z : ℂ) (hz : ‖z‖ < 2*a*b) :
    ‖shortWave H ψ Y l u V R ν z‖ ≤ C^3/(a*b)^2 * exp (2*(R/ν)) := by
  have hb (e) := (pair_channel hn hg h e).cut_pair hC hb hv hb' hR hν (hz.trans_le h₁) hz.le
  unfold shortWave
  rw [← Finset.sum_div,norm_div,Complex.norm_real,Real.norm_of_nonneg hV.le,
    div_le_iff₀ hV]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun e _ => hb e).trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hg.count hC hV (by positivity) h₁)
    (by positivity : 0 ≤ C^2 * exp (2*(R/ν)))).trans_eq ?_
  field_simp
  ring

end Pinch
