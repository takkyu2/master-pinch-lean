module

public import Pinch.ShortTime

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Matrix Metric
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {G : Set ℝ} {s : ℝ → Measure ℝ} {j : Measure ℝ} {K V a b C v ν R : ℝ}

def windowBudget (C a b : ℝ) := C^2+C^3/(a*b)^2

lemma Torus.window (h : Torus G s j K V a C v) (ha : 0 < a) (hC : 0 < C)
    (hn : 0 < ν) (hR : 0 < R) (hb : 0 < b) (hv : b ≤ 2*v) (hb' : b ≤ 1) (h₁ : 2*a*b ≤ 1) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z ∈ ball (0:ℂ) (2*a*b), ‖f z‖ ≤ windowBudget C a b * exp (2*(R/ν))) ∧
      ∀ p ∈ G, p ≠ 0 → f p = ↑(cutWard R ν p (s p)) := by
  obtain ⟨ι,α,β,hι,hd,hm,hms,hα,hβ,T,Q,U,E,ψ,q,x,u,l,r,hV,h₀,he,hg,hl,hc,hK,hj,
    hgrid⟩ := h
  let Y := bonds T Q
  have hψ : sqMass ψ = 1 := he.2.2.2.2.2
  have hY (e : α × β) : (Y e)ᴴ = Y e := local_star ((hgrid 0 h₀).2.1 e.1) e.2
  have hct (z : ℂ) (hz : ‖z‖ < 1 ∨ ∃ t : ℝ, z = ↑t) :
      ‖contact T Q u ψ V z‖ ≤ C^2 := by
    obtain ⟨R,hR,hb,hu,_⟩ := hg
    have hvt (y : ℝ) (hy : |y| ≤ R) : ‖vertex y z‖ ≤ budget R := by
      rcases lt_or_ge ‖z‖ 1 with ht|ht
      · exact vertex_bound hy ht
      obtain ⟨t,rfl⟩ := hz.resolve_left ht.not_gt
      have ht' : (t:ℂ) ≠ 0 := norm_pos_iff.mp (one_pos.trans_le ht)
      rw [vertex_div _ ht',norm_div]
      refine (div_le_self (norm_nonneg _) ht).trans ((norm_sub_le _ _).trans ?_)
      rw [plane_unit,norm_one,budget]
      exact add_le_add (Real.one_le_exp_iff.mpr hR) le_rfl
    refine (contact_bound hψ hV hu hc hvt).trans ?_
    rw [sq C]
    exact mul_le_mul_of_nonneg_right ((le_mul_of_one_le_right (sq_nonneg _)
      (Real.one_le_exp_iff.mpr hR)).trans hb) hC.le

  refine ⟨fun z => ↑(taper R ν 0) * contact T Q u ψ V z +
      shortWave (∑ b, T b) ψ Y l u V R ν z,
    ((contact_diff _ _ _ _ _).const_mul _).add (shortWave_diff _ _ _ _ _ _ _ _),?_,?_⟩
  · intro z hz
    rw [mem_ball,dist_zero_right] at hz
    rw [windowBudget,add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_
      (shortWave_est hψ hg hl hC hV ha hn hR hb hv hb' h₁ z hz))
    have ht : |taper R ν 0| ≤ 1 := by
      rw [taper,mul_zero,sub_zero,neg_zero,exp_zero,abs_le]
      have hu := mul_le_mul_of_nonneg_left (add_one_le_exp R) (exp_pos (-R)).le
      rw [← exp_add,neg_add_cancel,exp_zero] at hu
      constructor <;> nlinarith [exp_pos (-R)]
    rw [norm_mul, Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans
      ((hct z (.inl (hz.trans_le h₁))).trans (le_mul_of_one_le_right (sq_nonneg _)
        (Real.one_le_exp_iff.mpr (by positivity))))
  intro p hp hp'
  obtain ⟨hs,hs',hw⟩ := hgrid p hp
  dsimp only
  rw [hs,contact_ward he hV hp' hs',torus_window (x:=fun e : α × β => x e.1) hψ hg hl hY hC hn hR hb hv hb' hw]
  exact cut_identity he _ (bond_exact hs') hp' hV hR hn

end Pinch
