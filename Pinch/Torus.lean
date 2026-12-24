module

public import Pinch.Grid
public import Pinch.Kubo
public import Pinch.Thermodynamic

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Matrix Metric
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {G : Set ℝ} {s : ℝ → Measure ℝ} {j : Measure ℝ} {K V a C v ν : ℝ}

def BoxExtension (G : Set ℝ) (s : ℝ → Measure ℝ) (j : Measure ℝ)
    (K a C ν : ℝ) (f : ℂ → ℂ) :=
  Differentiable ℂ f ∧
  (∀ z ∈ ball (0:ℂ) (2*a*ν), ‖f z‖ ≤ (C^2+2*C^3/a^2)/ν^3) ∧
  f 0 = ↑(K-chi j ν) ∧
  ∀ p ∈ G, p ≠ 0 → Inelastic (s p) ∧ m1 (s p) ≤ C^2 * p^2 ∧ f p = ↑(ward (s p) p ν)

lemma Torus.extend (h : Torus G s j K V a C v) (ha : 0 < a) (hC : 0 < C)
    (hn : 0 < ν) (hn' : ν ≤ 1) (hv : ν ≤ 2*v) (h₁ : 2*a*ν ≤ 1) :
    ∃ f, BoxExtension G s j K a C ν f := by
  obtain ⟨ι,α,β,hι,hd,hm,hms,hα,hβ,T,Q,U,E,ψ,q,x,u,l,r,hV,h₀,he,hg,hl,hc,hK,hj,
    hgrid⟩ := h
  let H := ∑ b, T b
  let Y := bonds T Q
  let Z := fun p => axisCurrent Y (fun e => x e.1) u p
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
  have hr (p) (hp : p ∈ G) :
      continuation H ψ Y l u V ν p = retarded (currentTime H ψ V (Z p)) ν :=
    torus_response hψ hg hl hY hC hn hv ((hgrid p hp).2.2)
  refine ⟨fun z => contact T Q u ψ V z + continuation H ψ Y l u V ν z,
    (contact_diff _ _ _ _ _).add (continuation_diff _ _ _ _ _ _ _),?_,?_,?_⟩
  · intro z hz
    rw [mem_ball,dist_zero_right] at hz
    rw [add_div]
    refine (norm_add_le _ _).trans (add_le_add ((hct z (.inl (hz.trans_le h₁))).trans
      (le_div_self (sq_nonneg _) (by positivity) (pow_le_one₀ hn.le hn')))
      (continuation_est hψ hg hl hC hV ha hn hv h₁ z hz))
  · dsimp only
    have ht := hr 0 h₀
    rw [Complex.ofReal_zero] at ht
    change j = lines E V (amp U ψ (Z 0)) (amp U ψ (Z 0)ᴴ) at hj
    rw [ht,(laplace_kubo he (Z 0) hn hV).2,← hK,← hj,Complex.ofReal_sub,sub_eq_add_neg]
  intro p hp hp'
  obtain ⟨hs,hs',_⟩ := hgrid p hp
  dsimp only
  rw [hs,hr p hp]
  refine ⟨(lines_regular _ _ _ _).1,?_,peierls_ward he hV hp' hs' hn⟩
  have hcut := hct p (.inr ⟨p,rfl⟩)
  rw [contact_ward he hV hp' hs',Complex.norm_real,Real.norm_eq_abs] at hcut
  exact (div_le_iff₀ (sq_pos_of_ne_zero hp')).mp ((le_abs_self _).trans hcut)

end Pinch
