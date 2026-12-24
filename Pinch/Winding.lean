module

public import Pinch.Worldline

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]

/-- Free-energy curvature identity for a periodic thermal-circle twist at fixed inverse temperature β. -/
lemma circle_second {Y : Ω → ℝ} {β : ℝ} {G : ℝ → ℝ} (hβ : 0 < β)
    (hy : MemLp Y 2 ρ)
    (hg : ∀ᶠ φ in 𝓝 0, charFun (ρ.map Y) φ = (↑(exp (-β*(G φ-G 0))) : ℂ)) :
    (∫ ω, Y ω ∂ρ) = 0 ∧ HasDerivAt G 0 0 ∧ HasDerivAt (deriv G) (variance Y ρ / β) 0 := by
  let f := charFun (ρ.map Y)
  have hi : MemLp id (↑(2:ℕ)) (ρ.map Y) := by
    rw [memLp_map_measure_iff (by fun_prop) hy.aemeasurable]
    simpa using hy
  have hc : ContDiff ℝ (↑(2:ℕ)) f := contDiff_charFun hi
  have h₁ : Differentiable ℝ f := hc.differentiable (by norm_num)
  have h₂ : Differentiable ℝ (deriv f) := by
    simpa using hc.differentiable_iteratedDeriv 1 (by norm_num)
  have hd : deriv f 0 = Complex.I * (↑(∫ ω, Y ω ∂ρ) : ℂ) := by
    have h := iteratedDeriv_charFun_zero
      (hi.mono_exponent (by norm_num : (↑(1:ℕ):ENNReal) ≤ ↑(2:ℕ)))
    rw [integral_map hy.aemeasurable (by fun_prop)] at h
    simpa [f] using h
  have hm : (∫ ω, Y ω ∂ρ) = 0 := by
    have him : (Complex.imCLM ∘ f) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hg] with t ht
      change (charFun (ρ.map Y) t).im = _
      simp only [ht,Complex.ofReal_im]
    have ha := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (h₁ 0).hasDerivAt).deriv
    rw [him.deriv_eq,hd] at ha
    simpa using ha.symm
  have hd₂ : deriv (deriv f) 0 = -(↑(variance Y ρ) : ℂ) := by
    have h := iteratedDeriv_charFun_zero hi
    rw [integral_map hy.aemeasurable (by fun_prop)] at h
    rw [variance_eq_integral hy.aemeasurable,hm]
    simpa [f,show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ,Complex.I_sq] using h
  let a := Complex.reCLM ∘ f
  let b := Complex.reCLM ∘ deriv f
  have ha (φ) : HasDerivAt a (b φ) φ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt φ (h₁ φ).hasDerivAt
  have hb : HasDerivAt b (-variance Y ρ) 0 := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (h₂ 0).hasDerivAt
    rw [hd₂] at h
    simpa [b] using h
  have he : ∀ᶠ φ in 𝓝 0, a φ = exp (-β*(G φ-G 0)) := by
    filter_upwards [hg] with φ hφ
    change (charFun (ρ.map Y) φ).re = _
    rw [hφ,Complex.ofReal_re]
  have ha₀ : a 0 = 1 := by simp [he.self_of_nhds]
  have hb₀ : b 0 = 0 := by simp [b,hd,hm]
  have hab : ∀ᶠ φ in 𝓝 0, HasDerivAt G (-(b φ/a φ/β)) φ := by
    filter_upwards [eventually_eventually_nhds.mpr he] with φ hφ
    have hn : a φ ≠ 0 := (hφ.self_of_nhds.symm ▸ exp_pos _).ne'
    apply ((((ha φ).log hn).div_const β).const_sub (G 0)).congr_of_eventuallyEq
    filter_upwards [hφ] with x hx
    rw [hx,log_exp]
    field_simp
    ring
  refine ⟨hm,by simpa [ha₀,hb₀] using hab.self_of_nhds,?_⟩
  have hh := ((hb.div (ha 0) (by simp [ha₀])).div_const β).neg
  simp only [ha₀,hb₀,zero_mul,mul_one,sub_zero,one_pow,div_one,neg_div,neg_neg] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [hab] with t ht
  rw [ht.deriv, Pi.neg_apply, Pi.div_apply]

theorem thermal_identity {L : ℕ} {β : ℝ} {G : ℝ → ℝ}
    {m : Ω → ℕ} {x b d : Ω → ℕ → ℤ} {Y : Ω → ℝ} (hL : 0 < L) (hβ : 0 < β)
    (hp : ∀ ω, x ω (m ω) = x ω 0 ∧ Y ω = ∑ i ∈ Finset.range (m ω), (b ω i:ℝ) ∧
      ∀ i < m ω, d ω i = x ω (i+1) - x ω i + L * b ω i)
    (hy : MemLp Y 2 ρ)
    (hg : ∀ᶠ φ in 𝓝 0, charFun (ρ.map Y) φ = (↑(exp (-β*(G φ-G 0))) : ℂ)) :
    let X := fun ω => ∑ i ∈ Finset.range (m ω), (d ω i:ℝ)
    X = (fun ω => L * Y ω) ∧ (∫ ω, Y ω ∂ρ) = 0 ∧ HasDerivAt G 0 0 ∧
    HasDerivAt (deriv G) (ProbabilityTheory.variance Y ρ / β) 0 ∧
    ProbabilityTheory.variance X ρ / (L:ℝ)^2 = ProbabilityTheory.variance Y ρ := by
  intro X
  have he : X = fun ω => (L:ℝ)*Y ω := by
    funext ω
    obtain ⟨hx,hy',hd⟩ := hp ω
    have h (i) (hi : i ∈ Finset.range (m ω)) :
        (d ω i:ℝ) = ((x ω (i+1):ℝ) - x ω i) + L * (b ω i:ℝ) := by
      rw [hd _ (Finset.mem_range.mp hi)]
      push_cast
      rfl
    dsimp [X]
    rw [Finset.sum_congr rfl h,Finset.sum_add_distrib,
      Finset.sum_range_sub (fun i => (x ω i:ℝ)),hx,sub_self,zero_add,hy',Finset.mul_sum]
  obtain ⟨hm,hd,hg'⟩ := circle_second hβ hy hg
  refine ⟨he,hm,hd,hg',?_⟩
  rw [he,variance_const_mul]
  field_simp

end Pinch
