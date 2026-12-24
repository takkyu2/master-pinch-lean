module

public import Pinch.Static
public import Pinch.Probe

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {μ : Measure ℝ} {s : ℝ → Measure ℝ} {a K b c : ℝ}

lemma enlarge (hs : Densities s) (ha : 0 < a) (hk : 0 < K) (h : Spatial μ s a K)
    (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ν in 𝓝[>] (0:ℝ), 0 < ν ∧ 1 ≤ ell ν ∧
      ∀ p ∈ Ioc (0:ℝ) (b*ν), Inelastic (s p) ∧ ward (s p) p ν ≤ C * width ν := by
  let L := max 1 (b/a)
  have hl : 1 ≤ L := le_max_left ..
  have hl' : 0 < L := by linarith
  have hL : b ≤ a*L := by rw [mul_comm]; exact (div_le_iff₀ ha).mp (le_max_right ..)
  have ht : Tendsto (fun ν => L*ν) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    have hh : Tendsto (fun ν : ℝ => ν) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using hh.const_mul L,
      (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).mono
        fun _ hx => mul_pos hl' hx⟩
  refine ⟨K*L,by positivity,?_⟩
  filter_upwards [ht.eventually h,ht.eventually (Ioo_mem_nhdsGT one_pos),
    Ioo_mem_nhdsGT (by positivity : 0 < 1/b)] with ν hv hv' hn
  have hn' := hn.1
  have hle := le_mul_of_one_le_left hn'.le hl
  refine ⟨hn',ell_one (hle.trans hv'.2.le) hn',fun p hp => ?_⟩
  have hp' : p ≤ 1 := hp.2.trans (by rw [mul_comm]; exact ((lt_div_iff₀ hb).mp hn.2).le)
  have hs' := hs p ⟨hp.1,hp'⟩
  have hm := (hv p (by rw [abs_of_pos hp.1,← mul_assoc]; exact hp.2.trans (mul_le_mul_of_nonneg_right hL hn'.le))).1
  rw [response_pos μ s _ hp.1] at hm
  refine ⟨hs',(hs'.mono hp.1.ne' hn' hle).trans ((le_abs_self _).trans (hm.trans ?_))⟩
  have h₁ := zero_le_one.trans (ell_one hv'.2.le hv'.1)
  have h₂ := ell_anti hn' hle
  rw [width,← mul_assoc K L, ← mul_assoc (K*L)]
  gcongr

lemma probe_lower {d p ν X C : ℝ} {m : Measure ℝ}
    (hs : Inelastic m) (hp : 0 < p) (hn : 0 < ν) (h₁ : 1 ≤ ell ν) (hc : 0 < c)
    (hC : 0 < C) (hf : ward m p ν ≤ C * width ν)
    (hd : c*p ≤ |d|) (hx : d^2 ≤ p^2 * ward m p ν * X) :
    c^2/C / width ν ≤ X := by
  have h₀ := (hs.bounds hp.ne' hn).1
  have hh := pow_le_pow_left₀ (by positivity) hd 2
  rw [sq_abs,mul_pow] at hh
  have xx : 0 ≤ X := by
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg p) h₀) h.le
    exact (by positivity : 0 < c^2*p^2).not_ge (hh.trans (hx.trans h'))
  have hh' := (hh.trans hx).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf (sq_nonneg _)) xx)
  have hw := zero_lt_one.trans_le h₁
  have hw' : 0 < width ν := by unfold width; positivity
  field_simp at hh' ⊢
  linarith

theorem exclusion {Ω : Type*} [MeasurableSpace Ω] (hs : Densities s)
    (ha : 0 < a) (hk : 0 < K) (h : Spatial μ s a K) (hb : 0 < b) (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ ν in 𝓝[>] (0:ℝ), ∀ p ∈ Ioc (0:ℝ) (b*ν),
      ∀ (m : Measure Ω) (E : Ω → ℝ) (A B : Ω → ℂ), Measurable E → Measurable A →
        Measurable B → spectrum m E A = s p → Inelastic (spectrum m E B) →
        Integrable (fun e => 1/e) (spectrum m E B) →
        c*p ≤ |comm (m.restrict {x | 0 < E x}) A B| →
        d / (ν*ell ν^2) ≤ staticX (spectrum m E B) + m1 (spectrum m E B)/ν^2 := by
  obtain ⟨C,hC,hh⟩ := enlarge hs ha hk h hb
  refine ⟨c^2/C,by positivity,?_⟩
  filter_upwards [hh] with ν hν
  intro p hp m E A B he hA hB hs' ht hi ho
  obtain ⟨hs'',hf⟩ := hν.2.2 p hp
  apply probe_lower hs'' hp.1 hν.1 hν.2.1 hc hC hf ho
  rw [← hs'] at hs'' ⊢
  exact probe_estimate he hA hB hs'' ht hi hp.1.ne' hν.1

end Pinch
