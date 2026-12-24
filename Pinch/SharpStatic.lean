module

public import Pinch.HardScale
public import Pinch.Soft
public import Pinch.Probe

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {s : ℝ → Measure ℝ} {j : Measure ℝ} {K c ε : ℝ}

theorem SquareLimit.static_scale (h : SquareLimit s j K)
    (hG : UpperAt (fun ν => (K-chi j ν)/ν)) (he : 0 < ε) :
    let s := positiveAxis s
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ p in 𝓝[>] (0:ℝ),
      let b := B * p * √p
      let Y := extX ((s p).restrict (Ioo 0 b))
      hardX (s p) b < ε ∧ extX (s p) = ENNReal.ofReal (hardX (s p) b) + Y ∧
      (extX (s p) = ⊤ → Y = ⊤) ∧
      ∀ c : ℝ, ε < c → ENNReal.ofReal c ≤ extX (s p) → ENNReal.ofReal (c-ε) ≤ Y := by
  obtain ⟨L,hL,hu⟩ := h.hard_scale hG
  let B := √(4*L/ε)
  have hB : 0 < B := by unfold B; positivity
  have hB' : L / B^2 = ε / 4 := by
    rw [show B^2 = 4*L/ε from Real.sq_sqrt (by positivity)]
    field_simp
  intro S
  have hs : Densities S := h.axisSystem.1
  refine ⟨B,hB,?_⟩
  have ht : Tendsto (fun p : ℝ => L*(√p/B+1/B^2)) (𝓝[>] 0) (𝓝 (ε/4)) := by
    have h₀ := (show Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).sqrt
    have hh := (((h₀.div_const B).add_const (1/B^2)).const_mul L)
    rw [sqrt_zero,zero_div,zero_add,← mul_div_assoc,mul_one,hB'] at hh
    exact hh
  filter_upwards [hu,Ioo_mem_nhdsGT one_pos,ht.eventually_lt_const
    (show ε/4 < ε by linarith)] with p hu hp hp'
  intro b Y
  have hp₀ := hp.1
  have hb : 0 < b := by unfold b; positivity
  have hhard : hardX (S p) b < ε := by
    refine (hu b hb).2.trans_lt ?_
    have h₁ : p^2/b = √p/B := by
      unfold b
      field_simp
      rw [Real.sq_sqrt hp₀.le]
    have h₂ : p^3/b^2 = 1/B^2 := by
      unfold b
      rw [mul_pow,Real.sq_sqrt hp₀.le]
      field_simp
    rwa [h₁,h₂]
  have heq := ext_split (hs p ⟨hp.1,hp.2.le⟩) hb
  refine ⟨hhard,heq,?_,?_⟩
  · intro h
    rw [heq,ENNReal.add_eq_top] at h
    exact h.resolve_left ENNReal.ofReal_ne_top
  · intro c hc h
    rw [heq] at h
    by_contra! hh
    have ht := ENNReal.add_lt_add ((ENNReal.ofReal_lt_ofReal_iff he).mpr hhard) hh
    rw [← ENNReal.ofReal_add he.le (sub_nonneg.mpr hc.le),add_sub_cancel] at ht
    exact (not_lt_of_ge h) ht

lemma probe_sharp {d p ν X C : ℝ} {m : Measure ℝ}
    (hs : Inelastic m) (hp : 0 < p) (hn : 0 < ν) (hc : 0 < c)
    (hC : 0 < C) (hf : ward m p ν ≤ C * (ν+p))
    (hd : c*p ≤ |d|) (hx : d^2 ≤ p^2 * ward m p ν * X) :
    c^2/C / (ν+p) ≤ X := by
  have h₀ := (hs.bounds hp.ne' hn).1
  have hh := pow_le_pow_left₀ (by positivity) hd 2
  rw [sq_abs,mul_pow] at hh
  have xx : 0 ≤ X := by
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg p) h₀) h.le
    exact (by positivity : 0 < c^2*p^2).not_ge (hh.trans (hx.trans h'))
  have hh' := (hh.trans hx).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf (sq_nonneg _)) xx)
  field_simp at hh' ⊢
  linarith

theorem SquareLimit.probe {Ω : Type*} [MeasurableSpace Ω] (h : SquareLimit s j K)
    (hG : UpperAt (fun ν => (K-chi j ν)/ν)) (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ p in 𝓝[>] (0:ℝ), ∀ ν : ℝ, 0 < ν →
      ∀ (m : Measure Ω) (E : Ω → ℝ) (A B : Ω → ℂ), Measurable E → Measurable A →
        Measurable B → spectrum m E A = positiveAxis s p → Inelastic (spectrum m E B) →
        Integrable (fun e => 1/e) (spectrum m E B) →
        c*p ≤ |comm (m.restrict {x | 0 < E x}) A B| →
        d/(ν+p) ≤ staticX (spectrum m E B) + m1 (spectrum m E B)/ν^2 := by
  obtain ⟨C,hC,hh⟩ := h.ward_all hG
  refine ⟨c^2/C,by positivity,?_⟩
  filter_upwards [hh,Ioo_mem_nhdsGT one_pos] with p h₁ hp
  intro ν hn m E A B he hA hB hs' ht hi ho
  have hs'' := h.axisSystem.1 p ⟨hp.1,hp.2.le⟩
  apply probe_sharp hs'' hp.1 hn hc hC (h₁ _ hn) ho
  rw [← hs'] at hs'' ⊢
  exact probe_estimate he hA hB hs'' ht hi hp.1.ne' hn

end Pinch
