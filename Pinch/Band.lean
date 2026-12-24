module

public import Pinch.Layer

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {μ : Measure ℝ} {a b σ c C d : ℝ}

lemma mass_zero (ho : Optical μ) : Tendsto (mass μ) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun r => π * F μ 0 r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ho.F_limit 0).const_mul π
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall (fun _ => mass_nonneg ..)) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  rw [F_eq μ 0 hr, zero_add, show π * (2/π * J μ r * r) = 2 * J μ r * r by field_simp]
  exact (div_le_iff₀ hr).mp (mass_le ho hr)

lemma propagate {f : ℝ → ℝ} (hd : 0 ≤ d) (hd₁ : d < 1) (hz : f 0 = 0)
    (ht : Tendsto f (𝓝[>] 0) (𝓝 0)) (he : ∀ᶠ u in 𝓝[>] 0, f (d*u) ≤ f u) :
    ∀ᶠ u in 𝓝[>] 0, 0 ≤ f u := by
  rcases hd.eq_or_lt with heq|hd
  · subst d; simpa [hz] using he
  obtain ⟨δ,hδ,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  change 0 < δ at hδ
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
    with u hu huδ
  change 0 < u at hu
  change u < δ at huδ
  have t : Tendsto (fun n : ℕ => d^n*u) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun n => show 0 < d^n*u by positivity⟩
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd.le hd₁).mul_const u
  refine le_of_tendsto (ht.comp t) (.of_forall fun n => ?_)
  change f (d^n*u) ≤ f u
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    have hx : d^n*u ∈ Ioo 0 δ := ⟨by positivity,
      lt_of_le_of_lt (mul_le_of_le_one_left hu.le (pow_le_one₀ hd.le hd₁.le)) huδ⟩
    exact (show f (d*(d^n*u)) ≤ f (d^n*u) from h hx).trans ih

lemma one_band_bounds (ho : Optical μ) (ha : 0 ≤ a) (hab : a < b)
    (he : ∀ᶠ r in 𝓝[>] 0, c ≤ Band μ a b r ∧ Band μ a b r ≤ C) :
    ∀ᶠ r in 𝓝[>] 0, c ≤ mass μ r / r ∧ mass μ r / r ≤ C := by
  have hb := ha.trans_lt hab
  have hd := div_nonneg ha hb.le
  have hd₁ := (div_lt_one hb).mpr hab
  have step : ∀ᶠ x in 𝓝[>] (0:ℝ),
      mass μ (a/b*x) - c*(a/b*x) ≤ mass μ x - c*x ∧
      C*(a/b*x) - mass μ (a/b*x) ≤ C*x - mass μ x := by
    filter_upwards [(T_mul (inv_pos.mpr hb)).eventually he, self_mem_nhdsWithin] with x h hx
    change 0 < x at hx
    have hr : 0 < b⁻¹*x := by positivity
    have h' : 0 < (b-a)*(b⁻¹*x) := mul_pos (sub_pos.mpr hab) hr
    unfold Band at h
    rw [band_diff ho ha hab hr, le_div_iff₀ h', div_le_iff₀ h',
      mul_inv_cancel_left₀ hb.ne', ← mul_assoc a, ← div_eq_mul_inv,
      sub_mul b a, mul_inv_cancel_left₀ hb.ne', ← mul_assoc a, ← div_eq_mul_inv] at h
    constructor <;> linarith
  have t (v : ℝ) : Tendsto (fun x => v*x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0:ℝ)) (continuousAt_id (x := (0:ℝ)) |>.tendsto)).const_mul v
  have hl := propagate (f := fun x => mass μ x - c*x) hd hd₁ (by simp [mass])
    (by simpa using (mass_zero ho).sub (t c)) (step.mono fun _ h => h.1)
  have hu := propagate (f := fun x => C*x - mass μ x) hd hd₁ (by simp [mass])
    (by simpa using (t C).sub (mass_zero ho)) (step.mono fun _ h => h.2)
  filter_upwards [self_mem_nhdsWithin,hl,hu] with x hx h₁ h₂
  exact ⟨(le_div_iff₀ hx).mpr (sub_nonneg.mp h₁), (div_le_iff₀ hx).mpr (sub_nonneg.mp h₂)⟩

lemma one_band_limit (ho : Optical μ) (ha : 0 ≤ a) (hab : a < b)
    (h : Tendsto (Band μ a b) (𝓝[>] 0) (𝓝 σ)) :
    Tendsto (fun r => mass μ r / r) (𝓝[>] 0) (𝓝 σ) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  have H : ∀ᶠ r in 𝓝[>] 0, σ-ε/2 ≤ Band μ a b r ∧ Band μ a b r ≤ σ+ε/2 := by
    filter_upwards [Metric.tendsto_nhds.mp h (ε/2) (by positivity)] with x hx
    rw [Real.dist_eq, abs_lt] at hx
    constructor <;> linarith
  filter_upwards [one_band_bounds ho ha hab H] with x hx
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma wide_bands (ho : Optical μ) (hb : BM4 μ 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a b : ℝ, 0 ≤ a → a < b → C*a < c*b →
      ∀ᶠ r in 𝓝[>] 0, (c*b-C*a)/(b-a) ≤ Band μ a b r ∧
        Band μ a b r ≤ (C*b-c*a)/(b-a) := by
  obtain ⟨c,C,hc,hC,h⟩ := (pinch_J_iff ho).mp (bm4_iff_J.mp hb)
  have hh : ∀ a : ℝ, 0 ≤ a → ∀ᶠ r in 𝓝[>] (0:ℝ),
      c*(a*r) ≤ mass μ (a*r) ∧ mass μ (a*r) ≤ C*(a*r) := by
    intro x hx
    rcases hx.eq_or_lt with he|hx
    · subst x; simp [mass]
    filter_upwards [(T_mul hx).eventually h, self_mem_nhdsWithin] with r hr hr'
    exact ⟨(le_div_iff₀ (mul_pos hx hr')).mp hr.1, (div_le_iff₀ (mul_pos hx hr')).mp hr.2⟩
  refine ⟨c,C,hc,hC,fun a b ha hab _ => ?_⟩
  filter_upwards [hh a ha,hh b (ha.trans hab.le),self_mem_nhdsWithin] with r h₁ h₂ hr
  have hd := sub_pos.mpr hab
  rw [Band,band_diff ho ha hab hr, mul_comm (b-a) r, ← div_div, div_le_div_iff_of_pos_right hd,
    div_le_div_iff_of_pos_right hd, le_div_iff₀ (show 0 < r from hr),
    div_le_iff₀ (show 0 < r from hr)]
  constructor <;> linarith

theorem fixed_band_iff (ho : Optical μ) :
    BM4 μ 0 ↔ ∃ a b : ℝ, 0 < a ∧ a < b ∧ Pinched (Band μ a b) := by
  constructor
  · intro hb
    obtain ⟨c,C,hc,hC,h⟩ := wide_bands ho hb
    let b := C/c + 1
    have h1 : 1 < b := lt_add_of_pos_left _ (by positivity)
    have h2 : C*1 < c*b := by unfold b; field_simp; linarith
    have he := h 1 b zero_le_one h1 h2
    have hl := div_pos (sub_pos.mpr h2) (sub_pos.mpr h1)
    obtain ⟨r,hr⟩ := he.exists
    exact ⟨1,b,one_pos,h1,_,_,hl,hl.trans_le (hr.1.trans hr.2),he⟩
  · rintro ⟨a,b,ha,hab,c,C,hc,hC,h⟩
    exact bm4_iff_J.mpr ((pinch_J_iff ho).mpr
      ⟨c,C,hc,hC,one_band_bounds ho ha.le hab h⟩)

end Pinch
