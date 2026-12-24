module

public import Pinch.Scaling

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {s : ℝ → Measure ℝ} {μ : Measure ℝ} {Φ : ℝ → ℝ}
    {X a z d d₁ d₂ b A K p σ : ℝ}

def back (a z d y : ℝ) := (a*y) ^ (-(1/(z-d)))
def decay (z d : ℝ) := (2-d)/(z-d)
def scaled (X a e : ℝ) (Φ : ℝ → ℝ) (y : ℝ) := (a*y)^e * (X*Φ y)

lemma back_zero (ha : 0 < a) (hz : d < z) :
    Tendsto (back a z d) atTop (𝓝[>] 0) := by
  have hh := sub_pos.mpr hz
  refine tendsto_nhdsWithin_iff.mpr ⟨(tendsto_rpow_neg_atTop
    (show 0 < 1/(z-d) by positivity)).comp (tendsto_id.const_mul_atTop ha),?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  exact rpow_pos_of_pos (mul_pos ha hy) _

lemma back_eq (ha : 0 < a) (hz : d < z) {y : ℝ} (hy : 0 < y) :
    (back a z d y)^d / (a*(back a z d y)^z) = y ∧
    (back a z d y)^(2-d) = ((a*y)^decay z d)⁻¹ := by
  have hx := mul_pos ha hy
  have hh := sub_pos.mpr hz
  have hp : 0 < back a z d y := by unfold back; positivity
  constructor
  · rw [mul_comm a,← div_div, ← rpow_sub hp,back,← rpow_mul hx.le,
      show -(1/(z-d))*(d-z) = 1 by field_simp; ring,rpow_one,mul_div_cancel_left₀ _ ha.ne']
  · rw [back,← rpow_mul hx.le,← rpow_neg hx.le,decay]
    congr 1
    ring

lemma back_scale (ha : 0 < a) (hz : d < z) (h : PathScale s Φ X a z d) :
    ∃ r : ℝ → ℝ, Tendsto r atTop (𝓝 1) ∧
    ∀ᶠ y in atTop, ray s d (back a z d y) = scaled X a (decay z d) Φ y * r y := by
  obtain ⟨r,hr,h⟩ := h
  have ht := back_zero ha hz
  refine ⟨r ∘ back a z d,hr.comp ht,?_⟩
  filter_upwards [ht.eventually h,eventually_gt_atTop (0:ℝ)] with y hy hy'
  obtain ⟨h₁,h₂⟩ := back_eq ha hz hy'
  rw [ray,hy,h₁,h₂,div_inv_eq_mul,scaled,Function.comp_apply]
  ring

def AtInfinity (f : ℝ → ℝ) :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ y in atTop, c ≤ f y ∧ f y ≤ C

lemma scaled_pinched (ha : 0 < a) (hz : d < z) (h : PathScale s Φ X a z d)
    (hp : Pinched (ray s d)) : AtInfinity (scaled X a (decay z d) Φ) := by
  obtain ⟨r,hr,h⟩ := back_scale ha hz h
  obtain ⟨c,C,hc,hC,hp⟩ := hp
  refine ⟨c/2,2*C,by positivity,by positivity,?_⟩
  filter_upwards [h,(back_zero ha hz).eventually hp,
    hr.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1),hr.eventually_lt_const one_lt_two]
    with y hh hp hr₁ hr₂
  rw [hh] at hp
  have hpos : 0 ≤ scaled X a (decay z d) Φ y := nonneg_of_mul_nonneg_left
    (hc.le.trans hp.1) (by linarith)
  constructor
  · linarith [mul_le_mul_of_nonneg_left hr₂.le hpos,hp.1]
  · linarith [mul_le_mul_of_nonneg_left hr₁.le hpos,hp.2]

lemma powers_order {u w : ℝ} (ha : 0 < a)
    (h : AtInfinity (scaled X a u Φ)) (h' : AtInfinity (scaled X a w Φ)) : w ≤ u := by
  by_contra! hn
  obtain ⟨c,_,hc,_,hl⟩ := h
  obtain ⟨_,C,_,_,hu⟩ := h'
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hn)).comp
    (tendsto_id.const_mul_atTop ha)
  obtain ⟨y,hy,hlo,hup,h₀⟩ := ((ht.eventually (eventually_gt_atTop (C/c))).and
    (hl.and (hu.and (eventually_gt_atTop 0)))).exists
  change C/c < (a*y)^(w-u) at hy
  have h := ((div_lt_iff₀ hc).mp hy).trans_le (mul_le_mul_of_nonneg_left hlo.1
    (rpow_pos_of_pos (mul_pos ha h₀) _).le)
  apply hup.2.not_gt
  unfold scaled at h ⊢
  rwa [← mul_assoc,← rpow_add (mul_pos ha h₀),sub_add_cancel] at h

theorem exponent_two (ha : 0 < a) (h₁ : d₁ < d₂) (h₂ : d₂ < z)
    (h : PathScale s Φ X a z d₁) (h' : PathScale s Φ X a z d₂)
    (hp : Pinched (ray s d₁)) (hp' : Pinched (ray s d₂)) : z = 2 := by
  have ha₁ := scaled_pinched ha (h₁.trans h₂) h hp
  have ha₂ := scaled_pinched ha h₂ h' hp'
  have he := le_antisymm (powers_order ha ha₂ ha₁) (powers_order ha ha₁ ha₂)
  unfold decay at he
  rw [div_eq_div_iff (sub_pos.mpr (h₁.trans h₂)).ne' (sub_pos.mpr h₂).ne'] at he
  apply (mul_left_cancel₀ (sub_pos.mpr h₁).ne')
  linarith

theorem scaled_limit (ha : 0 < a) (hX : 0 < X) (hd : d < 1)
    (h : PathScale s Φ X a 2 d) (hl : Tendsto (ray s d) (𝓝[>] 0) (𝓝 σ)) :
    Tendsto (fun y => y*Φ y) atTop (𝓝 (σ/(a*X))) := by
  have hz := hd.trans one_lt_two
  obtain ⟨r,hr,h⟩ := back_scale ha hz h
  have ht := ((hl.comp (back_zero ha hz)).div hr one_ne_zero).div_const (a*X)
  rw [div_one] at ht
  refine ht.congr' ?_
  filter_upwards [h,hr.eventually_const_lt zero_lt_one] with y hy hry
  rw [Pi.div_apply,Function.comp_apply,hy,scaled,decay,div_self (sub_pos.mpr hz).ne',rpow_one]
  field_simp

end Pinch
