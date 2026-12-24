module

public import Pinch.FineGrid

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {T P : ℕ → ℝ} {i : ℝ → ℕ} {s : ℝ → Measure ℝ} {μ j : Measure ℝ}
variable {H : ℝ → ℝ} {t x y a p σ K : ℝ}

lemma Optical.potential_change (h : Optical μ) (ht : 0 < t)
    (hx : t/2 ≤ x) (hxy : x ≤ y) :
    0 ≤ potential μ y - potential μ x ∧
      potential μ y - potential μ x ≤ densityTime μ (t/2)*(y-x) := by
  rcases hxy.eq_or_lt with rfl | hl
  · simp
  obtain ⟨h₁,h₂⟩ := h.chord (by linarith : 0 < x) hl
  constructor
  · simpa only [zero_mul] using
      (le_div_iff₀ (sub_pos.mpr hl)).mp ((densityTime_nonneg μ y).trans h₁)
  exact (div_le_iff₀ (sub_pos.mpr hl)).mp (h₂.trans (h.heat_anti (by positivity) hx))

lemma Optical.ratio_grid (h : Optical μ) (ha : 1 < a) (ht : 0 < t)
    (hx : t/2 ≤ x) (hxt : x ≤ t) :
    t*densityTime μ (a*t) ≤ 2*opticalRatio μ a x ∧
    |opticalRatio μ a x - opticalRatio μ a t| ≤
      ((a+1)/log a) * (1-x/t) * (t*densityTime μ (t/2)) := by
  have hx' : 0 < x := by linarith
  have ha' := one_pos.trans ha
  have hlog := log_pos ha
  constructor
  · obtain ⟨u,h₁,h₂,he⟩ := h.rate_witness ha hx'
    rw [he,← mul_assoc]
    exact mul_le_mul (by linarith)
      (h.heat_anti (hx'.trans h₁) (h₂.le.trans (mul_le_mul_of_nonneg_left hxt ha'.le)))
      (densityTime_nonneg _ _) (by linarith)
  obtain ⟨hx₀,hx₁⟩ := h.potential_change ht hx hxt
  obtain ⟨ha₀,ha₁⟩ := h.potential_change ht
    (hx.trans (le_mul_of_one_le_left hx'.le ha.le)) (mul_le_mul_of_nonneg_left hxt ha'.le)
  rw [ratio_increment,ratio_increment,← sub_div,abs_div,abs_of_pos hlog,
    show (a+1)/log a * (1-x/t) * (t*densityTime μ (t/2)) =
    (densityTime μ (t/2)*(t-x) + densityTime μ (t/2)*(a*t-a*x))/log a by field_simp; ring]
  refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_,?_⟩) hlog.le <;> linarith

def readRatio (s : ℝ → Measure ℝ) (P T : ℕ → ℝ) (a : ℝ) (n : ℕ) :=
  densityRatio s (fun _ => P n) a (T n)

lemma inelastic_ratio (hm : Inelastic μ) (hp : 0 < p) (ha : 1 < a) (ht : 0 < t) :
    opticalRatio (atMomentum μ p) a t =
      π*(densityTime μ t - densityTime μ (a*t))/(p^2*log a) := by
  simpa only [inv_inv] using (ratio_optical (hm.optics hp).1 ha (inv_pos.mpr ht)).symm.trans
    (ratio_sample hm hp (inv_pos.mpr ht) ha)

lemma Densities.grid_ratios (hs : Densities s) (hf : FineGrid T i)
    (hp : LongWave (fun t => P (i t))) (ha : 1 < a) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      let m := Pinch.moving s (fun r => P (i r⁻¹)) r
      let x := T (i r⁻¹)
      r⁻¹*densityTime m (a*r⁻¹) ≤ 2*readRatio s P T a (i r⁻¹) ∧
      |readRatio s P T a (i r⁻¹) - densityRatio s (fun t => P (i t)) a r⁻¹| ≤
        ((a+1)/log a) * (1-x/r⁻¹) * (r⁻¹*densityTime m (r⁻¹/2)) := by
  filter_upwards [hp.fast.small one_pos,tendsto_inv_nhdsGT_zero.eventually hf.span]
    with r hx ⟨ht,hl,hu⟩
  have hm := hs _ hx
  have h := (hm.optics hx.1).1.ratio_grid ha ht hl hu
  rw [inelastic_ratio hm hx.1 ha (by linarith : 0 < T (i r⁻¹)),
    inelastic_ratio hm hx.1 ha ht] at h
  exact h

lemma AxisSystem.from_grid_ratio (h : AxisSystem s H) (hf : FineGrid T i)
    (hp : LongWave (fun t => P (i t))) (ha : 1 < a)
    (hu : UpperAt (fun r => readRatio s P T a (i r⁻¹))) :
    UniformSlope (bulkF s H) := by
  obtain ⟨M,hM,h₁⟩ := hu
  apply h.from_sample hp.fast (heatAt_pos (one_pos.trans ha))
  refine ⟨2*M,by positivity,?_⟩
  filter_upwards [h.1.grid_ratios hf hp ha,h₁] with r hr hm
  rw [heatAt_sample]
  exact hr.1.trans (mul_le_mul_of_nonneg_left hm (by norm_num))

lemma UniformSlope.grid_ratio_close (h : UniformSlope (bulkF s H)) (hs : Densities s)
    (hf : FineGrid T i) (hp : LongWave (fun t => P (i t))) (ha : 1 < a) :
    Tendsto (fun r => readRatio s P T a (i r⁻¹) - densityRatio s (fun t => P (i t)) a r⁻¹)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨M,_,hm⟩ := h.heat_bound hs hp.fast (by norm_num : (0:ℝ) < 1/2)
  have ht : Tendsto (fun r => (a+1)/log a * (1-T (i r⁻¹)/r⁻¹)*M)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [Function.comp_def] using
      (((hf.asymptotic.comp tendsto_inv_nhdsGT_zero).const_sub 1).const_mul ((a+1)/log a)).mul_const M
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
  filter_upwards [hs.grid_ratios hf hp ha,hm,tendsto_inv_nhdsGT_zero.eventually hf.span]
    with r h hh hr
  apply h.2.trans
  rw [show 1/2*r⁻¹ = r⁻¹/2 by ring] at hh
  have ha' := one_pos.trans ha
  have hl := log_pos ha
  exact mul_le_mul_of_nonneg_left hh (mul_nonneg (by positivity)
    (sub_nonneg.mpr ((div_le_one hr.1).mpr hr.2.2)))

theorem AxisSystem.grid_ratio_bounds (hs : AxisSystem s H) (hf : FineGrid T i)
    (hp : ∀ᶠ n in atTop, 0 < P n) (ht : Tendsto (fun n => P n*T n) atTop (𝓝 0))
    (ha : 1 < a) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop,
      c ≤ readRatio s P T a n ∧ readRatio s P T a n ≤ C) ↔ Pinched (fun r => H r/r) := by
  have h := hf.path hp ht
  rw [← hf.bounds (f:=readRatio s P T a),late_inv]
  have h' := (late_inv (f:=densityRatio s (fun t => P (i t)) a)).symm.trans (hs.ratio_iff h ha)
  constructor
  · intro hb
    exact h'.mp (hb.transfer
      ((hs.from_grid_ratio hf h ha hb.upper).grid_ratio_close hs.1 hf h ha))
  intro hb
  have hx := (hs.from_optics hb.upper).grid_ratio_close hs.1 hf h ha
  exact (h'.mpr hb).transfer (by simpa only [neg_zero,neg_sub] using hx.neg)

lemma SquareLimit.grid_limit (hs : SquareLimit s j K) (hf : FineGrid T i)
    (hp : ∀ᶠ n in atTop, 0 < P n) (ht : Tendsto (fun n => P n*T n) atTop (𝓝 0))
    (ha : 1 < a) :
    Tendsto (readRatio (positiveAxis s) P T a) atTop (𝓝 σ) ↔
      Tendsto (densityRatio (positiveAxis s) (fun t => P (i t)) a) atTop (𝓝 σ) := by
  have h := hf.path hp ht
  have hh := hs.axisSystem
  rw [← hf.limit,time_inv,time_inv (f:=densityRatio (positiveAxis s) (fun t => P (i t)) a)]
  constructor
  · intro hl
    have hu := hh.from_grid_ratio hf h ha (bounded_of_limit hl)
    exact (close_limit (hu.grid_ratio_close hh.1 hf h ha)).mp hl
  intro hl
  have hu := hh.from_optics (hs.upper_of_ratio h ha (time_inv.mpr hl))
  exact (close_limit (hu.grid_ratio_close hh.1 hf h ha)).mpr hl

theorem SquareLimit.grid_ratios (hs : SquareLimit s j K)
    (hT : StrictMono T) (hu : Tendsto T atTop atTop)
    (hd : Tendsto (fun n => T (n+1)/T n) atTop (𝓝 1))
    (hp : ∀ᶠ n in atTop, 0 < P n) (ht : Tendsto (fun n => P n*T n) atTop (𝓝 0))
    (ha : 1 < a) :
    let A := readRatio (positiveAxis s) P T
    ((∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop, c ≤ A a n ∧ A a n ≤ C) ↔
      Pinched (fun r => (K-chi j r)/r)) ∧
    ∀ b σ τ : ℝ, 1 < b → Irrational (log a/log b) →
      ((Tendsto (A a) atTop (𝓝 σ) ∧ Tendsto (A b) atTop (𝓝 τ)) ↔
        σ = τ ∧ Tendsto (fun r => (K-chi j r)/r) (𝓝[>] 0) (𝓝 σ)) := by
  obtain ⟨i,hf⟩ := fineGrid_exists hT hu hd
  refine ⟨hs.axisSystem.grid_ratio_bounds hf hp ht ha,?_⟩
  intro b σ τ hb hi
  rw [hs.grid_limit hf hp ht ha,hs.grid_limit hf hp ht hb]
  have h := hf.path hp ht
  refine ⟨fun ⟨hl,hl'⟩ => hs.two_ratios h h ha hb hi hl hl',?_⟩
  rintro ⟨rfl,hl⟩
  exact ⟨hs.single_limit h ha hl,hs.single_limit h hb hl⟩

end Pinch
