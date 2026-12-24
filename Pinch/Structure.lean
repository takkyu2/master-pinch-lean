module

public import Pinch.Bootstrap
public import Pinch.Log

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {μ : Measure ℝ} {s : ℝ → Measure ℝ} {a A K ν v p l u δ : ℝ}

def Spatial (μ : Measure ℝ) (s : ℝ → Measure ℝ) (a K : ℝ) :=
  ∀ᶠ ν in 𝓝[>] (0:ℝ), ∀ p : ℝ, |p| ≤ a*ν →
    |response μ s ν p| ≤ K * ν * ell ν ^ 2 ∧
    |response μ s ν p - F μ 0 ν| ≤ K * p^2 * ell ν ^ 4 / ν

lemma spatial_of_BM4 (hs : Densities s) (ha : 0 < a) (hA : 0 < A)
    (hd : LocalDisk μ s a A) (hb : BM4 μ 0) :
    ∃ K, 0 < K ∧ Spatial μ s a K := by
  obtain ⟨_,C,_,hC,h⟩ := hb
  exact locality hs ha hA hd hC (h.mono fun _ hh => hh.2)

lemma ereal_lower {f : ℝ → ℝ} {b : ℝ} (h : ∀ c < b, ∀ᶠ x in 𝓝[>] (0:ℝ), c ≤ f x) :
    (b : EReal) ≤ liminf (fun x => (f x : EReal)) (𝓝[>] 0) := by
  by_contra! h'
  obtain ⟨c,hc,hc'⟩ := EReal.exists_between_coe_real h'
  exact hc.not_ge (le_liminf_of_le (h := (h c (EReal.coe_lt_coe_iff.mp hc')).mono
    fun _ hx => EReal.coe_le_coe_iff.mpr hx))

lemma equal_lower {m : Measure ℝ} (h : Inelastic m) (hp : 0 < p)
    (hl : 0 < l) (hu : l ≤ u) {b : ℝ}
    (hχ : ∀ x ∈ Ioc l u, b ≤ ward m p x / x) :
    b*p^2 * (log u - log l) ≤ π * S0 m := by
  have hz : (0:ℝ) ∉ uIcc l u := by simp [uIcc_of_le hu, not_le.mpr hl]
  have hi : IntegrableOn (fun x : ℝ => b*p^2*(1/x)) (Ioc l u) volume := by
    have h' : ContinuousOn (fun x : ℝ => 1/x) (Icc l u) :=
      continuousOn_const.div continuousOn_id (fun _ hx => (hl.trans_le hx.1).ne')
    exact (h'.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _
  have hsub : Ioc l u ⊆ Ioi (0:ℝ) := fun _ hx => hl.trans hx.1
  have hj : IntegrableOn (chi m) (Ioi 0) volume := h.chi_int
  rw [← h.sum_rule, ← log_div (hl.trans_le hu).ne' hl.ne', ← integral_one_div hz,
    intervalIntegral.integral_of_le hu, ← integral_const_mul]
  apply le_trans _ (integral_mono_measure (Measure.restrict_mono hsub le_rfl)
    (.of_forall fun _ => chi_nonneg h _) hj)
  apply setIntegral_mono_on hi (hj.mono_set hsub) measurableSet_Ioc
  intro x hx
  have hx' := hl.trans hx.1
  have hh := hχ x hx
  unfold ward at hh
  field_simp at hh ⊢
  linarith

def cutoff (p : ℝ) := p*ell p^3

lemma cutoff_pos (hp : 0 < p) (hp' : p ≤ 1) : p ≤ cutoff p :=
  le_mul_of_one_le_right hp.le (one_le_pow₀ (ell_one hp' hp))

lemma cutoff_zero : Tendsto cutoff (𝓝[>] 0) (𝓝 0) := log_power 3

lemma cutoff_ratio (δ : ℝ) :
    Tendsto (fun p => (log δ - log (cutoff p)) / log (1/p)) (𝓝[>] 0) (𝓝 1) := by
  have h₀ := ell_top.const_div_atTop (log δ)
  have h₁ := ell_top.const_div_atTop 1
  have h₂ := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ell_top).const_mul 3
  have ht := (((h₀.add_const 1).sub h₁).sub h₂).div (h₁.const_sub 1) (by norm_num)
  norm_num at ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with p hp
  have he : 0 < ell p := lt_of_lt_of_le zero_lt_one (ell_one hp.2.le hp.1)
  have he' : log p ≠ 0 := (log_neg hp.1 hp.2).ne
  simp only [Pi.div_apply,cutoff,log_mul hp.1.ne' (by positivity : ell p^3 ≠ 0),
    log_pow, one_div, log_inv]
  push_cast
  have hne : 1-1/ell p ≠ 0 := by
    have h : 1 < ell p := by unfold ell; linarith [log_neg hp.1 hp.2]
    exact (sub_pos.mpr ((div_lt_one he).mpr h)).ne'
  rw [one_div] at hne
  rw [div_eq_div_iff hne (neg_ne_zero.mpr he')]
  field_simp
  unfold ell
  ring

lemma cutoff_in_cone (ha : 0 < a) :
    ∀ᶠ p in 𝓝[>] (0:ℝ), p ≤ a*width p ∧ p ≤ a*cutoff p := by
  filter_upwards [Ioo_mem_nhdsGT one_pos,ell_top.eventually (eventually_ge_atTop (1/a))]
    with p hp he
  have h := ell_one hp.2.le hp.1
  have hh (n : ℕ) : p ≤ a*(p*ell p^(n+1)) := by
    have h₁ := (div_le_iff₀ ha).mp (he.trans
      (le_self_pow₀ h (Nat.succ_ne_zero n)))
    calc
      p ≤ (ell p ^ (n+1) * a)*p := le_mul_of_one_le_left hp.1.le h₁
      _ = _ := by ring
  exact ⟨hh 1,hh 2⟩

lemma cone_error (hK : 0 < K) (hp : 0 < p) (hp' : p ≤ 1)
    (hl : cutoff p ≤ ν) (hu : ν ≤ 1) :
    K*p^2*ell ν^4 / ν / ν ≤ K / ell p^2 := by
  have hh := (cutoff_pos hp hp').trans hl
  have hn := hp.trans_le hh
  have h₁ := ell_one hu hn
  have h₂ := ell_anti hp hh
  have he : 0 < ell p := by linarith
  calc
    _ ≤ K*p^2*ell p^4 / cutoff p / cutoff p := by
      have := hp.trans_le (cutoff_pos hp hp')
      gcongr
    _ = _ := by unfold cutoff; field_simp

lemma uniform_slope (ha : 0 < a) (hK : 0 < K) (h : Spatial μ s a K)
    (hb : BM4 μ 0) (hl : l < liminf (fun ν => F μ 0 ν / ν) (𝓝[>] 0)) :
    ∃ δ, 0 < δ ∧ ∀ᶠ p in 𝓝[>] (0:ℝ), ∀ ν ∈ Ioc (cutoff p) δ,
      l ≤ ward (s p) p ν / ν := by
  obtain ⟨b,hlb,hb'⟩ := exists_between hl
  have hg := eventually_lt_of_lt_liminf hb' hb.limits.2.2.2
  obtain ⟨d,hd,hd'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.and hg)
  change 0 < d at hd
  refine ⟨min 1 (d/2),by positivity,?_⟩
  have ht : Tendsto (fun p => K / ell p ^ 2) (𝓝[>] 0) (𝓝 0) :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp ell_top).const_div_atTop K
  filter_upwards [cutoff_in_cone ha,Ioo_mem_nhdsGT one_pos,
    ht.eventually_lt_const (sub_pos.mpr hlb)] with p hc hp hε
  intro ν hν
  have hν' := (hp.1.trans_le (cutoff_pos hp.1 hp.2.le)).trans hν.1
  have hh := hd' (show ν ∈ Ioo (0:ℝ) d from
    ⟨hν',lt_of_le_of_lt (le_min_iff.mp hν.2).2 (by linarith)⟩)
  have hz := (hh.1 p (by rw [abs_of_pos hp.1]; exact hc.2.trans (mul_le_mul_of_nonneg_left hν.1.le ha.le))).2
  rw [response_pos μ s _ hp.1] at hz
  have hu := (div_le_div_of_nonneg_right hz hν'.le).trans
    (cone_error hK hp.1 hp.2.le hν.1.le (le_min_iff.mp hν.2).1)
  rw [show |ward (s p) p ν - F μ 0 ν|/ν = |ward (s p) p ν/ν - F μ 0 ν/ν| by
    rw [← sub_div, abs_div,abs_of_pos hν']] at hu
  linarith [(abs_le.mp hu).1,hh.2]

theorem structure_liminf (hs : Densities s) (ha : 0 < a) (hK : 0 < K) (h : Spatial μ s a K)
    (hb : BM4 μ 0) :
    (↑(liminf (fun ν => F μ 0 ν / ν) (𝓝[>] 0) / π) : EReal) ≤
      liminf (fun p : ℝ => (↑(S0 (s p)/(p^2 * log (1/p))) : EReal)) (𝓝[>] 0) := by
  refine ereal_lower (fun c hc => ?_)
  obtain ⟨l,hl,hl'⟩ := exists_between ((lt_div_iff₀ pi_pos).mp hc)
  obtain ⟨δ,hδ,hg⟩ := uniform_slope ha hK h hb hl'
  have ht := (cutoff_ratio δ).const_mul (l/π)
  rw [mul_one] at ht
  filter_upwards [hg,Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1),cutoff_zero.eventually_lt_const hδ,
    ht.eventually_const_lt ((lt_div_iff₀ pi_pos).mpr hl)] with p hh hp hcut ht'
  have he := equal_lower (hs p ⟨hp.1,hp.2.le⟩) hp.1
    (hp.1.trans_le (cutoff_pos hp.1 hp.2.le)) hcut.le hh
  have hn := hp.1
  have ht'' := log_pos ((lt_div_iff₀ hn).mpr (by linarith [hp.2] : 1*p < 1))
  refine ht'.le.trans ?_
  field_simp
  linarith

end Pinch
