module

public import Pinch.Band
public import Pinch.UV

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

/-- Pushforward of Lebesgue measure on (0, 1] onto a discrete set of positive energies,
used to construct the dyadic and reciprocal-integer atomic examples. -/
def rounded (q : ℝ → ℝ) := (volume.restrict (Ioc (0:ℝ) 1)).map q
def dyad (x : ℝ) := (2:ℝ) ^ ⌊logb 2 x⌋
def recip (x : ℝ) := (⌊x⁻¹⌋₊ : ℝ)⁻¹

variable {q : ℝ → ℝ} {x r : ℝ}

lemma rounded_set (hm : Measurable q) {s : Set ℝ} (hs : MeasurableSet s) :
    (rounded q).real s = volume.real ((q ⁻¹' s) ∩ Ioc 0 1) := by
  rw [rounded,measureReal_def,Measure.map_apply hm hs,Measure.restrict_apply (hm hs),
    measureReal_def]

lemma rounded_optical (hm : Measurable q) (hp : ∀ x ∈ Ioc (0:ℝ) 1, 0 < q x) :
    Optical (rounded q) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  unfold rounded
  refine optical_of_finite ((ae_map_iff hm.aemeasurable measurableSet_Ioi).mpr ?_)
  exact (ae_restrict_mem measurableSet_Ioc).mono hp

lemma rounded_countable (hm : Measurable q) {s : Set ℝ} (hs : s.Countable)
    (h : ∀ x, q x ∈ s) :
    (rounded q).real s = 1 ∧ ¬ rounded q ≪ volume := by
  have h' : q ⁻¹' s = univ := eq_univ_of_forall h
  have hm' : (rounded q).real s = 1 := by
    rw [rounded_set hm hs.measurableSet,h',univ_inter,Real.volume_real_Ioc]
    norm_num
  refine ⟨hm',fun ha => ?_⟩
  rw [measureReal_def,ha (hs.measure_zero volume)] at hm'
  simp at hm'

lemma dyad_meas : Measurable dyad := by
  unfold dyad
  exact measurable_const.pow ((show Measurable (fun x : ℝ => logb 2 x) by
    unfold logb; fun_prop).floor)

lemma dyad_est (hx : 0 < x) : dyad x ≤ x ∧ x < 2 * dyad x := by
  have h := (le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) hx).mp
    (Int.floor_le (logb 2 x))
  have h' := (logb_lt_iff_lt_rpow (by norm_num : (1:ℝ) < 2) hx).mp
    (Int.lt_floor_add_one (logb 2 x))
  rw [rpow_intCast] at h
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),rpow_intCast,rpow_one,mul_comm] at h'
  exact ⟨h,h'⟩

lemma dyad_regular : Optical (rounded dyad) :=
  rounded_optical dyad_meas (fun _ _ => by unfold dyad; positivity)

lemma dyad_pinch : BM4 (rounded dyad) 0 := by
  refine (bands_iff dyad_regular le_rfl).mpr ⟨rfl,1,2,one_pos,by norm_num,?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 from one_pos))] with r hr hr'
  change 0 < r at hr
  change r < 1 at hr'
  unfold mass
  rw [rounded_set dyad_meas measurableSet_Ioc,le_div_iff₀ hr,div_le_iff₀ hr,one_mul]
  constructor
  · calc
      r = volume.real (Ioc 0 r) := by rw [Real.volume_real_Ioc,sub_zero,max_eq_left hr.le]
      _ ≤ _ := by
        apply measureReal_mono _ ((measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top).ne
        intro x hx
        exact ⟨⟨by unfold dyad; positivity, (dyad_est hx.1).1.trans hx.2⟩,hx.1,hx.2.trans hr'.le⟩
  · calc
      _ ≤ volume.real (Ioc 0 (2*r)) := by
        apply measureReal_mono _ measure_Ioc_lt_top.ne
        rintro x ⟨hx,hy⟩
        change dyad x ∈ Ioc 0 r at hx
        exact ⟨hy.1,by linarith [(dyad_est hy.1).2,hx.2]⟩
      _ = _ := by rw [Real.volume_real_Ioc,sub_zero,max_eq_left (by positivity)]

lemma dyad_gap (n : ℕ) :
    rounded dyad (Ioc ((1/2:ℝ)^n) ((3/2)*(1/2:ℝ)^n)) = 0 := by
  rw [rounded, Measure.map_apply dyad_meas measurableSet_Ioc]
  have he : dyad ⁻¹' Ioc ((1/2:ℝ)^n) ((3/2)*(1/2:ℝ)^n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have hh : (1/2:ℝ)^n = 2^(-(n:ℤ)) := by rw [zpow_neg,zpow_natCast,one_div,inv_pow]
    rw [hh] at hx
    change 2^(-(n:ℤ)) < dyad x ∧ dyad x ≤ 3/2 * 2^(-(n:ℤ)) at hx
    have h' : -(n:ℤ) < ⌊logb 2 x⌋ :=
      lt_of_not_ge (fun h => hx.1.not_ge (zpow_le_zpow_right₀ (by norm_num) h))
    have h := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show -(n:ℤ)+1 ≤ ⌊logb 2 x⌋ by omega)
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one] at h
    unfold dyad at hx
    linarith [hx.2,show 0 < (2:ℝ)^(-(n:ℤ)) by positivity]
  rw [he,measure_empty]

lemma recip_meas : Measurable recip := by
  unfold recip
  fun_prop

lemma recip_pos (hx : x ∈ Ioc (0:ℝ) 1) : 0 < recip x := by
  have h := Nat.floor_pos.mpr ((one_le_inv₀ hx.1).mpr hx.2)
  unfold recip
  positivity

lemma recip_regular : Optical (rounded recip) :=
  rounded_optical recip_meas fun _ hx => recip_pos hx

lemma recip_bounds (hr : 0 < r) (_hr' : r < 1) :
    1/(1+r) ≤ mass (rounded recip) r / r ∧ mass (rounded recip) r / r ≤ 1 := by
  rw [mass,rounded_set recip_meas measurableSet_Ioc,le_div_iff₀ hr,div_le_iff₀ hr,one_mul,
    show 1/(1+r)*r = r/(1+r) by ring]
  constructor
  · calc
      _ = volume.real (Ioc 0 (r/(1+r))) := by
        rw [Real.volume_real_Ioc,sub_zero,max_eq_left (by positivity)]
      _ ≤ _ := by
        apply measureReal_mono _ ((measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top).ne
        intro x hx
        have hx' : x ∈ Ioc (0:ℝ) 1 :=
          ⟨hx.1, hx.2.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))⟩
        refine ⟨⟨recip_pos hx',?_⟩,hx'⟩
        change (⌊x⁻¹⌋₊ : ℝ)⁻¹ ≤ r
        have hh := inv_anti₀ hx.1 hx.2
        rw [inv_div,add_div,div_self hr.ne',one_div] at hh
        have h : r⁻¹ ≤ (⌊x⁻¹⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x⁻¹]
        exact (inv_le_comm₀ ((inv_pos.mpr hr).trans_le h) hr).mpr h
  · calc
      _ ≤ volume.real (Ioc 0 r) := by
        apply measureReal_mono _ measure_Ioc_lt_top.ne
        rintro x ⟨hx,hy⟩
        change recip x ∈ Ioc 0 r at hx
        have hp : (0:ℝ) < ⌊x⁻¹⌋₊ := inv_pos.mp (recip_pos hy)
        have ht := inv_anti₀ hp (Nat.floor_le (inv_nonneg.mpr hy.1.le))
        rw [inv_inv] at ht
        exact ⟨hy.1,ht.trans hx.2⟩
      _ = _ := by rw [Real.volume_real_Ioc, sub_zero, max_eq_left hr.le]

lemma recip_cum : Tendsto (fun r => mass (rounded recip) r/r) (𝓝[>] 0) (𝓝 1) := by
  have hb : ∀ᶠ r in 𝓝[>] (0:ℝ), 1/(1+r) ≤ mass (rounded recip) r/r ∧
      mass (rounded recip) r/r ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
      (show (0:ℝ) < 1 from one_pos))] with r hr hr'
    exact recip_bounds hr hr'
  have h : ContinuousAt (fun r : ℝ => 1/(1+r)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
    (hb.mono fun _ hx => hx.1) (hb.mono fun _ hx => hx.2)
  simpa using h.continuousWithinAt (s := Ioi 0) |>.tendsto

lemma dyad_no_slope : ¬ ∃ σ : ℝ,
    Tendsto (fun r => F (rounded dyad) 0 r / r) (𝓝[>] 0) (𝓝 σ) := by
  rintro ⟨σ,hs⟩
  obtain ⟨c,_,hc,_,h⟩ := dyad_pinch
  have hp : 0 < σ := hc.trans_le (ge_of_tendsto hs (h.mono fun _ hh => hh.1))
  have H := all_bands dyad_regular
    (cumulative_limit dyad_regular (slope_limit_iff.mp hs))
    (show (0:ℝ) ≤ 1 by norm_num) (by norm_num : (1:ℝ) < 3/2)
  have t : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num) (by norm_num),.of_forall fun _ => show (0:ℝ) < _ by positivity⟩
  have hz : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 σ) := by
    refine (H.comp t).congr' (.of_forall fun n => ?_)
    simp only [Function.comp_apply,Band,one_mul,measureReal_def,dyad_gap,ENNReal.toReal_zero,zero_div]
  exact hp.ne (tendsto_nhds_unique tendsto_const_nhds hz)

lemma dyad_size (n : ℕ) (hn : 0 < n) :
    (rounded dyad).real {(1/2:ℝ)^n} = (1/2:ℝ)^n := by
  let k : ℤ := -(n:ℤ)
  have hh : (1/2:ℝ)^n = 2^k := by
    unfold k
    rw [zpow_neg,zpow_natCast,one_div,inv_pow]
  have hlt : k + 1 ≤ 0 := by unfold k; omega
  have hu : (2:ℝ)^(k+1) ≤ 1 := by
    simpa only [zpow_zero] using zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) hlt
  rw [hh,rounded_set dyad_meas (measurableSet_singleton _)]
  have he : (dyad ⁻¹' {(2:ℝ)^k}) ∩ Ioc 0 1 = Ico ((2:ℝ)^k) (2^(k+1)) := by
    ext u
    have H (hp : 0 < u) : dyad u = 2^k ↔ u ∈ Ico ((2:ℝ)^k) (2^(k+1)) := by
      rw [dyad, (zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective.eq_iff,
        Int.floor_eq_iff, le_logb_iff_rpow_le (by norm_num) hp,
        logb_lt_iff_lt_rpow (by norm_num) hp, rpow_intCast]
      rw [← Int.cast_one (R := ℝ), ← Int.cast_add, rpow_intCast]
      rfl
    constructor
    · exact fun h => (H h.2.1).mp h.1
    · intro h
      have hp : 0 < u := lt_of_lt_of_le (by positivity) h.1
      exact ⟨(H hp).mpr h,hp,h.2.le.trans hu⟩
  rw [he,volume_real_Ico,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one]
  rw [show (2:ℝ)^k*2-2^k = 2^k by ring, max_eq_left (by positivity)]

lemma recip_size (n : ℕ) (hn : 0 < n) :
    (rounded recip).real {1/(n:ℝ)} = 1/(n:ℝ)-1/(n+1:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [rounded_set recip_meas (measurableSet_singleton _)]
  have he : (recip ⁻¹' {1/(n:ℝ)}) ∩ Ioc 0 1 = Ioc (1/(n+1:ℝ)) (1/(n:ℝ)) := by
    ext u
    have H (hu : 0 < u) : recip u = 1/(n:ℝ) ↔ u ∈ Ioc (1/(n+1:ℝ)) (1/(n:ℝ)) := by
      simp only [recip,one_div,inv_inj,Nat.cast_inj,Nat.floor_eq_iff (inv_nonneg.mpr hu.le),
        mem_Ioc,le_inv_comm₀ hp hu, inv_lt_comm₀ hu (by positivity : (0:ℝ) < n+1)]
      exact and_comm
    constructor
    · exact fun h => (H h.2.1).mp h.1
    · intro h
      have hu : 0 < u := lt_trans (by positivity) h.1
      exact ⟨(H hu).mpr h,hu,h.2.trans ((div_le_iff₀ hp).mpr (by linarith))⟩
  rw [he,volume_real_Ioc,max_eq_left (sub_nonneg.mpr
    (one_div_le_one_div_of_le hp (by linarith)))]

end Pinch
