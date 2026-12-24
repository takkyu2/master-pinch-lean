module

public import Pinch.Increment

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

/-!
This module propagates an upper bound from a moving momentum path back to
the zero-momentum optical axis by inducting downward from higher frequencies.
-/

variable {Y : ℝ → ℝ → ℝ} {s : ℝ → Measure ℝ} {J P : ℝ → ℝ}
variable {a B C d δ T K M ν v p : ℝ}

def Anchor (Y : ℝ → ℝ → ℝ) :=
  ∃ (C : ℝ) (P : ℝ → ℝ), 0 < C ∧ Tendsto (fun ν => P ν / ν) (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ ν in 𝓝[>] (0:ℝ), 0 ≤ P ν ∧
      Y ν (P ν) ≤ C*ν + (2/64^2)*Y (64*ν) (P ν)

def UniformSlope (Y : ℝ → ℝ → ℝ) :=
  ∃ d M K : ℝ, 0 < d ∧ d ≤ 1 ∧ 0 < M ∧ 0 < K ∧
    ∀ᶠ ν in 𝓝[>] (0:ℝ), ∀ p ∈ Icc (0:ℝ) d,
      0 ≤ Y ν p ∧ Y ν p ≤ M*(ν+p) ∧ |Y ν p - Y ν 0| ≤ K*p^2/ν

def WithinCone (Y : ℝ → ℝ → ℝ) (a T ν : ℝ) :=
  ∀ p ∈ Icc (0:ℝ) (a*ν), Y ν p ≤ T*ν

lemma bulk_mono (hs : Densities s) (hd : d ≤ 1)
    (hn : 0 < ν) (hv : ν ≤ v)
    (h₁ : Tendsto (fun p => ward (s p) p ν) (𝓝[>] 0) (𝓝 (J ν)))
    (h₂ : Tendsto (fun p => ward (s p) p v) (𝓝[>] 0) (𝓝 (J v)))
    (hp : p ∈ Icc 0 d) : bulkF s J ν p ≤ bulkF s J v p := by
  rcases hp.1.eq_or_lt with he|hp'
  · subst p
    rw [bulk_zero,bulk_zero]
    refine le_of_tendsto_of_tendsto h₁ h₂ ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
    exact (hs x ⟨hx.1,hx.2.le⟩).mono hx.1.ne' hn hv
  rw [bulk_pos _ _ _ hp',bulk_pos _ _ _ hp']
  exact (hs p ⟨hp',hp.2.trans hd⟩).mono hp'.ne' hn hv

lemma spread (ha : 0 < a) (ha' : a ≤ 1) (ht : 0 < T) (hd : 0 < δ) (ht' : 64*B/δ ≤ T)
    (_hB : 0 < B) (hn : 0 < ν) (hu : ∀ p ∈ Icc 0 d, Y ν p ≤ B)
    (hY : ∀ v ∈ Ico (2*ν) δ, ∀ p ∈ Icc 0 d, Y ν p ≤ Y v p)
    (hi : ∀ v ∈ Ico (2*ν) δ, WithinCone Y a T v) (hp : p ∈ Icc 0 d) :
    Y ν p ≤ 2*T/a * (ν+p) := by
  let v := max (2*ν) (p/a)
  have hv : 2*ν ≤ v := le_max_left _ _
  have hv' : p/a ≤ v := le_max_right _ _
  have hlo : T*v ≤ 2*T/a*(ν+p) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    have h₀ : v*a ≤ 2*(ν+p) := by
      unfold v
      rw [max_mul_of_nonneg _ _ ha.le,mul_comm (p/a),mul_div_cancel₀ _ ha.ne']
      exact max_le (by nlinarith [hp.1]) (by linarith [hp.1])
    nlinarith [mul_le_mul_of_nonneg_left h₀ ht.le]
  refine le_trans (b:=T*v) ?_ hlo
  rcases le_or_gt δ v with hv₀|hv₀
  · have h := (div_le_iff₀ hd).mp ht'
    exact (hu p hp).trans (by nlinarith)
  · exact (hY v ⟨hv,hv₀⟩ p hp).trans
      (hi v ⟨hv,hv₀⟩ p ⟨hp.1,by rw [mul_comm]; exact (div_le_iff₀ ha).mp hv'⟩)

lemma narrow_error (ha : 0 < a) (hk : 0 < K) (hka : 16*K*a ≤ 1)
    (hn : 0 < ν) (ht : 0 < T) (hp : p ∈ Icc 0 (a*ν)) :
    K*(2*T/a*p^2/ν) ≤ T*ν/8 := by
  calc
    _ ≤ K*(2*T/a*(a*ν)^2/ν) := by have := hp.1; have := hp.2; gcongr
    _ = 16*K*a*(T*ν/8) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hka

lemma cone_step (ha : 0 < a) (ha' : a ≤ 1) (hka : 16*axisCost d*a ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 1) (hB : 0 < B) (ht : 0 < T) (htb : B ≤ T) (htc : 8*C ≤ T)
    (hn : 0 < ν) (hn' : ν ≤ d)
    (hr : ∀ x ∈ Icc (0:ℝ) d, 0 ≤ Y ν x ∧ Y ν x ≤ 2*T/a*(ν+x))
    (haY : ∀ R, 0 < R → ShortApprox Y d B ν R)
    (hp : P ν ∈ Icc 0 (a*ν)) (hp' : Y ν (P ν) ≤ C*ν + (2/64^2)*Y (64*ν) (P ν))
    (hi : WithinCone Y a T (64*ν)) : WithinCone Y a T ν := by
  have hM : B ≤ 2*T/a := (le_div_iff₀ ha).mpr (by nlinarith)
  have hz (p : ℝ) (h : p ∈ Icc 0 (a*ν)) : |Y ν p - Y ν 0| ≤ T*ν/8 := by
    have hp₁ : p ∈ Icc 0 d :=
      ⟨h.1,h.2.trans ((mul_le_of_le_one_left hn.le ha').trans hn')⟩
    exact (logFree_change hd hd' hB hM hn (hn'.trans hd') hr haY hp₁).trans
      (narrow_error ha (axisCost_pos d) hka hn ht h)
  have hu := hi (P ν) ⟨hp.1,hp.2.trans (by nlinarith)⟩
  intro x hx
  linarith [(abs_le.mp (hz _ hp)).1,(abs_le.mp (hz x hx)).2,
    mul_le_mul_of_nonneg_right htc hn.le,mul_pos ht hn]

lemma narrow (hs : Densities s) (ha : 0 < a) (ha' : a ≤ 1) (hka : 16*axisCost d*a ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 1) (hB : 0 < B) (ht : 0 < T) (htb : B ≤ T) (htc : 8*C ≤ T)
    (he : 0 < δ) (he' : δ ≤ d) (ht' : 64*B/δ ≤ T)
    (hu : ∀ ν ∈ Ioo (0:ℝ) δ,
      (∀ p ∈ Icc (0:ℝ) d, 0 ≤ bulkF s J ν p ∧ bulkF s J ν p ≤ B) ∧
      Tendsto (fun p => ward (s p) p ν) (𝓝[>] 0) (𝓝 (J ν)) ∧
      ∀ R, 0 < R → ShortApprox (bulkF s J) d B ν R)
    (hp : ∀ ν ∈ Ioo (0:ℝ) δ, P ν ∈ Icc 0 (a*ν) ∧
      bulkF s J ν (P ν) ≤ C*ν + (2/64^2)*bulkF s J (64*ν) (P ν)) :
    ∀ ν ∈ Ioo (0:ℝ) δ, WithinCone (bulkF s J) a T ν := by
  have H (n : ℕ) : ∀ ν ∈ Ioo (0:ℝ) δ, δ ≤ 2^n*ν → WithinCone (bulkF s J) a T ν := by
    induction n with
    | zero => intro ν hn h; simp at h; exact (hn.2.not_ge h).elim
    | succ n ih =>
      intro ν hn h
      have hn' := hn.2.le.trans he'
      have hn₀ := hn.1
      obtain ⟨hb,haxis,happrox⟩ := hu ν hn
      rcases le_or_gt δ (64*ν) with h₀|h₀
      · intro x hx
        have hx' : x ∈ Icc 0 d :=
          ⟨hx.1,hx.2.trans ((mul_le_of_le_one_left hn₀.le ha').trans hn')⟩
        exact (hb x hx').2.trans (by nlinarith [(div_le_iff₀ he).mp ht'])
      have hv (v : ℝ) (hv : v ∈ Ico (2*ν) δ) : v ∈ Ioo (0:ℝ) δ :=
        ⟨by linarith [hv.1],hv.2⟩
      have hh (v : ℝ) (hv' : v ∈ Ico (2*ν) δ) : WithinCone (bulkF s J) a T v := by
        rw [pow_succ,mul_assoc] at h
        exact ih v (hv v hv') (h.trans (mul_le_mul_of_nonneg_left hv'.1 (by positivity)))
      refine cone_step ha ha' hka hd hd' hB ht htb htc hn₀ hn' ?_ happrox (hp ν hn).1
        (hp ν hn).2 (hh _ ⟨by linarith,h₀⟩)
      intro p hp'
      exact ⟨(hb p hp').1,spread ha ha' ht he ht' hB hn₀ (fun x hx => (hb x hx).2)
        (fun v hv' _ hx => bulk_mono hs hd' hn₀ (by linarith [hv'.1])
          haxis (hu v (hv v hv')).2.1 hx) hh hp'⟩
  intro ν hn
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (δ/ν) (by norm_num : (1:ℝ) < 2)
  exact H n ν hn ((div_lt_iff₀ hn.1).mp h).le

theorem AxisSystem.propagate (hs : AxisSystem s J) (ha₀ : Anchor (bulkF s J)) :
    UniformSlope (bulkF s J) := by
  obtain ⟨hs,d,B,hd,hd',hB,hh⟩ := hs
  obtain ⟨C,P,hC,hpt,hp⟩ := ha₀
  let a := min 1 (1/(16*axisCost d))
  have hk := axisCost_pos d
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := min_le_left ..
  have hka : 16*axisCost d*a ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨δ,he,hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hh.and (hp.and ((hpt.eventually (gt_mem_nhds ha)).and
      (Ioo_mem_nhdsGT hd : ∀ᶠ ν in 𝓝[>] (0:ℝ), ν ∈ Ioo 0 d))))
  change 0 < δ at he
  have he' : δ ≤ d := by
    by_contra! h
    exact (lt_irrefl d) (hδ (show d ∈ Ioo (0:ℝ) δ from ⟨hd,h⟩)).2.2.2.2
  let T := max B (max (8*C) (64*B/δ))
  have htb : B ≤ T := le_max_left _ _
  have htc : 8*C ≤ T := (le_max_left ..).trans (le_max_right ..)
  have ht' : 64*B/δ ≤ T := (le_max_right ..).trans (le_max_right ..)
  have ht := hB.trans_le htb
  have H : ∀ ν ∈ Ioo (0:ℝ) δ, WithinCone (bulkF s J) a T ν := by
    refine narrow (P:=P) hs ha ha' hka hd hd' hB ht htb htc he he' ht'
      (fun ν hn => (hδ hn).1) ?_
    intro ν hn
    obtain ⟨_,⟨h₁,h₂⟩,h₃,_⟩ := hδ hn
    exact ⟨⟨h₁,((div_lt_iff₀ hn.1).mp h₃).le⟩,h₂⟩
  let M := 2*T/a
  have hm : B ≤ M := (le_div_iff₀ ha).mpr (by nlinarith)
  have hm₀ := hB.trans_le hm
  refine ⟨d,M,axisCost d*M,hd,hd',hm₀,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT he] with ν hn
  obtain ⟨hb,ht₀,hq⟩ := (hδ hn).1
  have hν := hn.1
  have hv (v : ℝ) (hv : v ∈ Ico (2*ν) δ) : v ∈ Ioo (0:ℝ) δ :=
    ⟨by linarith [hv.1],hv.2⟩
  have hu (p : ℝ) (hp : p ∈ Icc 0 d) :
      0 ≤ bulkF s J ν p ∧ bulkF s J ν p ≤ M*(ν+p) :=
    ⟨(hb p hp).1,spread ha ha' ht he ht' hB hν (fun x hx => (hb x hx).2)
      (fun v hv' _ hx => bulk_mono hs hd' hν (by linarith [hv'.1])
        ht₀ (hδ (hv v hv')).1.2.1 hx) (fun v hv' => H v (hv v hv')) hp⟩
  intro p hp
  refine ⟨(hu p hp).1,(hu p hp).2,?_⟩
  exact (logFree_change hd hd' hB hm hν (hn.2.le.trans (he'.trans hd')) hu hq hp).trans_eq
    (by ring)

end Pinch
