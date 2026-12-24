module

public import Pinch.Local

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {μ : Measure ℝ} {s : ℝ → Measure ℝ} {a A C B T ν v p δ : ℝ}

def Good (μ : Measure ℝ) (s : ℝ → Measure ℝ) (a A C ν : ℝ) :=
  0 < ν ∧ ν ≤ 1 ∧ a*ν ≤ 1 ∧ F μ 0 ν ≤ C*ν ∧ OnDisk μ s a A ν

def Controls (μ : Measure ℝ) (s : ℝ → Measure ℝ) (a T ν : ℝ) :=
  ∀ q : ℝ, |q| ≤ a*ν → |response μ s ν q| ≤ T * width ν

lemma good_eventually (ha : 0 < a) (hd : LocalDisk μ s a A)
    (hc : ∀ᶠ ν in 𝓝[>] (0:ℝ), F μ 0 ν / ν ≤ C) :
    ∀ᶠ ν in 𝓝[>] (0:ℝ), Good μ s a A C ν := by
  filter_upwards [hd,hc,Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
    Ioo_mem_nhdsGT (show 0 < 1/a by positivity)] with ν h₁ h₂ h₃ h₄
  exact ⟨h₃.1,h₃.2.le,by rw [mul_comm]; exact ((lt_div_iff₀ ha).mp h₄.2).le,
    (div_le_iff₀ h₃.1).mp h₂,h₁⟩

lemma step_arith (ha : 0 < a) (ht : 0 < T) (hn : 0 < ν) (hp : |p| ≤ a*ν)
    (hv : ν ≤ v) (hv' : v ≤ 1) (hb : 2*cost*width ν ≤ v) :
    cost * T * (p/a)^2 * ell v ^ 4 / v ≤ T/2 * width ν := by
  have h₁ : (p/a)^2 ≤ ν^2 := by
    rw [← sq_abs,abs_div,abs_of_pos ha]
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ ha).mpr (by rwa [mul_comm])) 2
  have h₂ := pow_le_pow_left₀ (zero_le_one.trans (ell_one hv' (hn.trans_le hv)))
    (ell_anti hn hv) 4
  have hw := hn.trans_le (width_lo hn (hv.trans hv'))
  have hcost := cost_pos
  rw [div_le_iff₀ (hn.trans_le hv)]
  calc
    _ ≤ cost * T * ν^2 * ell ν ^ 4 := by gcongr
    _ = T/2 * width ν * (2*cost * width ν) := by unfold width; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

lemma step (hs : Densities s) (ha : 0 < a) (hA : 0 < A) (ht : A ≤ T)
    (hn : Good μ s a A C ν) (hv : Good μ s a A C v) (hle : ν ≤ v)
    (hb : 2*cost*width ν ≤ v) (hc : C*v ≤ T/2*width ν)
    (hu : Controls μ s a T v) (hc' : 0 < C) : Controls μ s a T ν := by
  obtain ⟨hn,hn',hn₁,hf₀,_⟩ := hn
  obtain ⟨hv,hv',_,hf,hd⟩ := hv
  have ht' := hA.trans_le ht
  intro p hp
  rw [abs_of_nonneg (response_nonneg hs μ hn (hp.trans hn₁))]
  rcases eq_or_ne p 0 with h|hne
  · rw [h,response_zero]
    have h' := hf₀.trans ((mul_le_mul_of_nonneg_left hle hc'.le).trans hc)
    nlinarith [hn.trans_le (width_lo hn hn')]
  · have hp' := hp.trans (mul_le_mul_of_nonneg_left hle ha.le)
    have h := (le_abs_self _).trans ((hd.sharp ha hA hv hv' ht hu hp').trans
      (step_arith ha ht' hn hp hle hv' hb))
    exact (response_mono hs μ hne (hp.trans hn₁) hn hle).trans (by linarith)

lemma base_step (ha : 0 < a) (hA : 0 < A) (hd : 0 < δ) (ht : A/δ^4 ≤ T)
    (hn : Good μ s a A C ν) (hle : δ ≤ ν) : Controls μ s a T ν := by
  intro p hp
  obtain ⟨hn,hn',_,_,h⟩ := hn
  refine (h.rough ha hn hp).trans ?_
  calc
    _ = A/ν^4 * ν := by field_simp
    _ ≤ A/δ^4 * ν := by gcongr
    _ ≤ T * width ν := mul_le_mul ht (width_lo hn hn') hn.le ((by positivity : 0 ≤ A/δ^4).trans ht)

lemma boost (hs : Densities s) (ha : 0 < a) (hA : 0 < A) (hc : 0 < C)
    (hg : ∀ᶠ ν in 𝓝[>] (0:ℝ), Good μ s a A C ν) :
    ∃ T : ℝ, A ≤ T ∧ ∀ᶠ ν in 𝓝[>] (0:ℝ), Controls μ s a T ν := by
  let B := max 2 (2*cost)
  have hb : 2 ≤ B := le_max_left _ _
  have hb' : 2*cost ≤ B := le_max_right _ _
  have hb₀ : 0 < B := by linarith
  have hh : Tendsto (fun ν => B*width ν) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (tendsto_nhdsWithin_iff.mp width_zero).1.const_mul B
    · exact (tendsto_nhdsWithin_iff.mp width_zero).2.mono fun _ h => mul_pos hb₀ h
  obtain ⟨δ,hδ,hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hh.eventually hg)
  change 0 < δ at hδ
  let T := max A (max (2*C*B) (A/δ^4))
  have ht : A ≤ T := le_max_left _ _
  have ht₁ : 2*C*B ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have ht₂ : A/δ^4 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have H (n : ℕ) : ∀ ν, Good μ s a A C ν → δ ≤ 2^n*ν → Controls μ s a T ν := by
    induction n with
    | zero =>
      intro ν hn hle
      exact base_step ha hA hδ ht₂ hn (by simpa using hle)
    | succ n ih =>
      intro ν hn hle
      rcases le_or_gt δ ν with hv|hv
      · exact base_step ha hA hδ ht₂ hn hv
      have hv' : Good μ s a A C (B * width ν) := hδ' ⟨hn.1,hv⟩
      have hw := width_lo hn.1 hn.2.1
      have hw' := hn.1.trans_le hw
      have hle₂ := mul_le_mul hb hw hn.1.le hb₀.le
      refine step hs ha hA ht hn hv' (by linarith [hn.1])
        (mul_le_mul_of_nonneg_right hb' hw'.le) ?_ (ih _ hv' ?_) hc
      · linarith [mul_le_mul_of_nonneg_right ht₁ hw'.le]
      · rw [pow_succ, mul_assoc] at hle
        exact hle.trans (mul_le_mul_of_nonneg_left hle₂ (by positivity))
  refine ⟨T,ht,hg.mono fun ν hn => ?_⟩
  obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt (δ/ν) (by norm_num : (1:ℝ)<2)
  exact H n ν hn ((div_lt_iff₀ hn.1).mp hn').le

theorem locality (hs : Densities s) (ha : 0 < a) (hA : 0 < A) (hd : LocalDisk μ s a A)
    (hc : 0 < C) (hu : ∀ᶠ ν in 𝓝[>] (0:ℝ), F μ 0 ν / ν ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ ν in 𝓝[>] (0:ℝ), ∀ p : ℝ, |p| ≤ a*ν →
      |response μ s ν p| ≤ K * ν * ell ν ^ 2 ∧
      |response μ s ν p - F μ 0 ν| ≤ K * p^2 * ell ν ^ 4 / ν := by
  have hg := good_eventually ha hd hu
  obtain ⟨T,hT,h⟩ := boost hs ha hA hc hg
  let K := max T (cost*T/a^2)
  have ht : T ≤ K := le_max_left ..
  have hk : cost*T/a^2 ≤ K := le_max_right ..
  refine ⟨K,(hA.trans_le hT).trans_le ht,?_⟩
  filter_upwards [hg,h] with ν hn hh
  obtain ⟨hn,hn',_,_,hf⟩ := hn
  intro p hp
  constructor
  · refine (hh p hp).trans ?_
    rw [width,← mul_assoc]
    gcongr
  · refine (hf.sharp ha hA hn hn' hT hh hp).trans ?_
    rw [show cost*T*(p/a)^2 = cost*T/a^2*p^2 by ring]
    gcongr

end Pinch
