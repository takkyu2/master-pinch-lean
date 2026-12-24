module

public import Pinch.Adjacent

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {T P : ℕ → ℝ} {i : ℝ → ℕ} {f : ℕ → ℝ} {μ : Measure ℝ} {t x y a σ : ℝ}

/-- Sampling index selecting the most recent observation time T (i t) ≤ t with asymptotically vanishing relative delay. -/
structure FineGrid (T : ℕ → ℝ) (i : ℝ → ℕ) : Prop where
  top : Tendsto T atTop atTop
  advance : Tendsto i atTop atTop
  hit : ∀ n, i (T n) = n
  span : ∀ᶠ t : ℝ in atTop, 0 < t ∧ t/2 ≤ T (i t) ∧ T (i t) ≤ t
  asymptotic : Tendsto (fun t => T (i t)/t) atTop (𝓝 1)

lemma fineGrid_exists (hs : StrictMono T) (ht : Tendsto T atTop atTop)
    (hc : Tendsto (fun n => T (n+1)/T n) atTop (𝓝 1)) : ∃ i, FineGrid T i := by
  have cover (t : ℝ) : ∃ n, t < T (n+1) := by
    obtain ⟨n,hn⟩ := (ht.eventually (eventually_gt_atTop t)).exists
    exact ⟨n,hn.trans (hs (Nat.lt_succ_self _))⟩
  let i := fun t => Nat.find (cover t)
  have h₁ (t) : t < T (i t + 1) := Nat.find_spec (cover t)
  have h₂ (t) (n : ℕ) (h : n < i t) : T (n+1) ≤ t :=
    le_of_not_gt (Nat.find_min (cover t) h)
  have h₃ (t) (h : T 0 ≤ t) : T (i t) ≤ t := by
    cases he : i t with
    | zero => exact h
    | succ n => exact h₂ t n (by omega)
  have hi : Tendsto i atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (T n)] with t ht
    have h := hs.lt_iff_lt.mp (ht.trans_lt (h₁ t))
    omega
  have hx (n) : i (T n) = n := by
    have h := hs.le_iff_le.mp (h₃ _ (hs.monotone (Nat.zero_le n)))
    have h' := hs.lt_iff_lt.mp (h₁ (T n))
    omega
  have hl : Tendsto (fun t => T (i t)/t) atTop (𝓝 1) := by
    have hq : Tendsto (fun t => T (i t)/T (i t+1)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (hc.comp hi).inv₀ one_ne_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hq tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ),
        (ht.comp hi).eventually (eventually_gt_atTop (0:ℝ))] with t h h'
      exact div_le_div_of_nonneg_left h'.le h (h₁ t).le
    filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (T 0)] with t h h'
    exact (div_le_one h).mpr (h₃ _ h')
  refine ⟨i,ht,hi,hx,?_,hl⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (T 0),
    hl.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with t h h' h''
  exact ⟨h,by linarith [(lt_div_iff₀ h).mp h''],h₃ t h'⟩

lemma FineGrid.path (h : FineGrid T i) (hp : ∀ᶠ n in atTop, 0 < P n)
    (ht : Tendsto (fun n => P n*T n) atTop (𝓝 0)) :
    LongWave (fun t => P (i t)) := by
  have hh := h.advance.eventually hp
  refine ⟨hh,squeeze_zero' ?_ ?_ (show Tendsto (fun t => P (i t)*T (i t)*2) atTop (𝓝 0) by
    simpa [Function.comp_def] using (ht.comp h.advance).mul_const 2)⟩
  · filter_upwards [hh,h.span] with t hp ht
    exact mul_nonneg hp.le ht.1.le
  filter_upwards [hh,h.span] with t hp ht
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [ht.2.1]) hp.le

lemma FineGrid.limit (h : FineGrid T i) :
    Tendsto (fun t => f (i t)) atTop (𝓝 σ) ↔ Tendsto f atTop (𝓝 σ) :=
  ⟨fun hl => by simpa [Function.comp_def,h.hit] using hl.comp h.top,
    fun hl => hl.comp h.advance⟩

lemma FineGrid.bounds (h : FineGrid T i) :
    LateBounds (fun t => f (i t)) ↔
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop, c ≤ f n ∧ f n ≤ C := by
  constructor
  · rintro ⟨c,C,hc,hC,hf⟩
    exact ⟨c,C,hc,hC,by simpa [h.hit] using h.top.eventually hf⟩
  rintro ⟨c,C,hc,hC,hf⟩
  exact ⟨c,C,hc,hC,h.advance.eventually hf⟩

end Pinch
