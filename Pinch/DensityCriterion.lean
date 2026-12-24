module

public import Pinch.TwoDilations

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {j : Measure ℝ} {K a b σ τ : ℝ} {s : ℝ → Measure ℝ} {P Q : ℝ → ℝ}

lemma SquareLimit.upper_of_ratio (hs : SquareLimit s j K) (hp : LongWave P) (ha : 1 < a)
    (h : Tendsto (densityRatio (positiveAxis s) P a) atTop (𝓝 σ)) :
    UpperAt (fun r => (K - chi j r)/r) := by
  have hu := (bounded_of_limit (time_inv.mp h)).congr (ratio_moving hs.axisSystem.1 hp ha).symm
  simpa only [bulk_zero] using
    (hs.axisSystem.from_sample hp.fast (ratio_positive ha) hu).upper

theorem SquareLimit.single_limit (hs : SquareLimit s j K) (hp : LongWave P) (ha : 1 < a)
    (h : Tendsto (fun r => (K - chi j r)/r) (𝓝[>] 0) (𝓝 σ)) :
    Tendsto (densityRatio (positiveAxis s) P a) atTop (𝓝 σ) := by
  have hu := bounded_of_limit h
  have hr := (hs.regular hu).1.ratio_limit ha (hs.strong h)
  exact (close_limit (hs.ratio_comparison hp ha hu)).mpr hr

/-- The two measurement paths can even be different. Each time difference
still holds the momentum fixed. The limiting constants need not be identified
before applying the theorem. -/
theorem SquareLimit.two_ratios (hs : SquareLimit s j K) (hp : LongWave P) (hq : LongWave Q)
    (ha : 1 < a) (hb : 1 < b) (hi : Irrational (log a/log b))
    (h : Tendsto (densityRatio (positiveAxis s) P a) atTop (𝓝 σ))
    (h' : Tendsto (densityRatio (positiveAxis s) Q b) atTop (𝓝 τ)) :
    σ = τ ∧ Tendsto (fun r => (K - chi j r)/r) (𝓝[>] 0) (𝓝 σ) := by
  have hu := hs.upper_of_ratio hp ha h
  have hr := (close_limit (hs.ratio_comparison hp ha hu)).mp h
  have hr' := (close_limit (hs.ratio_comparison hq hb hu)).mp h'
  obtain ⟨he,hl⟩ := (hs.regular hu).1.two_limits ha hb hi hr hr'
  exact ⟨he,(hs.opt_iff hu).mpr hl⟩

theorem SquareLimit.two_three (hs : SquareLimit s j K) (hp : LongWave P) :
    Tendsto (fun r => (K - chi j r)/r) (𝓝[>] 0) (𝓝 σ) ↔
    Tendsto (densityRatio (positiveAxis s) P 2) atTop (𝓝 σ) ∧
    Tendsto (densityRatio (positiveAxis s) P 3) atTop (𝓝 σ) := by
  have h₂ : (1:ℝ) < 2 := by norm_num
  have h₃ : (1:ℝ) < 3 := by norm_num
  exact ⟨fun h => ⟨hs.single_limit hp h₂ h,hs.single_limit hp h₃ h⟩,fun h =>
    (hs.two_ratios hp hp h₂ h₃ irrational_two_three h.1 h.2).2⟩

end Pinch
