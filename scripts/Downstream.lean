module

import Solution

/-!
# Downstream client verification

This standalone client imports only `Solution` and checks concrete applications
of the public `Pinch` interface: inferring a moving energy-window law from the
two-ratio density criterion under a logarithmic long-wave path, and specializing
the sampled-grid criterion to equally spaced observation times `n Δ, 2 n Δ, 3 n Δ`.
This file is never imported by any proof module.
-/

open Filter Topology MeasureTheory Real Set Pinch

namespace DownstreamCheck

variable {s : ℝ → Measure ℝ} {j : Measure ℝ} {K σ Δ : ℝ}

/-- Infer the moving energy-window law on `(1 / t, 2 / t]` directly from the
`2`- and `3`-dilation density tests under a logarithmic long-wave condition,
without assuming any optical hypothesis. -/
private theorem moving_window_from_two_ratios {p : ℝ → ℝ} (hs : SquareLimit s j K)
    (hp : ∀ᶠ t in atTop, 0 < p t)
    (ht : Tendsto (fun t => p t * t * log (exp 1 * t) ^ 2) atTop (𝓝 0))
    (h₂ : Tendsto (densityRatio (positiveAxis s) p 2) atTop (𝓝 σ))
    (h₃ : Tendsto (densityRatio (positiveAxis s) p 3) atTop (𝓝 σ)) :
    Tendsto (fun t => (s (p t)).real (Ioc (1 / t) (2 / t)) / p t ^ 2) atTop (𝓝 (σ / π * log 2)) := by
  have hw : LongWave p := by
    refine ⟨hp, squeeze_zero' ?_ ?_ ht⟩
    · filter_upwards [hp, eventually_gt_atTop (0 : ℝ)] with t h h'
      exact mul_nonneg h.le h'.le
    filter_upwards [hp, eventually_ge_atTop (1 : ℝ)] with t h h'
    have hl : 1 ≤ log (exp 1 * t) := by
      simpa using log_le_log (exp_pos 1) (le_mul_of_one_le_right (exp_pos 1).le h')
    exact le_mul_of_one_le_right (mul_nonneg h.le (zero_le_one.trans h')) (one_le_pow₀ hl)
  have h := (two_three_criterion hs hw).mpr ⟨h₂, h₃⟩
  simpa only [div_one] using dynamic_band (u := 1) (v := 2) hs hw h one_pos (by norm_num)

/-- Specialize `sampled_ratios` to equally spaced observation times `n Δ, 2 n Δ, 3 n Δ`
on a fixed time mesh of spacing `Δ > 0`. -/
private theorem fixed_mesh_two_three {p : ℕ → ℝ} (hs : SquareLimit s j K) (hd : 0 < Δ)
    (hp : ∀ᶠ n in atTop, 0 < p n)
    (ht : Tendsto (fun n : ℕ => p n * n) atTop (𝓝 0)) :
    let C := fun n => densityTime (positiveAxis s (p n))
    let A := fun (a : ℝ) (n : ℕ) =>
      π * (C n (n * Δ) - C n (a * (n * Δ))) / (p n ^ 2 * log a)
    ((∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop, c ≤ A 2 n ∧ A 2 n ≤ C) ↔
      Pinched (fun r => (K - chi j r) / r)) ∧
    (Tendsto (fun r => (K - chi j r) / r) (𝓝[>] 0) (𝓝 σ) ↔
      Tendsto (A 2) atTop (𝓝 σ) ∧ Tendsto (A 3) atTop (𝓝 σ)) := by
  let T := fun n : ℕ => (n : ℝ) * Δ
  have hu : Tendsto T atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hd
  have hm : StrictMono T := fun n m h => mul_lt_mul_of_pos_right (by exact_mod_cast h) hd
  have hc : Tendsto (fun n => T (n + 1) / T n) atTop (𝓝 1) := by
    have hl := ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop).const_add 1
    rw [add_zero] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h : 0 < (n : ℝ) := by exact_mod_cast hn
    change 1 + (n : ℝ)⁻¹ = T (n + 1) / T n
    simp only [T, Nat.cast_add, Nat.cast_one]
    field_simp
  have hx : Tendsto (fun n => p n * T n) atTop (𝓝 0) := by
    simpa only [T, mul_assoc, zero_mul] using ht.mul_const Δ
  have h := sampled_ratios (a := 2) hs (by norm_num) hm hu hc hp hx
  exact ⟨h.1, ((h.2 3 σ σ (by norm_num) irrational_two_three).trans (and_iff_right rfl)).symm⟩

end DownstreamCheck

set_option pp.fullNames true

#print axioms DownstreamCheck.moving_window_from_two_ratios
#print axioms DownstreamCheck.fixed_mesh_two_three
