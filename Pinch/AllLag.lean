module

public import Pinch.Bulk

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {μ : Measure ℝ} {D Δ : ℝ}

lemma corr_monotone (ho : Optical μ) (hd : 0 < Δ) (D : ℝ) :
    Antitone (fun n => -corr μ D Δ (n+1)) := by
  intro n m h
  simp only [(corr_agrees μ D Δ).2, neg_neg, negCov]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply integral_mono_ae (q_int ho hd m) (q_int ho hd n)
  filter_upwards [ho.1] with E he
  unfold q
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h)
        hd.le) he.le))) (sq_nonneg _)) he.le

theorem every_lag (ho : Optical μ) (hd : 0 < Δ) (hb : BM4 μ 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      c/(k:ℝ)^2 ≤ -corr μ 0 Δ k ∧ -corr μ 0 Δ k ≤ C/(k:ℝ)^2 := by
  obtain ⟨a,A,ha,hA,h⟩ := inverse_square ho hd hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let t : ℝ := (↑(N+1):ℝ)^2
  have ht : 1 ≤ t := one_le_pow₀ (by exact_mod_cast (Nat.succ_pos N))
  let s := -corr μ 0 Δ 1
  have hm := corr_monotone ho hd 0
  have hlow : a/t ≤ -corr μ 0 Δ (N+1) := (hN _ (Nat.le_succ N)).1
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hs : 0 < s := (div_pos ha ht').trans_le (hlow.trans (hm (Nat.zero_le N)))
  refine ⟨a/t,max A (s*t),by positivity,lt_max_of_lt_left hA,?_⟩
  intro k hk
  have hk' : 0 < (k:ℝ)^2 := by positivity
  by_cases hn : N ≤ k
  · exact ⟨(div_le_div_of_nonneg_right (div_le_self ha.le ht) hk'.le).trans (hN k hn).1,
      (hN k hn).2.trans (div_le_div_of_nonneg_right (le_max_left _ _) hk'.le)⟩
  cases k with
  | zero => omega
  | succ n =>
    have hk₁ : 1 ≤ (↑(n+1):ℝ)^2 := one_le_pow₀ (by exact_mod_cast hk)
    have hk₂ : (↑(n+1):ℝ)^2 ≤ t := by
      unfold t
      gcongr
      omega
    exact ⟨(div_le_self (div_pos ha ht').le hk₁).trans (hlow.trans (hm (by omega))),
      (le_div_iff₀ hk').mpr ((mul_le_mul (hm (Nat.zero_le n)) hk₂ hk'.le hs.le).trans
        (le_max_right _ _))⟩

end Pinch
