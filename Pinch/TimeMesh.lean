module

public import Pinch.DensityCriterion

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {μ m : Measure ℝ} {s : ℝ → Measure ℝ} {P : ℕ → ℝ} {Δ t x y E p a : ℝ}

def tick (Δ t : ℝ) := ⌊t/Δ⌋₊

lemma tick_top (hd : 0 < Δ) : Tendsto (tick Δ) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hd)

lemma tick_span (hd : 0 < Δ) (ht : 0 < t) :
    (tick Δ t:ℝ)*Δ ≤ t ∧ t < ((tick Δ t:ℝ)+1)*Δ :=
  ⟨(le_div_iff₀ hd).mp (Nat.floor_le (by positivity)),(div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)⟩

lemma tick_path (hd : 0 < Δ) (hp : ∀ᶠ n in atTop, 0 < P n)
    (ht : Tendsto (fun n : ℕ => P n*n) atTop (𝓝 0)) :
    LongWave (fun t => P (tick Δ t)) := by
  have h₁ := (tick_top hd).eventually hp
  refine ⟨h₁,squeeze_zero' ?_ ?_ (show Tendsto (fun t => P (tick Δ t)*tick Δ t*(2*Δ))
    atTop (𝓝 0) by simpa [Function.comp_def] using (ht.comp (tick_top hd)).mul_const (2*Δ))⟩
  · filter_upwards [h₁,eventually_gt_atTop (0:ℝ)] with t ht hp; positivity
  filter_upwards [h₁,eventually_gt_atTop (2*Δ)] with t hp ht
  have h : t ≤ tick Δ t * (2*Δ) := by linarith [(tick_span hd (by linarith : 0 < t)).2]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h hp.le

lemma tick_limit {f : ℕ → ℝ} (hd : 0 < Δ) :
    Tendsto (fun t => f (tick Δ t)) atTop (𝓝 a) ↔ Tendsto f atTop (𝓝 a) := by
  refine ⟨fun h => ?_,fun h => h.comp (tick_top hd)⟩
  simpa [Function.comp_def,tick,mul_div_cancel_right₀ _ hd.ne'] using
    h.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hd)

lemma tick_bounds {f : ℕ → ℝ} (hd : 0 < Δ) :
    LateBounds (fun t => f (tick Δ t)) ↔
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop, c ≤ f n ∧ f n ≤ C := by
  constructor
  · rintro ⟨c,C,hc,hC,h⟩
    refine ⟨c,C,hc,hC,?_⟩
    simpa [tick,mul_div_cancel_right₀ _ hd.ne'] using
      (tendsto_natCast_atTop_atTop.atTop_mul_const hd).eventually h
  rintro ⟨c,C,hc,hC,h⟩
  exact ⟨c,C,hc,hC,(tick_top hd).eventually h⟩

lemma adjacent_witness (hs : Densities s) (hd : 0 < Δ) {n : ℕ} (hn : 0 < (n:ℝ)*Δ)
    (hp : P n ∈ Ioc 0 1) :
    ∃ x ∈ Ioo ((n:ℝ)*Δ) (((n:ℝ)+1)*Δ), adjacent s P Δ n =
      n*Δ*densityTime (atMomentum (s (P n)) (P n)) x := by
  have hm := hs _ hp
  have hl : (n:ℝ)*Δ < (n+1:ℝ)*Δ := by linarith
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (densityTime (s (P n)))
    (fun t => -(∫ E, E*exp (-(t*E)) ∂s (P n))) hl
    (fun _ h => (hm.time_deriv (hn.trans_le h.1)).continuousAt.continuousWithinAt)
    (fun _ h => hm.time_deriv (hn.trans h.1))
  refine ⟨x,hx,?_⟩
  have he' : densityTime (atMomentum (s (P n)) (P n)) x =
      π * (∫ E, E*exp (-(x*E)) ∂s (P n)) / P n^2 := by
    rw [densityTime,hm.convert hp.1,← integral_const_mul,← integral_div]
    apply integral_congr_ae
    filter_upwards with E
    ring
  rw [adjacent,he']
  have he'' := (eq_div_iff (sub_pos.mpr hl).ne').mp he
  rw [show densityTime (s (P n)) (n*Δ) - densityTime (s (P n)) ((n+1:ℝ)*Δ) =
    Δ*(∫ E, E*exp (-(x*E)) ∂s (P n)) by linarith]
  ring

lemma exp_mesh (hd : 0 < Δ) (ht : 0 < t) (hx : t/2 ≤ x)
    (hxy : y-x ≤ Δ) (he : 0 < E) :
    t * (exp (-(x*E)) - exp (-(y*E))) ≤ 4*Δ*exp (-(t/4*E)) := by
  have h₁ : exp (-(x*E)) - exp (-(y*E)) ≤ Δ*E*exp (-(x*E)) := by
    have hv : 1 - exp ((x-y)*E) ≤ Δ*E := by
      nlinarith [add_one_le_exp ((x-y)*E)]
    have hh := mul_le_mul_of_nonneg_right hv (exp_pos (-(x*E))).le
    rw [sub_mul,one_mul,← exp_add,show (x-y)*E + -(x*E) = -(y*E) by ring] at hh
    exact hh
  refine (mul_le_mul_of_nonneg_left h₁ ht.le).trans ?_
  have h₂ : t/4*E ≤ exp ((x-t/4)*E) := by
    nlinarith [add_one_le_exp ((x-t/4)*E)]
  have hh := mul_le_mul_of_nonneg_right h₂ (exp_pos (-(x*E))).le
  rw [← exp_add,show (x-t/4)*E + -(x*E) = -(t/4*E) by ring] at hh
  nlinarith [mul_le_mul_of_nonneg_left hh hd.le]

lemma Optical.mesh (ho : Optical μ) (hd : 0 < Δ) (ht : 0 < t)
    (hx : t/2 ≤ x) (hy : t/2 ≤ y) (hxy : y-x ≤ Δ) :
    t * (densityTime μ x - densityTime μ y) ≤ 4*Δ*densityTime μ (t/4) := by
  have hi := (ho.heat_int (by linarith : 0 < x)).sub (ho.heat_int (by linarith : 0 < y))
  unfold densityTime
  rw [← integral_sub (ho.heat_int (by linarith)) (ho.heat_int (by linarith)),
    ← integral_const_mul,← integral_const_mul]
  refine integral_mono_ae (hi.const_mul _) ((ho.heat_int (by positivity)).const_mul _) ?_
  filter_upwards [ho.1] with E he
  exact exp_mesh hd ht hx hxy he

lemma densityTime_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ densityTime μ t :=
  integral_nonneg fun _ => (exp_pos _).le

lemma Optical.mesh_pair (ho : Optical μ) (hd : 0 < Δ) (ht : 2*Δ < t)
    (ha : a ≤ t) (ha' : t < a+Δ) (hx : x ∈ Ioo a (a+Δ)) :
    t*densityTime μ (2*t) ≤ 2*(a*densityTime μ x) ∧
    |a*densityTime μ x - t*densityTime μ t| ≤ 5*Δ*densityTime μ (t/4) := by
  have ht₀ : 0 < t := by linarith
  have hx₀ : t/2 ≤ x := by linarith [hx.1]
  have hx₁ : x ≤ 2*t := by linarith [hx.2]
  have hx' : 0 < x := by linarith
  have hp := densityTime_nonneg μ x
  have hp' := densityTime_nonneg μ (t/4)
  constructor
  · exact (mul_le_mul_of_nonneg_left (ho.heat_anti hx' hx₁) ht₀.le).trans (by nlinarith)
  rw [abs_sub_le_iff]
  have h₁ := ho.mesh hd ht₀ hx₀ (by linarith : t/2 ≤ t) (by linarith [hx.1])
  have h₂ := ho.mesh hd ht₀ (by linarith : t/2 ≤ t) hx₀ (by linarith [hx.2])
  have hh := ho.heat_anti (by positivity : 0 < t/4) (by linarith : t/4 ≤ x)
  constructor
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right ha'.le hp,mul_le_mul_of_nonneg_left hh hd.le]

end Pinch
