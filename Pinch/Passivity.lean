module

public import Pinch.Window
public import Pinch.Kubo

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {j : Measure ℝ} [IsFiniteMeasure j] {K Δ τ E ν : ℝ}

lemma window_int (j : Measure ℝ) [IsFiniteMeasure j] (ht : 0 ≤ τ) :
    Integrable (window τ) j :=
  Integrable.of_bound (window_cont ht).aestronglyMeasurable (τ^2/2)
    (.of_forall fun E => by
      rw [Real.norm_of_nonneg (window_bounds ht E).1]
      exact (window_bounds ht E).2)

lemma window_atom (j : Measure ℝ) [IsFiniteMeasure j] (ht : 0 ≤ τ) :
    τ^2 * j.real {0} ≤ 2 * ∫ E, window τ E ∂j := by
  have he : (∫ E, ({0} : Set ℝ).indicator (fun _ => τ^2/2) E ∂j) =
      j.real {0} * (τ^2/2) := by
    rw [integral_indicator (measurableSet_singleton _),setIntegral_const,smul_eq_mul]
  have hi : Integrable (({0} : Set ℝ).indicator (fun _ => τ^2/2)) j :=
    (integrable_const _).indicator (measurableSet_singleton _)
  have h := integral_mono hi (window_int j ht) (by
    intro E
    by_cases hx : E = 0
    · simp [hx,window_zero]
    · simpa [hx] using (window_bounds ht E).1)
  rw [he] at h
  linarith

lemma window_kernel (ht : 0 ≤ τ) (he : 0 < E) (hn : 0 < ν) :
    τ * osc ν E ≤ window τ E + 1/ν^2 := by
  have hh : τ * osc ν E =
      window τ E * (E^2/(ν^2+E^2)) + (w τ E * E)/(ν^2+E^2) := by
    rw [window_formula τ he,osc]
    field_simp
    ring
  rw [hh]
  apply add_le_add
  · exact mul_le_of_le_one_right (window_bounds ht E).1
      ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
  · exact (div_le_div_of_nonneg_right ((le_div_iff₀ he).mp (w_le_invE (t:=τ) he))
      (by positivity : 0 ≤ ν^2+E^2)).trans
      (one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right (sq_nonneg E)))

lemma path_passivity (hj : ∀ᵐ E ∂j, 0 ≤ E) (hd : 0 < Δ)
    (hw : ∀ n : ℕ, 2*(∫ E, window (n*Δ) E ∂j) ≤ n*Δ*K) :
    j {0} = 0 ∧ (∀ᵐ E ∂j, 0 < E) ∧ Integrable (fun E => 1/E) j ∧ staticX j ≤ K := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)*Δ) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hd
  have hz : j {0} = 0 := by
    rw [← measureReal_eq_zero_iff]
    refine le_antisymm (ge_of_tendsto (ht.const_div_atTop K) ?_) measureReal_nonneg
    filter_upwards [ht.eventually (eventually_gt_atTop (0:ℝ))] with n hn
    apply (le_div_iff₀ hn).mpr
    apply le_of_mul_le_mul_left _ hn
    exact le_trans (le_of_eq (by ring)) ((window_atom j hn.le).trans (hw n))
  have hp : ∀ᵐ E ∂j, 0 < E := by
    have hz' : ∀ᵐ E ∂j, E ≠ 0 := by simpa [ae_iff] using hz
    exact hj.mp (hz'.mono fun _ h h' => h'.lt_of_ne h.symm)
  refine ⟨hz,hp,passivity hp ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ν (hn : 0 < ν)
  let c := ∫ _ : ℝ, 1/ν^2 ∂j
  have hh := (ht.const_div_atTop (2*c)).const_add K
  rw [add_zero] at hh
  refine ge_of_tendsto hh ?_
  filter_upwards [ht.eventually (eventually_gt_atTop (0:ℝ))] with n h
  have hi := integral_mono_ae ((osc_int hp hn).const_mul (n*Δ))
    ((window_int j h.le).add (integrable_const (1/ν^2))) (hp.mono fun _ he =>
      window_kernel h.le he hn)
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul,integral_add (window_int j h.le) (integrable_const _)] at hi
  rw [← sub_le_iff_le_add',le_div_iff₀ h]
  unfold chi c
  unfold osc at hi
  linarith [hw n]

lemma window_pulse (hj : ∀ᵐ E ∂j, 0 < E) (hi : Integrable (fun E => 1/E) j)
    (ht : 0 ≤ τ) (K : ℝ) :
    τ*K - 2*(∫ E, window τ E ∂j) = W (absorption j) (K-staticX j) τ := by
  have he : (∫ E, w τ E ∂absorption j) =
      π * (τ*(∫ E, 1/E ∂j) - ∫ E, window τ E ∂j) := by
    rw [absorption,integral_withDensity_eq_integral_toReal_smul
      (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_const_mul,
      ← integral_sub (hi.const_mul _) (window_int j ht), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hj] with E h
    rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul,window_formula τ h]
    ring
  change _ = (K-staticX j)*τ + 2/π * (∫ E, w τ E ∂absorption j)
  rw [he,staticX]
  field_simp
  ring

end Pinch
