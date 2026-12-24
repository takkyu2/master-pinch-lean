module

public import Pinch.Adjacent
public import Pinch.DyadTime
public import Pinch.SharpStatic
public import Pinch.Ballistic
public import Pinch.EnergyWindows

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {s : ℝ → Measure ℝ} {j μ : Measure ℝ} {g P : ℝ → ℝ} {K σ c : ℝ}

lemma density_sampling (hs : Densities s) (hp : LongWave P) (g : ℝ → ℝ) :
    (fun r => sample (moving s (fun x => P x⁻¹) r) r g) =ᶠ[𝓝[>] 0]
      (fun r => densityTest s P g r⁻¹) := by
  filter_upwards [hp.fast.small one_pos] with r h
  have hm := hs _ h
  simp only [moving,sample,hm.convert h.1,densityTest,← integral_div,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with E
  rw [div_eq_inv_mul E]
  ring

lemma SquareLimit.test_bounds (hs : SquareLimit s j K) (hp : LongWave P) (hg : PositiveTest g) :
    LateBounds (densityTest (positiveAxis s) P g) ↔ Pinched (fun r => (K-chi j r)/r) := by
  rw [late_inv,← hs.axisSystem.detect hp.fast hg]
  have he := density_sampling hs.axisSystem.1 hp g
  exact ⟨fun h => h.congr he.symm,fun h => h.congr he⟩

lemma SquareLimit.test_limit (hs : SquareLimit s j K) (hp : LongWave P)
    (h : Tendsto (fun r => (K-chi j r)/r) (𝓝[>] 0) (𝓝 σ)) (hg : Continuous g)
    (ht : Tendsto (fun u => (1+u^2)*g u) atTop (𝓝 c)) :
    Tendsto (densityTest (positiveAxis s) P g) atTop (𝓝 (σ * ∫ x in Ioi (0:ℝ), g x)) := by
  have hm := hs.tracks hp.fast (bounded_of_limit h)
  have hl := hm.limit (continuous_capTest hg ht) (hs.strong h)
  rw [A_cap half_pos _ _ one_pos] at hl
  simp only [sample,div_one] at hl
  apply time_inv.mpr
  refine hl.congr' ?_
  filter_upwards [hm.away,density_sampling hs.axisSystem.1 hp g,self_mem_nhdsWithin]
    with r ho he (hr : 0 < r)
  exact (A_cap ho.1 _ _ hr).trans he

lemma SquareLimit.uniform (hs : SquareLimit s j K) (hu : UpperAt (fun ν => (K-chi j ν)/ν)) :
    ∃ d M L : ℝ, 0 < d ∧ 0 < M ∧ 0 < L ∧
      ∀ᶠ ν in 𝓝[>] (0:ℝ), ∀ p ∈ Ioc (0:ℝ) d,
        let Y := ward (positiveAxis s p) p ν
        0 ≤ Y ∧ Y ≤ M*(ν+p) ∧ |Y - (K-chi j ν)| ≤ L*p^2/ν := by
  obtain ⟨d,M,L,hd,_,hm,hl,h⟩ := hs.axisSystem.from_optics hu
  refine ⟨d,M,L,hd,hm,hl,?_⟩
  filter_upwards [h] with ν hh
  intro p hp
  specialize hh p ⟨hp.1.le,hp.2⟩
  rwa [bulk_pos _ _ _ hp.1,bulk_zero] at hh

end Pinch
