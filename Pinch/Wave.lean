module

public import Pinch.Square
public import Pinch.Vertex

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {L : ℕ}

lemma snapped_grid (L : ℕ) (p : ℝ) : snapped L p ∈ Set.range (harmonic L) :=
  ⟨_,rfl⟩

lemma grid_zero (L : ℕ) : 0 ∈ Set.range (harmonic L) := ⟨0, by simp [harmonic]⟩

lemma snap_error (L : ℕ) (p : ℝ) : dist (snapped L p) p ≤ 2*π/((L:ℝ)+1) := by
  let s := 2*π/((L:ℝ)+1)
  have hs : 0 < s := by unfold s; positivity
  have he : harmonic L 1 = s := by simp [s,harmonic]
  have h₁ := (le_div_iff₀ hs).mp (Int.floor_le (p/s))
  have h₂ := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (p/s))
  rw [Real.dist_eq,snapped,he]
  change |(↑⌊p/s⌋:ℝ) * s-p| ≤ s
  rw [abs_le]
  constructor <;> linarith

lemma snapped_limit {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) (p : ℝ) :
    Tendsto (fun n => snapped (f n) p) atTop (𝓝 p) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun n => (f n:ℝ)+1) atTop atTop := by
    have hh : Tendsto (fun n => ((f n+1:ℕ):ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hf)
    simpa using hh
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => snap_error (f n) p)
    (tendsto_const_nhds.div_atTop h)

lemma phase_wrap {x y : ℤ} (h : (x : ZMod (L+1)) = (y : ZMod (L+1)))
    (k : ℤ) : plane x (harmonic L k) = plane y (harmonic L k) := by
  obtain ⟨r,hr⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  have hp : (y:ℂ) - x = ((L:ℂ)+1)*r := by exact_mod_cast hr
  have hL : (L:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_pos L).ne'
  unfold plane
  push_cast
  rw [show (y:ℂ) = x + ((L:ℂ)+1)*r by linear_combination hp]
  have he : Complex.I * ((x:ℂ)+((L:ℂ)+1)*r) * (harmonic L k : ℂ) =
      Complex.I * x * (harmonic L k : ℂ) + (↑(r*k) : ℂ)*(2*π*Complex.I) := by
    unfold harmonic
    push_cast
    field_simp
  rw [he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

lemma phase_add (a b : Cell L) {p : ℝ} (hp : p ∈ Set.range (harmonic L)) :
    plane (posX (a+b)) p = plane (posX a) p * plane (posX b) p := by
  obtain ⟨k,rfl⟩ := hp
  have h : (((a+b).1.valMinAbs : ℤ) : ZMod (L+1)) =
      (↑(a.1.valMinAbs+b.1.valMinAbs) : ZMod (L+1)) := by
    rw [Int.cast_add,ZMod.coe_valMinAbs,ZMod.coe_valMinAbs,ZMod.coe_valMinAbs]
    rfl
  unfold posX
  rw [phase_wrap h k]
  unfold plane
  push_cast
  rw [mul_add,add_mul,Complex.exp_add]

lemma phase_pair (a b : Cell L) {p : ℝ} (hp : p ∈ Set.range (harmonic L)) :
    plane (posX (b-a)) p = conj (plane (posX a) p) * plane (posX b) p := by
  have h := phase_add a (b-a) hp
  rw [add_sub_cancel] at h
  rw [h,← mul_assoc,Complex.conj_mul',plane_unit]
  simp

end Pinch
