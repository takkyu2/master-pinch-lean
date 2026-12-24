module

public import Pinch.Spectral

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

/-!
This module truncates the imaginary-time response at T = R / ν and subtracts
the tangent line of the exponential at T to cancel both endpoint terms,
yielding a relative error bound uniform across all positive energies E.
-/

def taper (R ν t : ℝ) := exp (-(ν*t)) - exp (-R)*(1+R-ν*t)
def ripple (R : ℝ) := (1+R) * exp (-R)
def windowWeight (R ν E : ℝ) :=
  weight ν E - exp (-R) * (ν^2/(ν^2+E^2)) *
    (E * cos (E*(R/ν)) + ν * sin (E*(R/ν)))

variable {ν R E t : ℝ}

lemma taper_cont (R ν : ℝ) : Continuous (taper R ν) := by unfold taper; fun_prop

lemma taper_range (hn : 0 < ν) (ht : t ∈ Ioc 0 (R/ν)) :
    0 ≤ taper R ν t ∧ taper R ν t ≤ 1 := by
  have ha : ν*t ≤ R := by rw [mul_comm]; exact (le_div_iff₀ hn).mp ht.2
  have hb := mul_le_mul_of_nonneg_left (add_one_le_exp (R-ν*t)) (exp_pos (-R)).le
  rw [← exp_add,show -R + (R-ν*t) = -(ν*t) by ring] at hb
  unfold taper
  have hc := ht.1
  constructor
  · linarith
  · exact sub_le_self _ (mul_nonneg (exp_pos _).le (by linarith)) |>.trans
      (exp_le_one_iff.mpr (by nlinarith))

def taperPrim (R ν E t : ℝ) :=
  -E * taper R ν t * cos (E*t) +
  ν*E*exp (-(ν*t)) * (ν * cos (E*t) - E * sin (E*t))/(ν^2+E^2) +
  ν*exp (-R) * sin (E*t)

lemma taperPrim_deriv (R : ℝ) (hn : 0 < ν) (E t : ℝ) :
    HasDerivAt (taperPrim R ν E) (E^2 * (taper R ν t * sin (E*t))) t := by
  have he := (hasDerivAt_id' t).const_mul E
  have hν := (hasDerivAt_id' t).const_mul ν
  have hx := hν.neg.exp
  have hh := hx.sub (((hν.const_sub (1+R)).const_mul (exp (-R))))
  unfold taperPrim taper
  convert (((hh.const_mul (-E)).mul he.cos).add
    ((((hx.const_mul (ν*E)).mul
      ((he.cos.const_mul ν).sub (he.sin.const_mul E))).div_const (ν^2+E^2)))).add
      (he.sin.const_mul (ν*exp (-R))) using 1
  simp only [Pi.sub_apply,Pi.neg_apply]
  field_simp
  ring

lemma taper_transform (hR : 0 < R) (hn : 0 < ν) (E : ℝ) :
    E*taper R ν 0 - E^2 * (∫ t in Ioc 0 (R/ν), taper R ν t * sin (E*t)) =
      windowWeight R ν E := by
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=R/ν) (fun t _ => taperPrim_deriv R hn E t)
    (Continuous.intervalIntegrable (by unfold taper; fun_prop) _ _)
  rw [intervalIntegral.integral_of_le (by positivity : 0 ≤ R/ν), integral_const_mul] at hh
  rw [hh]
  have he : taper R ν (R/ν) = 0 := by
    simp [taper,mul_div_cancel₀ _ hn.ne']
  unfold taperPrim windowWeight weight
  rw [he,mul_div_cancel₀ _ hn.ne']
  simp only [mul_zero, neg_zero, sin_zero, cos_zero, exp_zero]
  field_simp
  ring

lemma ripple_small : Tendsto ripple atTop (𝓝 0) := by
  unfold ripple
  simpa only [Function.comp_def,add_mul,one_mul,zero_add,pow_one] using
    (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).add
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)

lemma window_relative (hR : 0 < R) (hn : 0 < ν) (he : 0 < E) :
    |windowWeight R ν E - weight ν E| ≤ ripple R * weight ν E := by
  have hs : |sin (E*(R/ν))| ≤ E*(R/ν) :=
    abs_sin_le_abs.trans_eq (abs_of_pos (by positivity))
  have ht : |E * cos (E*(R/ν)) + ν * sin (E*(R/ν))| ≤ E * 1 + ν * (E*(R/ν)) :=
    (abs_add_le (E * cos (E*(R/ν))) (ν * sin (E*(R/ν)))).trans
    (by rw [abs_mul,abs_of_pos he,abs_mul,abs_of_pos hn]
        exact add_le_add (mul_le_mul_of_nonneg_left (abs_cos_le_one _) he.le)
          (mul_le_mul_of_nonneg_left hs hn.le))
  rw [windowWeight, sub_right_comm, sub_self, zero_sub, abs_neg,abs_mul,
    abs_of_pos (by positivity : 0 < exp (-R) * (ν^2/(ν^2+E^2)))]
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_
  unfold ripple weight
  field_simp

lemma windowWeight_zero (R ν : ℝ) : windowWeight R ν 0 = 0 := by
  simp [windowWeight,weight]

lemma windowWeight_cont (R : ℝ) (hn : 0 < ν) : Continuous (windowWeight R ν) := by
  unfold windowWeight weight
  fun_prop (disch:=intro x; positivity)

lemma ripple_pos (hR : 0 < R) : 0 < ripple R := by unfold ripple; positivity

lemma window_bound (hR : 0 < R) (hn : 0 < ν) (E : ℝ) :
    |windowWeight R ν E| ≤ (1+ripple R)*ν := by
  have hp : 0 < ripple R := ripple_pos hR
  have hh (x : ℝ) (hx : 0 < x) : |windowWeight R ν x| ≤ (1+ripple R)*ν := by
    have hw : weight ν x ≤ ν := by
      unfold weight
      field_simp
      nlinarith [sq_nonneg (x-ν)]
    have h := (abs_sub_abs_le_abs_sub (windowWeight R ν x) (weight ν x)).trans
      (window_relative hR hn hx)
    rw [abs_of_pos (weight_pos hn hx)] at h
    nlinarith [mul_le_mul_of_nonneg_left hw hp.le]
  rcases lt_trichotomy 0 E with he | he | he
  · exact hh E he
  · rw [← he,windowWeight_zero,abs_zero]; positivity
  have e : windowWeight R ν (-E) = -windowWeight R ν E := by
    simp only [windowWeight,weight,neg_mul,cos_neg,sin_neg,neg_sq]
    ring
  simpa only [e,abs_neg] using hh (-E) (by linarith)

end Pinch
