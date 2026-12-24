module

public import Pinch.Spectral

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} {a b f : Ω → ℝ}

lemma psd_quad {a b f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : f^2 ≤ a*b)
    (x : ℝ) : 0 ≤ a*(x*x) + (2*f)*x + b := by
  rcases ha.eq_or_lt with h|h
  · have : f = 0 := by rw [← h,zero_mul] at hf; nlinarith
    simpa [← h,this] using hb
  · apply nonneg_of_mul_nonneg_right _ h
    nlinarith [sq_nonneg (a*x+f)]

theorem overlap_cs (ia : Integrable a m) (ib : Integrable b m)
    (im : AEStronglyMeasurable f m)
    (h : ∀ᵐ x ∂m, 0 ≤ a x ∧ 0 ≤ b x ∧ f x ^ 2 ≤ a x * b x) :
    Integrable f m ∧ (∫ x, f x ∂m)^2 ≤ (∫ x, a x ∂m)*(∫ x, b x ∂m) := by
  have hi : Integrable f m := by
    refine (ia.add ib).mono' im ?_
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs, Pi.add_apply]
    apply (sq_le_sq₀ (abs_nonneg _) (add_nonneg hx.1 hx.2.1)).mp
    rw [sq_abs]
    nlinarith [hx.2.2,mul_nonneg hx.1 hx.2.1,sq_nonneg (a x),sq_nonneg (b x)]
  refine ⟨hi,?_⟩
  have hq : ∀ t : ℝ, 0 ≤ (∫ x, a x ∂m)*(t*t) + (2 * ∫ x, f x ∂m)*t + ∫ x, b x ∂m := by
    intro t
    have ist : Integrable (fun x => a x * (t*t) + 2*f x*t) m :=
      (ia.mul_const _).add ((hi.const_mul _).mul_const _)
    rw [← integral_const_mul,← integral_mul_const,← integral_mul_const,
      ← integral_add (ia.mul_const _) ((hi.const_mul _).mul_const _),
      ← integral_add ist ib]
    exact integral_nonneg_of_ae (h.mono fun _ hh => psd_quad hh.1 hh.2.1 hh.2.2 t)
  have hd := discrim_le_zero hq
  unfold discrim at hd
  linarith

variable {s : Measure ℝ} {p ν : ℝ}

theorem static_cs (h : Inelastic s) (hi : Integrable (fun E => 1/E) s)
    (hp : p ≠ 0) (hn : 0 < ν) :
    4*(S0 s)^2 ≤ p^2 * ward s p ν * (staticX s + m1 s/ν^2) := by
  have := h.2.1
  have hh := (overlap_cs (weight_int h hn) (hi.add (h.2.2.div_const (ν^2)))
    (f:=fun _ => (1:ℝ)) (by fun_prop) (by
      filter_upwards [h.1] with E he
      simp only [Pi.add_apply,one_pow]
      exact ⟨(weight_pos hn he).le, by positivity, (weight_inv hn he).ge⟩)).2
  simp only [Pi.add_apply,integral_const,smul_eq_mul,mul_one,
    integral_add hi (h.2.2.div_const (ν^2)), integral_div] at hh
  rw [ward_id s hp,m1,S0,staticX]
  linear_combination 4 * hh

end Pinch
