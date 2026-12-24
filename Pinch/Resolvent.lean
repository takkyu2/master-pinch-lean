module

public import Pinch.Atom

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

/-!
This module weights the rescaled optical measures by the slope kernel and
compactifies E / r via z = 1 / (1 + (E / r)²), showing by polynomial
approximation that the rescaled resolvents determine every continuous test
without invoking weak compactness for measures.
-/

def half : Measure ℝ := volume.restrict (Ioi 0)

def z (u : ℝ) := (1 + u^2)⁻¹
def A (μ : Measure ℝ) (r : ℝ) (f : ℝ → ℝ) :=
  ∫ E, kernel r E * f (z (E/r)) ∂μ

def Test (μ : Measure ℝ) (σ : ℝ) (f : ℝ → ℝ) :=
  ContinuousOn f (Icc 0 1) ∧
  Tendsto (fun r => A μ r f) (𝓝[>] 0) (𝓝 (σ * A half 1 f))

variable {μ : Measure ℝ} {σ r a : ℝ} {f g : ℝ → ℝ}

lemma z_pos (u : ℝ) : 0 < z u := by unfold z; positivity
lemma z_mem (u : ℝ) : z u ∈ Icc (0 : ℝ) 1 :=
  ⟨(z_pos u).le, inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg u])⟩

lemma z_cont : Continuous z := by
  unfold z
  exact Continuous.inv₀ (by fun_prop) (by intro x; positivity)

lemma kernel_int_vol (hr : 0 < r) : Integrable (kernel r) volume := by
  refine ((integrable_inv_one_add_mul_sq (b := r⁻¹) (by positivity)).const_mul r⁻¹).congr ?_
  filter_upwards with E
  unfold kernel
  field_simp
  ring

lemma kernel_int_half (hr : 0 < r) : Integrable (kernel r) half :=
  (kernel_int_vol hr).restrict

lemma J_half (hr : 0 < r) : J half r = π/2 := by
  have H := integral_comp_mul_left_Ioi' (kernel r) 0 hr
  rw [mul_zero, smul_eq_mul, ← integral_const_mul] at H
  unfold J half
  rw [← H]
  calc
    _ = ∫ u : ℝ in Ioi 0, (1+u^2)⁻¹ := by
      apply integral_congr_ae
      filter_upwards with u
      unfold kernel
      field_simp
      ring
    _ = _ := by rw [integral_Ioi_inv_one_add_sq, arctan_zero, sub_zero]

lemma A_int (hr : 0 < r) (hi : Integrable (kernel r) μ)
    (hf : ContinuousOn f (Icc 0 1)) :
    Integrable (fun E => kernel r E * f (z (E/r))) μ := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hc : Continuous (fun E => f (z (E/r))) :=
    hf.comp_continuous (z_cont.comp (continuous_id.div_const r)) fun _ => z_mem _
  refine (hi.mul_const C).mono' (hi.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
  filter_upwards with E
  rw [norm_mul, Real.norm_of_nonneg (kernel_pos hr E).le]
  exact mul_le_mul_of_nonneg_left (hC _ (z_mem _)) (kernel_pos hr E).le

lemma A_sub (hr : 0 < r) (hi : Integrable (kernel r) μ)
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) :
    A μ r (fun x => f x - g x) = A μ r f - A μ r g := by
  unfold A
  simp_rw [mul_sub]
  exact integral_sub (A_int hr hi hf) (A_int hr hi hg)

lemma A_scale (μ : Measure ℝ) (r a : ℝ) (f : ℝ → ℝ) :
    A μ r (fun x => a * f x) = a * A μ r f := by
  unfold A
  simp_rw [mul_left_comm (kernel r _) a, integral_const_mul]

lemma A_close (hr : 0 < r) (hi : Integrable (kernel r) μ)
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (h : ∀ x ∈ Icc (0:ℝ) 1, |f x - g x| ≤ a) :
    |A μ r f - A μ r g| ≤ J μ r * a := by
  rw [← A_sub hr hi hf hg, A, J, ← integral_mul_const, ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono_ae (A_int hr hi (hf.sub hg)).norm (hi.mul_const _) ?_
  filter_upwards with E
  rw [norm_mul, Real.norm_of_nonneg (kernel_pos hr E).le, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h _ (z_mem _)) (kernel_pos hr E).le

lemma Test.scale (h : Test μ σ f) (a : ℝ) : Test μ σ (fun x => a * f x) := by
  refine ⟨continuousOn_const.mul h.1, ?_⟩
  simp_rw [A_scale]
  rw [mul_left_comm σ a]
  exact h.2.const_mul _

lemma Test.sub (h : Test μ σ f) (hg : Test μ σ g) (ho : Optical μ) :
    Test μ σ (fun x => f x - g x) := by
  refine ⟨h.1.sub hg.1, ?_⟩
  rw [A_sub one_pos (kernel_int_half one_pos) h.1 hg.1, mul_sub]
  refine (h.2.sub hg.2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (A_sub hr (ho.int_kernel hr) h.1 hg.1).symm

lemma Test.add (h : Test μ σ f) (hg : Test μ σ g) (ho : Optical μ) :
    Test μ σ (fun x => f x + g x) := by
  simpa [sub_eq_add_neg] using h.sub (hg.scale (-1)) ho

lemma Test.congr (h : Test μ σ f) (he : EqOn f g (Icc 0 1)) : Test μ σ g := by
  have e : ∀ ν r, A ν r f = A ν r g := by
    intro ν r
    apply integral_congr_ae
    filter_upwards with E
    rw [he (z_mem (E/r))]
  refine ⟨h.1.congr he.symm, ?_⟩
  simp_rw [← e]
  exact h.2

lemma Test.approx (ho : Optical μ)
    (hs : Tendsto (J μ) (𝓝[>] 0) (𝓝 (σ*(π/2))))
    (hf : ContinuousOn f (Icc 0 1))
    (hap : ∀ δ : ℝ, 0 < δ → ∃ g : ℝ → ℝ, Test μ σ g ∧
      ∀ x ∈ Icc (0:ℝ) 1, |f x - g x| ≤ δ) : Test μ σ f := by
  refine ⟨hf, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let B := |σ| * (π/2)+1
  have hb : 0 < B := by unfold B; positivity
  let δ := ε/(3*B)
  have hd : 0 < δ := by unfold δ; positivity
  have ed : B*δ = ε/3 := by unfold δ; field_simp
  have hσ : σ*(π/2) < B := by
    unfold B
    linarith [mul_le_mul_of_nonneg_right (le_abs_self σ) (by positivity : 0 ≤ π/2)]
  obtain ⟨g,hg,h⟩ := hap δ hd
  have H := A_close one_pos (kernel_int_half one_pos) hf hg.1 h
  rw [J_half one_pos] at H
  filter_upwards [self_mem_nhdsWithin, hs.eventually_lt_const hσ,
    Metric.tendsto_nhds.mp hg.2 (ε/3) (by positivity)] with r hr hj hc
  have h₁ := (A_close hr (ho.int_kernel hr) hf hg.1 h).trans
    (mul_le_mul_of_nonneg_right hj.le hd.le)
  have h₂ : |σ*A half 1 f - σ*A half 1 g| ≤ ε/3 := by
    rw [← mul_sub, abs_mul]
    have hb' : |σ| * (π/2) ≤ B := by unfold B; linarith
    linarith [mul_le_mul_of_nonneg_left H (abs_nonneg σ),mul_le_mul_of_nonneg_right hb' hd.le]
  rw [Real.dist_eq] at hc ⊢
  obtain ⟨h₁,h₁'⟩ := abs_le.mp h₁
  obtain ⟨h₂,h₂'⟩ := abs_le.mp h₂
  obtain ⟨h₃,h₃'⟩ := abs_lt.mp hc
  apply abs_lt.mpr
  constructor <;> linarith

lemma resolvent_eq (μ : Measure ℝ) (hr : 0 < r) (ha : 0 < a) :
    A μ r (fun x => 1 / (1 + a*x)) = J μ (√(1+a)*r) / √(1+a) := by
  rw [A, J, ← integral_div]
  apply integral_congr_ae
  filter_upwards with E
  have hs : 0 < √(1+a) := by positivity
  unfold kernel z
  rw [mul_pow (√(1+a)), Real.sq_sqrt (by positivity)]
  field_simp
  ring

lemma Test.resolvent (hs : Tendsto (J μ) (𝓝[>] 0) (𝓝 (σ*(π/2)))) (ha : 0 < a) :
    Test μ σ (fun x => 1/(1+a*x)) := by
  have h : 0 < √(1+a) := by positivity
  refine ⟨continuousOn_const.div (by fun_prop) ?_, ?_⟩
  · intro x hx
    have := hx.1
    positivity
  rw [resolvent_eq half one_pos ha, J_half (by positivity), ← mul_div_assoc]
  refine ((hs.comp (T_mul h)).div_const _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (resolvent_eq μ hr ha).symm

lemma Test.powers (ho : Optical μ) (hs : Tendsto (J μ) (𝓝[>] 0) (𝓝 (σ*(π/2)))) (n : ℕ) :
    Test μ σ (fun x => x^n) ∧ ∀ a, 0 < a → Test μ σ (fun x => x^n / (1+a*x)) := by
  have close : ∀ n : ℕ, (∀ a, 0 < a → Test μ σ (fun x => x^n / (1+a*x))) →
      Test μ σ (fun x => x^n) := by
    intro n hn
    refine Test.approx ho hs (by fun_prop) ?_
    intro δ hd
    refine ⟨_,hn δ hd,?_⟩
    intro x hx
    obtain ⟨hx,hx'⟩ := hx
    have he : 0 < 1+δ*x := by positivity
    have h₁ : x^n ≤ 1 := pow_le_one₀ hx hx'
    rw [abs_le]
    constructor
    · have hv : x^n/(1+δ*x) ≤ x^n := by
        rw [div_le_iff₀ he]
        nlinarith [mul_nonneg (show 0 ≤ x^n by positivity) (show 0 ≤ δ*x by positivity)]
      linarith
    · rw [sub_le_comm, le_div_iff₀ he]
      have h₂ := mul_le_mul_of_nonneg_left (show x^n*x ≤ 1 by nlinarith) hd.le
      nlinarith [mul_nonneg (sq_nonneg δ) hx]
  induction n with
  | zero =>
    have h₀ : ∀ a, 0 < a → Test μ σ (fun x => x^0 / (1+a*x)) :=
      fun a ha => by simpa only [pow_zero] using Test.resolvent hs ha
    exact ⟨close 0 h₀, h₀⟩
  | succ n ih =>
    have h' : ∀ a, 0 < a → Test μ σ (fun x => x^(n+1) / (1+a*x)) := by
      intro a ha
      refine (((ih.1.sub (ih.2 a ha) ho).scale a⁻¹)).congr ?_
      intro x hx
      have := hx.1
      change a⁻¹ * (x^n-x^n/(1+a*x)) = x^(n+1)/(1+a*x)
      field_simp
      ring
    exact ⟨close _ h',h'⟩

theorem test_limit (ho : Optical μ) (hs : Tendsto (J μ) (𝓝[>] 0) (𝓝 (σ*(π/2))))
    (hf : ContinuousOn f (Icc 0 1)) : Test μ σ f := by
  have hp : ∀ p : Polynomial ℝ, Test μ σ (fun x => p.eval x) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ih iq =>
      simp only [Polynomial.eval_add]
      exact ih.add iq ho
    | monomial n a =>
      simp only [Polynomial.eval_monomial]
      exact (Test.powers ho hs n).1.scale a
  refine Test.approx ho hs hf ?_
  intro δ hd
  obtain ⟨p,hp'⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf δ hd
  refine ⟨_,hp p,fun x hx => ?_⟩
  rw [abs_sub_comm]
  exact (hp' x hx).le

end Pinch
