module

public import Mathlib

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

/-- A real linear functional bounded in the uniform norm on the unit interval.
Inputs outside that interval are irrelevant. -/
structure UnitForm (L : (ℝ → ℝ) → ℝ) (B : ℝ) : Prop where
  scale (a : ℝ) (f : ℝ → ℝ) : L (fun x => a*f x) = a*L f
  sub (f g : ℝ → ℝ) : ContinuousOn f (Icc 0 1) → ContinuousOn g (Icc 0 1) →
    L (fun x => f x - g x) = L f - L g
  bound (f : ℝ → ℝ) (δ : ℝ) : ContinuousOn f (Icc 0 1) → 0 ≤ δ →
    (∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ δ) → |L f| ≤ B*δ

variable {L N : (ℝ → ℝ) → ℝ} {B C : ℝ} {μ : Measure ℝ} {w u f g : ℝ → ℝ}

lemma UnitForm.integral (hi : Integrable w μ) (hw : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hc : Continuous u) (hu : ∀ x, u x ∈ Icc (0:ℝ) 1) (hB : (∫ x, w x ∂μ) ≤ B) :
    UnitForm (fun f => ∫ x, w x * f (u x) ∂μ) B := by
  have hi' (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) :
      Integrable (fun x => w x * f (u x)) μ := by
    obtain ⟨d,hd⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    have ht := hf.comp_continuous hc hu
    refine (hi.mul_const d).mono' (hi.aestronglyMeasurable.mul ht.aestronglyMeasurable) ?_
    filter_upwards [hw] with x hx
    rw [norm_mul,Real.norm_of_nonneg hx]
    exact mul_le_mul_of_nonneg_left (hd _ (hu x)) hx
  constructor
  · intro a f; simp_rw [mul_left_comm (w _) a,integral_const_mul]
  · intro f g hf hg
    simp_rw [mul_sub]
    exact integral_sub (hi' f hf) (hi' g hg)
  · intro f δ hf hδ h
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right hB hδ))
    rw [← integral_mul_const]
    refine integral_mono_ae (hi' f hf).norm (hi.mul_const _) ?_
    filter_upwards [hw] with x hx
    rw [norm_mul,Real.norm_of_nonneg hx,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h _ (hu x)) hx

lemma UnitForm.diff (hl : UnitForm L B) (hn : UnitForm N C) (a : ℝ) :
    UnitForm (fun f => L f - a*N f) (B+|a| * C) := by
  constructor
  · intro b f; rw [hl.scale,hn.scale]; ring
  · intro f g hf hg; rw [hl.sub f g hf hg,hn.sub f g hf hg]; ring
  · intro f δ hf hδ h
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,add_mul,mul_assoc]
    exact add_le_add (hl.bound f δ hf hδ h)
      (mul_le_mul_of_nonneg_left (hn.bound f δ hf hδ h) (abs_nonneg _))

variable {D : ℝ → (ℝ → ℝ) → ℝ}

def BddForms (D : ℝ → (ℝ → ℝ) → ℝ) :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), UnitForm (D r) B

def Vanishes (D : ℝ → (ℝ → ℝ) → ℝ) (f : ℝ → ℝ) :=
  ContinuousOn f (Icc 0 1) ∧ Tendsto (fun r => D r f) (𝓝[>] 0) (𝓝 0)

lemma Vanishes.scale (h : Vanishes D f) (a : ℝ) (hd : BddForms D) :
    Vanishes D (fun x => a * f x) := by
  obtain ⟨_,_,hh⟩ := hd
  have ht := h.2.const_mul a
  rw [mul_zero] at ht
  exact ⟨continuousOn_const.mul h.1,ht.congr' (hh.mono fun _ h => (h.scale a f).symm)⟩

lemma Vanishes.sub (h : Vanishes D f) (hg : Vanishes D g) (hd : BddForms D) :
    Vanishes D (fun x => f x - g x) := by
  obtain ⟨_,_,hh⟩ := hd
  have ht := h.2.sub hg.2
  rw [sub_zero] at ht
  exact ⟨h.1.sub hg.1,ht.congr' (hh.mono fun _ hl => (hl.sub f g h.1 hg.1).symm)⟩

lemma Vanishes.add (h : Vanishes D f) (hg : Vanishes D g) (hd : BddForms D) :
    Vanishes D (fun x => f x + g x) := by
  simpa [sub_eq_add_neg] using h.sub (hg.scale (-1) hd) hd

lemma Vanishes.congr (h : Vanishes D f) (hd : BddForms D) (he : EqOn f g (Icc 0 1)) :
    Vanishes D g := by
  obtain ⟨_,_,hh⟩ := hd
  have hg := h.1.congr he.symm
  refine ⟨hg,h.2.congr' ?_⟩
  filter_upwards [hh] with r hr
  have hy := hr.bound (fun x => f x - g x) 0 (h.1.sub hg) le_rfl (fun x hx => by simp [he hx])
  rw [hr.sub _ _ h.1 hg,mul_zero,abs_nonpos_iff,sub_eq_zero] at hy
  exact hy

lemma Vanishes.approx (hd : BddForms D) (hf : ContinuousOn f (Icc 0 1))
    (hap : ∀ δ : ℝ, 0 < δ → ∃ g : ℝ → ℝ, Vanishes D g ∧
      ∀ x ∈ Icc (0:ℝ) 1, |f x - g x| ≤ δ) : Vanishes D f := by
  obtain ⟨B,hB,hh⟩ := hd
  refine ⟨hf,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  let δ := ε/(2*B)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨g,hg,h⟩ := hap δ hδ
  filter_upwards [hh,Metric.tendsto_nhds.mp hg.2 (ε/2) (by positivity)] with r hr h₀
  have h₁ := hr.bound (fun x => f x - g x) δ (hf.sub hg.1) hδ.le h
  rw [hr.sub _ _ hf hg.1,show B*δ = ε/2 by unfold δ; field_simp] at h₁
  rw [Real.dist_eq,sub_zero] at h₀ ⊢
  obtain ⟨h₂,h₃⟩ := abs_le.mp h₁
  obtain ⟨h₄,h₅⟩ := abs_lt.mp h₀
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

lemma Vanishes.powers (hd : BddForms D)
    (hs : ∀ a, 0 < a → Vanishes D (fun x => 1/(1+a*x))) (n : ℕ) :
    Vanishes D (fun x => x^n) ∧ ∀ a, 0 < a → Vanishes D (fun x => x^n / (1+a*x)) := by
  have close : ∀ n : ℕ, (∀ a, 0 < a → Vanishes D (fun x => x^n / (1+a*x))) →
      Vanishes D (fun x => x^n) := by
    intro n hn
    refine Vanishes.approx hd (by fun_prop) ?_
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
    have h₀ : ∀ a, 0 < a → Vanishes D (fun x => x^0 / (1+a*x)) :=
      fun a ha => by simpa only [pow_zero] using hs a ha
    exact ⟨close 0 h₀, h₀⟩
  | succ n ih =>
    have h' : ∀ a, 0 < a → Vanishes D (fun x => x^(n+1) / (1+a*x)) := by
      intro a ha
      refine (((ih.1.sub (ih.2 a ha) hd).scale a⁻¹ hd)).congr hd ?_
      intro x hx
      have := hx.1
      change a⁻¹ * (x^n-x^n/(1+a*x)) = x^(n+1)/(1+a*x)
      field_simp
      ring
    exact ⟨close _ h',h'⟩

lemma Vanishes.polynomial (hd : BddForms D)
    (hs : ∀ n : ℕ, Vanishes D (fun x => x^n))
    (hf : ContinuousOn f (Icc 0 1)) : Vanishes D f := by
  have hp : ∀ p : Polynomial ℝ, Vanishes D (fun x => p.eval x) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ih iq =>
      simp only [Polynomial.eval_add]
      exact ih.add iq hd
    | monomial n a =>
      simp only [Polynomial.eval_monomial]
      exact (hs n).scale a hd
  refine Vanishes.approx hd hf ?_
  intro δ hd
  obtain ⟨p,hp'⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf δ hd
  refine ⟨_,hp p,fun x hx => ?_⟩
  rw [abs_sub_comm]
  exact (hp' x hx).le

end Pinch
