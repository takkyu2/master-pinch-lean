module

public import Pinch.Cone
public import Pinch.Range
public import Pinch.Compactness

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Metric

variable {μ : Measure ℝ} {s : ℝ → Measure ℝ} {a C v ν : ℝ}

lemma operator_channel {ι A : Type*} [Fintype ι] [CStarAlgebra A] {X : ι → A}
    {B : A} {P : Finset ι} {N : ι → Finset ι} {d : ι → ℝ} {J L R : ℝ}
    {ω : A →L[ℂ] ℂ} {H : ℂ → ℂ} {i : ι} {r : ℕ}
    (hJ : 0 < J) (hL : 0 < L) (hC : 2*J^2 ≤ C) (hv : speed J L R ≤ v)
    (hω : ‖ω‖ ≤ 1) (hs : ShortRange X B P N d J L R) (hd : 8*a*v*r ≤ d i)
    (hH : DifferentiableOn ℂ H (ball 0 1))
    (hH' : ∀ z : ℂ, ‖z‖ < 1 → ‖H z‖ ≤ C * exp (‖z‖ * r)) :
    Channel C v a r (fun t => ω (bracket (X i) (evolve (∑ j ∈ P, X j) B t))) H := by
  classical
  refine ⟨?_,hH,hH',?_⟩
  · have ht : Continuous (evolve (∑ j ∈ P, X j) B) :=
      continuous_iff_continuousAt.mpr fun t => (evolve_ode _ _ t).continuousAt
    exact (ω.continuous.comp ((continuous_const.mul ht).sub (ht.mul continuous_const))).measurable
  · intro t ht
    refine (ω.le_of_opNorm_le hω _).trans ?_
    rw [one_mul]
    refine (hs.cone hJ hL ht.le i).trans (mul_le_mul hC
      (min_le_min le_rfl (exp_le_exp.mpr ?_)) (by positivity) (by linarith [sq_nonneg J]))
    linarith [mul_le_mul_of_nonneg_right hv ht.le]

lemma BoxKernel.analytic {g : ℝ → ℂ → ℂ} (h : BoxKernel a C v g)
    (hC : 0 < C) (ha : 0 < a) (hn : 0 < ν) (hn' : ν ≤ 1)
    (hv : ν ≤ 2*v) (h₁ : 2*a*ν ≤ 1) :
    DifferentiableOn ℂ (g ν) (ball 0 (2*a*ν)) ∧
    ∀ z ∈ ball (0:ℂ) (2*a*ν), ‖g ν z‖ ≤ (C+2*C^3/a^2)/ν^3 := by
  obtain ⟨ι,A,hi,hA,X,P,N,ω,J,L,R,d,i,B,δ,H,D,hJ,hL,hc,hv',hω,hD,hD',_,hd,ho,hg⟩ := h
  rw [funext (hg ν)]
  exact retarded_analytic hC ha hn hn' hv h₁ hD hD' hd (fun r k =>
    operator_channel hJ hL hc hv' hω (ho r k).1 (ho r k).2.1 (ho r k).2.2.1 (ho r k).2.2.2)

theorem box_disk (ha : 0 < a) (hC : 0 < C) (hv : 0 < v) (h : BoxLimit μ s a C v) :
    LocalDisk μ s a (C + 2*C^3/a^2) := by
  obtain ⟨g,hg,hlim⟩ := h
  filter_upwards [hlim,Ioo_mem_nhdsGT one_pos,Ioo_mem_nhdsGT (by positivity : 0 < 2*v),
    Ioo_mem_nhdsGT (by positivity : 0 < 1/(2*a))] with ν hh hn hv' h₁
  have hsmall : 2*a*ν ≤ 1 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ (by positivity : 0 < 2*a)).mp h₁.2).le
  have hf (n) := (hg n).analytic hC ha hn.1 hn.2.le hv'.2.le hsmall
  obtain ⟨f,hf',hb,hr⟩ := disk_compactness (f:=fun n => g n ν)
    (fun n => (hf n).1) (fun n => (hf n).2)
  apply make_disk ha hn.1 hf' hb
  intro p hp
  obtain ⟨q,hq,hq'⟩ := hh p hp
  refine (hr (p : ℂ) ?_ (fun n => ↑(q n)) _ (Complex.continuous_ofReal.continuousAt.tendsto.comp hq) hq').symm
  rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
  nlinarith [hn.1]

end Pinch
