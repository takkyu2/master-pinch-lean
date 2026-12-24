module

public import Pinch.WeightedBarrier
public import Pinch.Comparison

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Metric

/-!
This module sums tapered finite-cutoff increments to obtain a logarithm-free
quadratic momentum bound, absorbing polynomial growth in R against the
exponentially decaying relative error on the real axis.
-/

variable {f : ℂ → ℂ} {M K ν R d B p : ℝ}

def stepError (R : ℝ) := 4 * (R+1) * exp (-R)

lemma stepError_bounds (h : 0 ≤ R) : ripple (R+1) + ripple R ≤ stepError R := by
  have h₁ : exp (-(R+1)) ≤ exp (-R) := exp_le_exp.mpr (by linarith)
  unfold ripple stepError
  nlinarith [exp_pos (-R),mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1+(R+1))]

lemma stepError_grow (h : 0 ≤ R) (hm : 0 ≤ M) (hn : 0 < ν) (hn' : ν ≤ 1) :
    2*M * exp (2*((R+1)/ν)) ≤ stepError R*M * ν * exp (4*(R+1)/ν) := by
  have h₁ : 1 ≤ ν * exp (1/ν) := by
    rw [mul_comm,← div_le_iff₀ hn]
    linarith [add_one_le_exp (1/ν)]
  have h₂ : exp (1/ν + 2*((R+1)/ν)) ≤ exp (-R)*exp (4*(R+1)/ν) := by
    rw [← exp_add,exp_le_exp]
    field_simp
    nlinarith
  calc
    _ ≤ (ν * exp (1/ν)) * (2*M * exp (2*((R+1)/ν))) :=
      le_mul_of_one_le_left (by positivity) h₁
    _ = 2*M*ν * exp (1/ν + 2*((R+1)/ν)) := by rw [exp_add]; ring
    _ ≤ 4*(R+1)*M*ν * (exp (-R)*exp (4*(R+1)/ν)) := by gcongr; linarith
    _ = _ := by unfold stepError; ring

def stepPrice (d R : ℝ) := (512*exp 3 / d^2) * ((R+1)^3 * exp (-R))

lemma stepPrice_sum (d : ℝ) : Summable (fun n : ℕ => stepPrice d n) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 3
    (show ‖exp (-1)‖ < 1 by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_lt_one_iff]; norm_num)
  have hh := ((summable_nat_add_iff 1).mpr h).mul_left (exp 1)
  apply (hh.mul_left (512*exp 3 / d^2)).congr
  intro n
  simp only [stepPrice,← exp_nat_mul,Nat.cast_add,Nat.cast_one]
  rw [← mul_assoc (exp 1),mul_comm (exp 1),mul_assoc,← exp_add]
  ring_nf

lemma weighted_step (hf : DifferentiableOn ℂ f (closedBall 0 d))
    (he : ∀ z, f (-z) = f z) (h : 0 ≤ R) (hm : 0 ≤ M)
    (hn : 0 < ν) (hn' : ν ≤ 1) (hd : 0 < d) (hd' : d ≤ 1)
    (ha : ∀ z : ℂ, ‖z‖ ≤ d → ‖f z‖ ≤ 2*M * exp (2*((R+1)/ν)))
    (hr : ∀ x ∈ Icc (0:ℝ) d, ‖f x‖ ≤ stepError R*M*(ν + x))
    (hp : p ∈ Icc 0 d) :
    ‖f p - f 0‖ ≤ stepPrice d R * (M * p^2 / ν) := by
  let g := fun z : ℂ => f (↑d * z)
  have hu (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖(d:ℂ) * z‖ ≤ d := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    exact mul_le_of_le_one_right hd.le hz
  have hg : DifferentiableOn ℂ g (closedBall 0 1) :=
    hf.comp (by fun_prop : DifferentiableOn ℂ (fun z : ℂ => ↑d*z) _)
      (fun z hz => by simpa using hu z (by simpa using hz))
  have hge (z : ℂ) : g (-z) = g z := by simp [g,he]
  have hk : 1 ≤ 4*(R+1)/ν := (le_div_iff₀ hn).mpr (by linarith)
  have hs : 1/(4*(R+1)/ν) ≤ ν := by
    rw [one_div,inv_div]
    exact div_le_self hn.le (by linarith)
  have hb : 0 ≤ stepError R*M := by unfold stepError; positivity
  have hgr (x : ℝ) (hx : |x| ≤ 1) : ‖g x‖ ≤ stepError R*M*(ν + |x|) := by
    have h₀ : |d*x| ≤ d := by
      have := hu (↑x) (by simpa using hx)
      rw [← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs] at this
      exact this
    have h₁ : |d*x| ≤ |x| := by
      rw [abs_mul,abs_of_pos hd]
      exact mul_le_of_le_one_left (abs_nonneg _) hd'
    have heq : g x = f (↑|d*x|) := by
      unfold g
      rw [← Complex.ofReal_mul]
      rcases le_total 0 (d*x) with hx'|hx'
      · rw [abs_of_nonneg hx']
      · rw [abs_of_nonpos hx',Complex.ofReal_neg,he]
    rw [heq]
    exact (hr _ ⟨abs_nonneg _,h₀⟩).trans (mul_le_mul_of_nonneg_left (by linarith) hb)
  have hgp : |p/d| ≤ 1 := by
    rw [abs_div,abs_of_nonneg hp.1,abs_of_pos hd,div_le_iff₀ hd,one_mul]; exact hp.2
  have h' := weighted_change hg hge hk hb hn hs
    (fun z hz => (ha _ (hu z hz)).trans (stepError_grow h hm hn hn')) hgr hgp
  have heq : g (↑(p/d)) = f p := by
    unfold g; rw [← Complex.ofReal_mul,mul_div_cancel₀ _ hd.ne']
  rw [heq,show g 0 = f 0 by simp [g]] at h'
  refine h'.trans (le_of_eq ?_)
  unfold stepError stepPrice
  field_simp
  ring

def axisCost (d : ℝ) := 1 + ∑' n : ℕ, stepPrice d n

lemma axisCost_pos (d : ℝ) : 0 < axisCost d := by
  exact add_pos_of_pos_of_nonneg one_pos (tsum_nonneg fun n => by unfold stepPrice; positivity)

variable {Y : ℝ → ℝ → ℝ}

lemma logFree_change (hd : 0 < d) (hd' : d ≤ 1) (hB : 0 < B) (hm : B ≤ M)
    (hn : 0 < ν) (hn' : ν ≤ 1) (hr : ∀ x ∈ Icc (0:ℝ) d, 0 ≤ Y ν x ∧ Y ν x ≤ M*(ν+x))
    (ha : ∀ R, 0 < R → ShortApprox Y d B ν R) (hp : p ∈ Icc 0 d) :
    |Y ν p - Y ν 0| ≤ axisCost d * (M * p^2 / ν) := by
  have hm' := hB.trans_le hm
  have h (n : ℕ) : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (closedBall 0 d) ∧
      (∀ z, f (-z) = f z) ∧
      (∀ z : ℂ, ‖z‖ ≤ d → ‖f z‖ ≤ B * exp (2*(n/ν))) ∧
      (∀ p ∈ Icc 0 d, ‖f p - ↑(Y ν p)‖ ≤ ripple n * Y ν p) ∧ (n = 0 → f = 0) := by
    rcases eq_or_ne n 0 with eq|ne
    · subst n
      refine ⟨0,differentiableOn_const _,fun z => rfl,fun z _ => by simp [hB.le],?_,fun _ => rfl⟩
      intro x hx; simp [ripple,abs_of_nonneg (hr x hx).1]
    obtain ⟨f,hf,he,hb,hy⟩ := ha n (by positivity)
    exact ⟨f,hf,he,hb,hy,fun hn => (ne hn).elim⟩
  choose f hf he hb hy h₀ using h
  let g : ℕ → ℂ := fun n => f n p - f n 0
  have hx₀ : (0:ℝ) ∈ Icc 0 d := ⟨le_rfl,hd.le⟩
  have hlim (x : ℝ) (hx : x ∈ Icc 0 d) :
      Tendsto (fun n => f n x) atTop (𝓝 (↑(Y ν x))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => hy n x hx) ?_
    simpa using (ripple_small.comp tendsto_natCast_atTop_atTop).mul_const (Y ν x)
  have hg : Tendsto g atTop (𝓝 (↑(Y ν p) - ↑(Y ν 0) : ℂ)) := by
    simpa [g] using (hlim p hp).sub (hlim 0 hx₀)
  have hs (n : ℕ) :
      dist (g n) (g (n+1)) ≤ stepPrice d n * (M * p^2 / ν) := by
    rw [dist_comm,dist_eq_norm_sub]
    change ‖f (n+1) p - f (n+1) 0 - (f n p - f n 0)‖ ≤ _
    rw [sub_sub_sub_comm]
    apply weighted_step (f:=fun z => f (n+1) z - f n z)
      ((hf _).sub (hf _)) (fun z => by simp [he]) (by positivity) hm'.le hn hn' hd hd' _ _ hp
    · intro z hz
      have h₁ := hb (n+1) z hz
      rw [Nat.cast_add,Nat.cast_one] at h₁
      refine (norm_sub_le_of_le h₁ (hb n z hz)).trans ?_
      rw [mul_assoc 2 M,two_mul (M*_)]
      apply add_le_add
      · gcongr
      · gcongr; linarith
    intro x hx
    have h₁ := hy (n+1) x hx
    rw [Nat.cast_add,Nat.cast_one] at h₁
    refine (norm_sub_le_norm_sub_add_norm_sub _ (↑(Y ν x)) _).trans ?_
    rw [norm_sub_rev _ (f n x)]
    refine (add_le_add h₁ (hy n x hx)).trans ?_
    rw [← add_mul,mul_assoc (stepError _)]
    exact mul_le_mul (stepError_bounds (by positivity)) (hr x hx).2 (hr x hx).1
      (by unfold stepError; positivity)
  have hb' (n : ℕ) : ‖g n‖ ≤ axisCost d * (M * p^2 / ν) := by
    have h₁ := dist_le_range_sum_dist g n
    have hg₀ : g 0 = 0 := by simp [g,h₀ 0 rfl]
    rw [hg₀,dist_zero_left] at h₁
    refine h₁.trans ((Finset.sum_le_sum (s:=Finset.range n) (fun i _ => hs i)).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (((stepPrice_sum d).sum_le_tsum _
      (fun _ _ => by unfold stepPrice; positivity)).trans
      (le_add_of_nonneg_left zero_le_one)) (by positivity)
  have ht := le_of_tendsto hg.norm (Eventually.of_forall hb')
  rwa [← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs] at ht

end Pinch
