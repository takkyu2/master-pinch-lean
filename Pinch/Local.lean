module

public import Pinch.Barrier
public import Pinch.Spectral

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

def width (ν : ℝ) := ν * ell ν ^ 2
def cost := 32 * exp 3

variable {μ : Measure ℝ} {s : ℝ → Measure ℝ} {a A M ν v p : ℝ}

lemma cost_pos : 0 < cost := by unfold cost; positivity

lemma ell_one (hv : v ≤ 1) (h : 0 < v) : 1 ≤ ell v := by
  unfold ell
  linarith [log_nonpos h.le hv]

lemma ell_anti (hn : 0 < ν) (hv : ν ≤ v) : ell v ≤ ell ν :=
  sub_le_sub_left (log_le_log hn hv) _

lemma width_lo (hn : 0 < ν) (hn' : ν ≤ 1) : ν ≤ width ν :=
  le_mul_of_one_le_right hn.le (one_le_pow₀ (ell_one hn' hn))

lemma ell_top : Tendsto ell (𝓝[>] 0) atTop :=
  tendsto_atTop_add_const_left _ 1 (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
    |>.congr' (.of_forall fun x => by simp [ell,sub_eq_add_neg])

lemma log_power (n : ℕ) : Tendsto (fun x => x * ell x ^ n) (𝓝[>] 0) (𝓝 0) := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp ell_top).mul_const (exp 1)
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  simp only [Function.comp_apply,mul_assoc,← exp_add,ell]
  rw [show -(1-log x)+1 = log x by ring,exp_log hx,mul_comm]

lemma width_zero : Tendsto width (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨log_power 2,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with x hx
  exact hx.1.trans_le (width_lo hx.1 hx.2.le)

lemma response_zero (μ : Measure ℝ) (s : ℝ → Measure ℝ) (ν : ℝ) :
    response μ s ν 0 = F μ 0 ν := by simp [response]

lemma response_pos (μ : Measure ℝ) (s : ℝ → Measure ℝ) (ν : ℝ) (hp : 0 < p) :
    response μ s ν p = ward (s p) p ν := by simp [response,hp.ne',abs_of_pos hp]

lemma response_even (μ : Measure ℝ) (s : ℝ → Measure ℝ) (ν p : ℝ) :
    response μ s ν (-p) = response μ s ν p := by simp [response]

lemma response_nonneg (hs : Densities s) (μ : Measure ℝ) (hn : 0 < ν) (hp : |p| ≤ 1) :
    0 ≤ response μ s ν p := by
  unfold response
  split_ifs with h
  · exact D_le _ _ hn
  · have h' := abs_pos.mpr h
    exact ((hs _ ⟨h',hp⟩).bounds h'.ne' hn).1

lemma response_mono (hs : Densities s) (μ : Measure ℝ) (hp : p ≠ 0)
    (hp' : |p| ≤ 1) (hn : 0 < ν) (hv : ν ≤ v) :
    response μ s ν p ≤ response μ s v p := by
  have h' := abs_pos.mpr hp
  simpa [response,hp] using (hs _ ⟨h',hp'⟩).mono h'.ne' hn hv

def OnDisk (μ : Measure ℝ) (s : ℝ → Measure ℝ) (a A ν : ℝ) :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.closedBall 0 1) ∧ (∀ z, f (-z) = f z) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ A / ν^3) ∧
    ∀ x : ℝ, |x| ≤ 1 → f x = ↑(response μ s ν (a*ν*x))

lemma scaled_mem (ha : 0 < a) (hn : 0 < ν) (hp : |p| ≤ a*ν) :
    |p/(a*ν)| ≤ 1 := by
  rw [abs_div,abs_of_pos (mul_pos ha hn),div_le_iff₀ (by positivity),one_mul]
  exact hp

lemma OnDisk.rough (hd : OnDisk μ s a A ν) (ha : 0 < a) (hn : 0 < ν)
    (hp : |p| ≤ a*ν) : |response μ s ν p| ≤ A/ν^3 := by
  obtain ⟨f,_,_,hf,hr⟩ := hd
  have hm := scaled_mem ha hn hp
  have hu := hf (p/(a*ν):ℝ) (by rw [Complex.norm_real,Real.norm_eq_abs]; exact hm)
  rwa [hr _ hm,mul_div_cancel₀ _ (by positivity),Complex.norm_real,Real.norm_eq_abs] at hu

lemma ratio_bound (hA : 0 < A) (hn : 0 < ν) (hm : A*ν ≤ M) :
    A/ν^3 ≤ M * exp (4 * ell ν) := by
  have h : exp (-4 * log ν) = 1/ν^4 := by
    rw [neg_mul,exp_neg,show (4:ℝ) = ↑(4:ℕ) by norm_num,exp_nat_mul,exp_log hn,one_div]
  calc
    _ = A*ν*exp (-4*log ν) := by rw [h]; field_simp
    _ ≤ M * exp (4*ell ν) := by
      have : 0 < M := (mul_pos hA hn).trans_le hm
      exact mul_le_mul hm (exp_le_exp.mpr (by unfold ell; linarith)) (exp_pos _).le this.le

theorem OnDisk.change (hd : OnDisk μ s a A ν) (ha : 0 < a) (hA : 0 < A)
    (hn : 0 < ν) (hn' : ν ≤ 1) (hm : A*ν ≤ M)
    (hu : ∀ q : ℝ, |q| ≤ a*ν → |response μ s ν q| ≤ M)
    (hp : |p| ≤ a*ν) :
    |response μ s ν p - F μ 0 ν| ≤ cost * M * (p/(a*ν))^2 * (ell ν)^2 := by
  obtain ⟨f,hf,he,hf',hr⟩ := hd
  have hu' (x : ℝ) (hx : |x| ≤ 1) : ‖f x‖ ≤ M := by
    rw [hr x hx,Complex.norm_real,Real.norm_eq_abs]
    apply hu
    rw [abs_mul,abs_of_pos (mul_pos ha hn)]
    exact mul_le_of_le_one_right (by positivity) hx
  have h := axis_change hf he (by linarith [ell_one hn' hn] : 1 ≤ 4*ell ν)
    ((mul_pos hA hn).le.trans hm) (fun z hz => (hf' z hz).trans (ratio_bound hA hn hm))
    hu' (scaled_mem ha hn hp)
  rw [hr _ (scaled_mem ha hn hp),mul_div_cancel₀ _ (by positivity),← Complex.ofReal_zero,
    hr 0 (by simp),mul_zero,response_zero,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] at h
  exact h.trans_eq (by unfold cost; ring)

theorem OnDisk.sharp (hd : OnDisk μ s a A ν) (ha : 0 < a) (hA : 0 < A)
    (hn : 0 < ν) (hn' : ν ≤ 1) {T : ℝ} (ht : A ≤ T)
    (hu : ∀ q : ℝ, |q| ≤ a*ν → |response μ s ν q| ≤ T * width ν)
    (hp : |p| ≤ a*ν) :
    |response μ s ν p - F μ 0 ν| ≤ cost * T * (p/a)^2 * ell ν ^ 4 / ν := by
  have hm : A*ν ≤ T * width ν :=
    mul_le_mul ht (width_lo hn hn') hn.le (hA.le.trans ht)
  exact (hd.change ha hA hn hn' hm hu hp).trans_eq (by unfold width; field_simp)

end Pinch
