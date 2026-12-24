module

public import Pinch.Bulk

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open scoped Matrix
open ProbabilityTheory

variable {ι : Type*} [Fintype ι]

lemma weighted_sq (w x y : ι → ℝ) (h : ∀ i, 0 ≤ w i) :
    (∑ i, w i * x i * y i)^2 ≤ (∑ i, w i * x i^2) * ∑ i, w i * y i^2 := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => √(w i)*x i) (fun i => √(w i)*y i)
  have he (i : ι) : √(w i)*x i*(√(w i)*y i) = w i*x i*y i := by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (h i),mul_assoc]
  simpa only [he, mul_pow, Real.sq_sqrt (h _)] using hc

lemma row_sq (P : Matrix ι ι ℝ) (hp : ∀ i j, 0 ≤ P i j) (hr : ∀ i, ∑ j, P i j = 1)
    (g : ι → ι → ℝ) (i : ι) :
    (∑ j, P i j * g i j)^2 ≤ ∑ j, P i j * (g i j)^2 := by
  simpa only [mul_one,one_pow,hr,one_mul] using
    weighted_sq (P i) (fun _ => 1) (g i) (hp i)

lemma pair_sq (w : ι → ℝ) (P : Matrix ι ι ℝ) (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ i j, 0 ≤ P i j) (hs : ∀ j, ∑ i, w i * P i j = w j)
    (g : ι → ι → ℝ) (y : ι → ℝ) :
    (∑ i, w i * ∑ j, P i j * g i j * y j)^2 ≤
      (∑ i, w i * ∑ j, P i j * (g i j)^2) * ∑ j, w j * (y j)^2 := by
  have he : (∑ i, ∑ j, w i * P i j * (y j)^2) = ∑ j, w j * (y j)^2 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,hs]
  have h := weighted_sq (fun x : ι × ι => w x.1 * P x.1 x.2)
    (fun x => g x.1 x.2) (fun x => y x.2) (fun x => mul_nonneg (hw _) (hp _ _))
  simp only [Fintype.sum_prod_type,he] at h
  simpa only [Finset.mul_sum,mul_assoc] using h

lemma edge_estimate {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {X : ℕ → Ω → ℝ} {V B C r : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (h : MixingEdges ρ X V B C r) (k : ℕ) :
    |blockCov ρ X (k+1) / V| ≤ B*C*r^k := by
  obtain ⟨ι,hf,hd,w,P,g,hV,hw,_,hp,hrow,hs,hz,hb,hc,he⟩ := h
  let f := fun i => ∑ j, P i j * g i j
  have hf' : (∑ i, w i * (f i)^2) ≤ B := by
    refine le_trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (row_sq P hp hrow g i) (hw i)) hb
  have hy := (hc k f hz).trans (mul_le_mul_of_nonneg_left hf' (sq_nonneg _))
  have hq := (pair_sq w P hw hp hs g ((P^k) *ᵥ f)).trans
    (mul_le_mul hb hy (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)) hB)
  have hident := he k id id measurable_id measurable_id
  simp only [id_eq,stepNoise,div_mul_div_comm,Real.mul_self_sqrt hV.le,integral_div] at hident
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  unfold blockCov covariance
  simp only [Pi.sub_apply]
  rw [hident]
  exact hq.trans (le_of_eq (by ring))

theorem mixing_decay {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ρ : ∀ n, Measure (Ω n)}
    {X : ∀ n, ℕ → Ω n → ℝ} {V : ℕ → ℝ} {μ : Measure ℝ} {D Δ B C r : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hr : r ∈ Ico (0:ℝ) 1) (hm : ∀ᶠ n in atTop, MixingEdges (ρ n) (X n) (V n) B C r)
    (hl : ∀ k, Tendsto (fun n => blockCov (ρ n) (X n) k / V n) atTop (𝓝 (corr μ D Δ k))) :
    (∀ i : ℕ, |corr μ D Δ (i+1)| ≤ B*C*r^i) ∧
    Summable (fun i : ℕ => ((i:ℝ)+1)*|corr μ D Δ (i+1)|) := by
  have h (i : ℕ) := le_of_tendsto (hl (i+1)).abs (hm.mono fun n hn =>
    edge_estimate hB hC hr.1 hn i)
  refine ⟨h,?_⟩
  have hsum := (hasSum_coe_mul_geometric_of_norm_lt_one (r:=r)
    (by rw [Real.norm_of_nonneg hr.1]; exact hr.2)).summable
  have hs := (hsum.add (summable_geometric_of_lt_one hr.1 hr.2)).mul_left (B*C)
  exact hs.of_nonneg_of_le (fun i => by positivity) fun i =>
    (mul_le_mul_of_nonneg_left (h i) (by positivity : 0 ≤ (i:ℝ)+1)).trans
      (le_of_eq (by ring))

end Pinch
