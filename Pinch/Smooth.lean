module

public import Pinch.CutBox

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

variable {ι : Type*} [Fintype ι] {H : Matrix ι ι ℂ} {N : ι → ℝ}
    {r : ℕ} {C t ε : ℝ} {q : ι → Fin (r+1) → ℝ}

def boxRamp (t x : ℝ) := min (x/t) 1
def weightedQ (q : ι → Fin (r+1) → ℝ) (t : ℝ) (i : ι) :=
  ∑ k, boxRamp t k.val * q i k

omit [Fintype ι] in
lemma weightedQ_eq (q : ι → Fin (r+1) → ℝ) (t : ℝ) (i : ι) :
    weightedQ q t i = ∑ k : Fin r, boxRamp t (k.val+1) * q i k.succ := by
  simp [weightedQ,Fin.sum_univ_succ,boxRamp]

lemma boxRamp_lip (ht : 0 < t) (x y : ℝ) : |boxRamp t x - boxRamp t y| ≤ |x-y|/t := by
  rw [← abs_of_pos ht,← abs_div,sub_div,abs_of_pos ht]
  unfold boxRamp
  rcases le_total (x/t) 1 with hx|hx <;> rcases le_total (y/t) 1 with hy|hy <;>
    rw [abs_le] <;> constructor <;> grind

omit [Fintype ι] in
lemma weightedQ_diff (ht : 0 < t) {i j : ι} (hc : (∑ k, (q i k - q j k)) = 0)
    (hd : ∃ y : ℝ, ∑ k, |(k.val:ℝ)-y| * |q i k-q j k| ≤ C) :
    |weightedQ q t i-weightedQ q t j| ≤ C/t := by
  obtain ⟨y,hy⟩ := hd
  have he : weightedQ q t i - weightedQ q t j =
      ∑ k, (boxRamp t k.val - boxRamp t y)*(q i k-q j k) := by
    simp_rw [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hc,mul_zero,sub_zero,
      mul_sub,Finset.sum_sub_distrib]
    rfl
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (div_le_div_of_nonneg_right hy ht.le))
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro k _
  rw [abs_mul,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (boxRamp_lip ht _ _) (abs_nonneg _)

def strip (r : ℕ) (t : ℝ) := Finset.univ.filter fun k : Fin r => (k.val:ℝ)+1 ≤ t

lemma strip_size (r : ℕ) (ht : 0 < t) : ((strip r t).card : ℝ) ≤ t := by
  have hc : (strip r t).card ≤ (Finset.range ⌊t⌋₊).card := by
    refine Finset.card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn
    intro k hk
    rw [Finset.mem_coe,Finset.mem_range]
    exact Nat.le_floor (n:=k.val+1) (by simpa using (Finset.mem_filter.mp hk).2)
  rw [Finset.card_range] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le ht.le)

omit [Fintype ι] in
lemma strip_bound (ht : 0 < t) (hC : 0 < C) (i : ι)
    (hn : N i = ∑ k : Fin r, q i k.succ)
    (hq : ∀ k : Fin r, |q i k.succ| ≤ C*r) :
    |weightedQ q t i-N i| ≤ t*(C*r) := by
  rw [hn,weightedQ_eq,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (k : Fin r) : |boxRamp t (k.val+1) * q i k.succ - q i k.succ| ≤
      if (k.val:ℝ)+1 ≤ t then C*r else 0 := by
    split_ifs with h
    · have hr : 0 ≤ boxRamp t (k.val+1) := by unfold boxRamp; positivity
      have hu : boxRamp t (k.val+1) ≤ 1 := min_le_right ..
      rw [← sub_one_mul,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)).trans
        (hq k)
    · simp [boxRamp,min_eq_right ((one_le_div ht).mpr (le_of_not_ge h))]
  refine (Finset.sum_le_sum (fun k _ => h k)).trans ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (strip_size r ht) (by positivity)

lemma weightedQ_row (t : ℝ) (i : ι)
    (hw : ∀ k : Fin r, ∑ j, (if q i k.succ = q j k.succ then 0 else ‖H i j‖) ≤ C*r) :
    ∑ j, (if weightedQ q t i = weightedQ q t j then 0 else ‖H i j‖) ≤ C*(r:ℝ)^2 := by
  let f := fun (j : ι) (k : Fin r) => if q i k.succ = q j k.succ then (0:ℝ) else ‖H i j‖
  have hn (j k) : 0 ≤ f j k := by unfold f; split <;> positivity
  have h (j) : (if weightedQ q t i = weightedQ q t j then 0 else ‖H i j‖) ≤ ∑ k, f j k := by
    split_ifs with h
    · exact Finset.sum_nonneg fun k _ => hn j k
    have hd : ∃ k : Fin r, q i k.succ ≠ q j k.succ := by
      by_contra! he
      apply h
      simp_rw [weightedQ_eq,he]
    obtain ⟨k,hk⟩ := hd
    simpa [f,hk] using
      Finset.single_le_sum (f:=f j) (fun k _ => hn j k) (Finset.mem_univ k)
  refine (Finset.sum_le_sum (fun j _ => h j)).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun k _ => hw k)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem Layers.smooth (h : Layers H N r C) (hC : 0 < C) (hr : 0 < (r:ℝ)) (he : 0 < ε) :
    SmoothBox H N r ε (max C (C^2/ε)) := by
  obtain ⟨q,hn,hq,hw,hd⟩ := h
  let t := ε/C*r
  have ht : 0 < t := by unfold t; positivity
  refine ⟨weightedQ q t, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · exact (strip_bound ht hC i (hn i) (hq i)).trans_eq (by unfold t; field_simp)
  · have hh := weightedQ_diff ht (hd i j hij).1 (hd i j hij).2
    refine (mul_le_mul_of_nonneg_left hh hr.le).trans (le_trans ?_ (le_max_right ..))
    exact le_of_eq (by unfold t; field_simp)
  · exact (weightedQ_row t i (hw i)).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))

section
open Matrix
variable {Ω : ℕ → Type*} [∀ j, Fintype (Ω j)] {G : ∀ j, Matrix (Ω j) (Ω j) ℂ}
    {ψ : ∀ j, Ω j → ℂ} {M : ∀ j, Ω j → ℝ} {R : ℕ → ℕ} {P : ℝ → ℝ}
    {l u δ : ℝ}

theorem concentration (hr : Tendsto R atTop atTop)
    (hc : SeparatedBoxes G M (fun j => (R j:ℝ)) P)
    (hl : Tendsto (fun h => (P 0-P (-h))/h) (𝓝[>] (0:ℝ)) (𝓝 l))
    (hu : Tendsto (fun h => (P h-P 0)/h) (𝓝[>] (0:ℝ)) (𝓝 u))
    (hδ : 0 < δ) (hC : 0 < C)
    (hg : ∀ᶠ j in atTop, (G j)ᴴ = G j ∧ G j *ᵥ ψ j = 0 ∧ sqMass (ψ j) = 1 ∧
      Layers (G j) (M j) (R j) C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, deviation (ψ j) (M j) (R j) l u δ ≤
      2 * exp (-(c * (R j:ℝ)^3)) := by
  have hr' : Tendsto (fun j => (R j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  apply box_tails hr' (cut_pressure hr' hc) hl hu hδ (hC.trans_le (le_max_left C (C^2/(δ/8))))
  filter_upwards [hg,hr'.eventually (eventually_gt_atTop 0)] with j hj h
  exact ⟨hj.1,hj.2.1,hj.2.2.1,hj.2.2.2.smooth hC h (by positivity)⟩

end

end Pinch
