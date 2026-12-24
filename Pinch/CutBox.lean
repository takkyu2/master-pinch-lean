module

public import Pinch.Pressure

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Matrix

lemma energy_add {ι : Type*} [Fintype ι] (I O : Matrix ι ι ℂ) (x : ι → ℂ) :
    energyQ (I+O) x = energyQ I x + energyQ O x := by
  rw [energyQ,add_mulVec,dotProduct_add,Complex.add_re]
  rfl

lemma cut_trial {ι : Type*} [Fintype ι] {H I O W : Matrix ι ι ℂ}
    {N : ι → ℝ} {B R e₀ e o t G : ℝ}
    (hs : H = I+O+W) (hw : Wᴴ = W) (hr : ∀ i, ∑ k, ‖W i k‖ ≤ B*R)
    (ho : ∀ x, o*sqMass x ≤ energyQ O x)
    (hg : ∀ x, -G*sqMass x ≤ energyQ H x)
    (hy : ∃ y, sqMass y = 1 ∧ energyQ I y + energyQ O y ≤ e₀ + o)
    (hi : ∀ x, e*sqMass x ≤ energyQ I x - t*meanQ N x) (x : ι → ℂ) :
    (e-e₀-G-2*B*R) * sqMass x ≤ energyQ H x - t*meanQ N x := by
  have hb (w) := abs_le.mp (row_bound (H:=W) (w:=fun i j => ‖W i j‖)
    (fun _ _ => le_rfl) (hermitian_norm hw) hr w)
  obtain ⟨y,hy,h⟩ := hy
  have hi' := hg y
  have hh := (hb y).2
  rw [hs,energy_add,energy_add,hy] at hi'
  rw [hy] at hh
  have he : -e₀-G-B*R ≤ o := by linarith
  rw [hs,energy_add,energy_add]
  linarith [mul_le_mul_of_nonneg_right he (sqMass_nn x), ho x, hi x,(hb x).1]

variable {ι : ℕ → Type*} [∀ j, Fintype (ι j)] {H : ∀ j, Matrix (ι j) (ι j) ℂ}
    {ψ : ∀ j, ι j → ℂ} {N : ∀ j, ι j → ℝ} {R : ℕ → ℝ} {P : ℝ → ℝ}
    {l u n B δ : ℝ}

theorem cut_pressure (hr : Tendsto R atTop atTop) (hc : SeparatedBoxes H N R P) :
    BoxPressure H N R P := by
  obtain ⟨I,O,W,e,o,G,B,hg,hp,hc⟩ := hc
  have hp₀ := hp.self_of_nhds
  filter_upwards [hp] with t ht
  intro ε hε
  have hh := (((ht.1.sub hp₀.1).sub hg).sub (hr.const_div_atTop (2*B)))
  rw [sub_zero,sub_zero,neg_sub_neg] at hh
  filter_upwards [ht.2,hc,hh.eventually_const_lt (sub_lt_self _ hε),
    hr.eventually (eventually_gt_atTop 0)] with j hi hj he hr'
  intro x
  obtain ⟨hs,hw,hw',ho,hg',hy⟩ := hj
  have h := cut_trial hs hw hw' ho hg' hy hi x
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sqMass_nn x)) h
  field_simp at he
  linarith

end Pinch
