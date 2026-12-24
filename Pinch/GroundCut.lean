module

public import Pinch.Separate

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

open Matrix
open scoped Matrix.Norms.L2Operator

lemma biased_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (M : ι → ℝ) (t : ℝ) (x : ι → ℂ) :
    bottomEnergy (biased H M t) * sqMass x ≤ energyQ H x - t*meanQ M x := by
  have hh : (biased H M t).IsHermitian := by
    have hd : (Matrix.diagonal (fun i => (M i:ℂ))).IsHermitian := by
      rw [IsHermitian,Matrix.diagonal_conjTranspose]
      congr 1
      ext
      simp
    exact hH.sub (hd.smul (k:=t) (show star t = t from rfl))
  have ho := (ground_energy hh).1 x
  have he : energyQ (diagonal (fun i => (M i:ℂ))) x = meanQ M x := by
    simpa [meanQ,mul_comm] using spectral_form (1:Matrix ι ι ℂ) M x
  rwa [biased,energy_sub,energy_smul,he] at ho

theorem cell_concentration {N d R : ℕ} [NeZero d] {J l u δ : ℝ}
    {L r : ℕ → ℕ} {P : ℝ → ℝ} {b : ∀ j, Fin N → Cell (L j)}
    {T : ∀ j, Cell (L j) → Matrix (Config (L j) d) (Config (L j) d) ℂ}
    {n : ∀ j, Cell (L j) → Fin d → ℝ} {ψ : ∀ j, Config (L j) d → ℂ} {G : ℕ → ℝ}
    (hJ : 0 < J) (hδ : 0 < δ) (hr : Tendsto r atTop atTop)
    (hh : ∀ᶠ j in atTop, r j ≤ L j+1 ∧ CellTerms (T j) (n j) (b j) R J ∧
      (∑ a, T j a) *ᵥ ψ j = 0 ∧ sqMass (ψ j) = 1 ∧
      ∀ x, -(G j)*sqMass x ≤ energyQ (∑ a, T j a) x)
    (hg : Tendsto (fun j => G j / (r j:ℝ)^2) atTop (𝓝 0))
    (hp : ∀ᶠ t in 𝓝 (0:ℝ), Tendsto (fun j => bottomEnergy
      (biased (openBox (r j) (b j) (T j)) (totalIn (r j) (n j)) t) / (r j:ℝ)^2) atTop (𝓝 (-P t)))
    (hl : Tendsto (fun h => (P 0-P (-h))/h) (𝓝[>] (0:ℝ)) (𝓝 l))
    (hu : Tendsto (fun h => (P h-P 0)/h) (𝓝[>] (0:ℝ)) (𝓝 u)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, deviation (ψ j) (totalIn (r j) (n j)) (r j) l u δ ≤
      2*exp (-(c*(r j:ℝ)^3)) := by
  let H := fun j => ∑ a, T j a
  let M := fun j => totalIn (r j) (n j)
  let I := fun j => openBox (r j) (b j) (T j)
  let O := fun j => ∑ a ∈ outsideTerms (r j) (b j), T j a
  let W := fun j => ∑ a ∈ crosses (r j) (b j), T j a
  have hc : SeparatedBoxes H M (fun j => (r j:ℝ)) P := by
    refine ⟨I,O,W,fun j t => bottomEnergy (biased (I j) (M j) t),
      fun j => bottomEnergy (O j),G,8*R*N*(d:ℝ)^N*J,hg,?_,?_⟩
    · filter_upwards [hp] with t ht
      refine ⟨ht,?_⟩
      filter_upwards [hh] with j hj
      apply biased_bound
      unfold I
      rw [open_eq]
      exact hj.2.1.partial_hermitian _
    · filter_upwards [hh] with j hj
      obtain ⟨hr',h,_,_,hx⟩ := hj
      have h₀ : biased (I j) (M j) 0 = I j := by simp [biased]
      rw [h₀]
      exact ⟨split_cell _ _ _,(h.partial_hermitian _).eq,boundary_est h hJ hr',
        (ground_energy (h.partial_hermitian _)).1,hx,split_trial h _⟩
  refine concentration hr hc hl hu hδ (layerBudget_pos N d R hJ) ?_
  filter_upwards [hh] with j hj
  obtain ⟨hr',h,he,hn,_⟩ := hj
  exact ⟨(h.partial_hermitian _).eq,he,hn,h.layers hJ hr'⟩

end Pinch
