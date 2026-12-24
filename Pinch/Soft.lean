module

public import Pinch.Static

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Pinch

lemma ext_split {m : Measure ℝ} {b : ℝ} (h : Inelastic m) (hb : 0 < b) :
    extX m = ENNReal.ofReal (hardX m b) + extX (m.restrict (Ioo 0 b)) := by
  have hh : (Ici b)ᶜ =ᵐ[m] Ioo 0 b := by
    filter_upwards [h.1] with E he
    simp [he]
  have hi : Integrable (fun E : ℝ => 1/E) (m.restrict (Ici b)) := hard_int h hb
  have hn : 0 ≤ᵐ[m.restrict (Ici b)] (fun E : ℝ => 1/E) := by
    filter_upwards [ae_restrict_of_ae h.1] with E he
    exact (one_div_pos.mpr he).le
  unfold extX hardX
  rw [← lintegral_add_compl (μ:=m) _ (measurableSet_Ici (a:=b)),
    Measure.restrict_congr_set hh, mul_add,ENNReal.ofReal_mul (by norm_num),
    ofReal_integral_eq_lintegral_ofReal hi hn]

theorem near_zero_weight {s : ℝ → Measure ℝ} {ε K : ℝ}
    (hs : Densities s) (he : 0 < ε) (hK : 0 < K)
    (hu : ∀ᶠ p in 𝓝[>] (0:ℝ), ∀ b : ℝ, 0 < b →
      0 ≤ hardX (s p) b ∧ hardX (s p) b ≤ K*(p^3*ell p^2/b^2+p/ell p^2)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ p in 𝓝[>] (0:ℝ),
      let b := B * p * √p * ell p
      let Y := extX ((s p).restrict (Ioo 0 b))
      hardX (s p) b < ε ∧ extX (s p) = ENNReal.ofReal (hardX (s p) b) + Y ∧
      (extX (s p) = ⊤ → Y = ⊤) ∧
      ∀ c : ℝ, ε < c → ENNReal.ofReal c ≤ extX (s p) → ENNReal.ofReal (c-ε) ≤ Y := by
  let B := √(4*K/ε)
  have hB : 0 < B := by unfold B; positivity
  have hB' : K / B^2 = ε / 4 := by
    rw [show B^2 = 4*K/ε from Real.sq_sqrt (by positivity)]
    field_simp
  refine ⟨B,hB,?_⟩
  filter_upwards [hu,Ioo_mem_nhdsGT one_pos,
    Ioo_mem_nhdsGT (show 0 < ε/(4*K) by positivity)] with p hu hp hp'
  intro b Y
  have hp₀ := hp.1
  have hl := ell_one hp.2.le hp₀
  have hl' := zero_lt_one.trans_le hl
  have hb : 0 < b := by unfold b; positivity
  have hhard : hardX (s p) b < ε := by
    have hh : p^3*ell p^2/b^2 = 1/B^2 := by
      unfold b
      rw [mul_pow,mul_pow,Real.sq_sqrt hp₀.le]
      field_simp
    refine (hu b hb).2.trans_lt ?_
    rw [hh,mul_add,← mul_div_assoc,mul_one,hB']
    have ht := div_le_self hp₀.le (one_le_pow₀ (n:=2) hl)
    have hy := (lt_div_iff₀ (by positivity : 0 < 4*K)).mp (ht.trans_lt hp'.2)
    linarith
  have heq := ext_split (hs p ⟨hp.1,hp.2.le⟩) hb
  refine ⟨hhard,heq,?_,?_⟩
  · intro h
    rw [heq,ENNReal.add_eq_top] at h
    exact h.resolve_left ENNReal.ofReal_ne_top
  · intro c hc h
    rw [heq] at h
    by_contra! hh
    have ht := ENNReal.add_lt_add ((ENNReal.ofReal_lt_ofReal_iff he).mpr hhard) hh
    rw [← ENNReal.ofReal_add he.le (sub_nonneg.mpr hc.le),add_sub_cancel] at ht
    exact (not_lt_of_ge h) ht

end Pinch
