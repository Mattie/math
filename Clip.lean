module

public import LocalEstimate

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n a b B : ℕ} [Fact p.Prime] {f : (PadicComplex p)[X]} {ε : ℝ}

noncomputable def clip (a b : ℕ) (f : (PadicComplex p)[X]) :=
  PowerSeries.trunc (b+1) (f:PowerSeries (PadicComplex p)) -
  PowerSeries.trunc a (f:PowerSeries (PadicComplex p))

theorem clip_coeff (hab : a ≤ b) (f : (PadicComplex p)[X]) (i : ℕ) :
    (clip a b f).coeff i = if a ≤ i ∧ i ≤ b then f.coeff i else 0 := by
  rw [clip,coeff_sub,PowerSeries.coeff_trunc, PowerSeries.coeff_trunc,coeff_coe]
  split_ifs <;> first | omega | simp

theorem clip_degree (hab : a ≤ b) (f : (PadicComplex p)[X]) :
    (clip a b f).natDegree ≤ b := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [clip_coeff hab]
  simp [hi.not_ge]

theorem clip_window (f : (PadicComplex p)[X]) (m B : ℕ) :
    Window m B (clip (m-B) (m+B) f) := by
  refine ⟨clip_degree (by omega) _,X_pow_dvd_iff.mpr ?_⟩
  intro i hi
  rw [clip_coeff (by omega)]
  simp [hi.not_ge]

theorem gn_le_of_coeff (h : ∀ i, ‖f.coeff i‖ ≤ ε) : gn 1 f ≤ ε := by
  obtain ⟨i,hi⟩ := f.exists_eq_gaussNorm (NormedField.toAbsoluteValue _) 1
  rw [gn, hi, one_pow, mul_one]
  exact h i

theorem clip_norm (hab : a ≤ b) (f : (PadicComplex p)[X]) : gn 1 (clip a b f) ≤ gn 1 f := by
  apply gn_le_of_coeff
  intro i
  rw [clip_coeff hab]
  split
  · exact coeff_gn _ _
  rw [norm_zero]; exact gn_nonneg one_pos _

theorem clip_error (hab : a ≤ b) (he : 0 ≤ ε)
    (h : ∀ i, i < a ∨ b < i → ‖f.coeff i‖ ≤ ε) :
    gn 1 (f-clip a b f) ≤ ε := by
  apply gn_le_of_coeff
  intro i
  rw [coeff_sub,clip_coeff hab]
  split
  · simpa using he
  rw [sub_zero]; exact h i (by omega)

theorem close_gn {g : (PadicComplex p)[X]} (h : gn 1 (f-g) < gn 1 f) :
    gn 1 g = gn 1 f := by
  have h1 := gn_add_le one_pos (f-g) g
  rw [sub_add_cancel] at h1
  have h2 := gn_sub one_pos f (f-g)
  rw [sub_sub_cancel] at h2
  exact le_antisymm (h2.trans (max_le le_rfl h.le)) ((le_max_iff.mp h1).resolve_left h.not_ge)

end Multiplicity
