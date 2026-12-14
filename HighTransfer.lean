module

public import TripleLower

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p H b i : ℕ} [Fact p.Prime] {r ρ δ : ℝ} {g f : (PadicComplex p)[X]}

theorem upper_coeff (he : gn 1 (f-X^H*g) ≤ δ) (j : ℕ) :
    ‖f.coeff (j+H)‖ ≤ max δ ‖g.coeff j‖ ∧ ‖g.coeff j‖ ≤ max δ ‖f.coeff (j+H)‖ := by
  have hc := (coeff_gn _ (j+H)).trans he
  rw [coeff_sub,coeff_X_pow_mul] at hc
  have h (a b : PadicComplex p) (h : ‖a-b‖ ≤ δ) : ‖a‖ ≤ max δ ‖b‖ := by
    have ht := IsUltrametricDist.norm_add_le_max (a-b) b
    rw [sub_add_cancel] at ht
    exact ht.trans (max_le_max h le_rfl)
  exact ⟨h _ _ hc,h _ _ (by rw [norm_sub_rev];exact hc)⟩

theorem high_gain (hr : 0 < r) (hρ : r ≤ ρ) (h1 : ρ ≤ 1)
    (hi : Last (f:PowerSeries (PadicComplex p)) r i) (hm : H+b ≤ i)
    (he : gn 1 (f-X^H*g) ≤ δ) :
    gn r f * ρ^b ≤ r^(H+b) * max δ (gn ρ g) := by
  obtain ⟨j,hj⟩ : ∃ j : ℕ, i = j+H := ⟨i-H,by omega⟩
  have h0 := hr.trans_le hρ
  have hj' : b ≤ j := by omega
  have hc : ‖f.coeff (j+H)‖ * ρ^j ≤ max δ (gn ρ g) := by
    rcases le_max_iff.mp (upper_coeff he j).1 with h|h
    · exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ h0.le h1)).trans
        (h.trans (le_max_left _ _))
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans ((gn_index h0 g j).trans
      (le_max_right _ _))
  rw [gn_of_last hr hi,weight,coeff_coe,hj]
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ r^(H+b)))
  have hh : r^(j+H)*ρ^b ≤ r^(H+b)*ρ^j := by
    calc
      _ = r^(H+b)*r^(j-b)*ρ^b := by rw [← pow_add,show H+b+(j-b) = j+H by omega]
      _ ≤ r^(H+b)*ρ^(j-b)*ρ^b := by gcongr
      _ = _ := by rw [mul_assoc,← pow_add,Nat.sub_add_cancel hj']
  rw [mul_assoc,mul_left_comm (r^(H+b))]
  exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)

theorem low_gain (hr : 0 < r) (hr1 : r ≤ 1) (he : gn 1 (f-X^H*g) ≤ δ)
    (hd : δ < gn r g) : gn r g * r^H ≤ gn r f := by
  obtain ⟨j,hj⟩ := g.exists_eq_gaussNorm (NormedField.toAbsoluteValue _) r
  have eq : gn r g = ‖g.coeff j‖*r^j := hj
  rw [eq] at hd ⊢
  have hh := (le_max_iff.mp (upper_coeff he j).2).resolve_left
    (hd.trans_le (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.le hr1))).not_ge
  rw [mul_assoc,← pow_add]
  exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans (gn_index hr _ _)
end Multiplicity
