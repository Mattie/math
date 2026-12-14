module

public import PeakRadius

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p i H : ℕ} [Fact p.Prime] {r : ℝ} {f g : (PadicComplex p)[X]}

theorem stable_radial (hr : 0 < r) (hg : Last (g : PowerSeries (PadicComplex p)) r i)
    (he : gn r (f-g) < gn r g) :
    Last (f : PowerSeries (PadicComplex p)) r i ∧ gn r f = gn r g := by
  have hx (j) : weight (f:PowerSeries (PadicComplex p)) r j ≤
      max (gn r (f-g)) (weight (g:PowerSeries (PadicComplex p)) r j) := by
    simp only [weight,coeff_coe]
    have h := IsUltrametricDist.norm_add_le_max ((f-g).coeff j) (g.coeff j)
    rw [← coeff_add,sub_add_cancel] at h
    apply (mul_le_mul_of_nonneg_right h (pow_nonneg hr.le j)).trans
    rw [max_mul_of_nonneg _ _ (by positivity)]
    exact max_le_max (gn_index hr _ _) le_rfl
  have h' := IsUltrametricDist.norm_add_le_max (-((f-g).coeff i)) (f.coeff i)
  rw [norm_neg,coeff_sub,neg_sub,sub_add_cancel] at h'
  have hh := mul_le_mul_of_nonneg_right h' (pow_nonneg hr.le i)
  rw [max_mul_of_nonneg _ _ (by positivity)] at hh
  have e := gn_of_last hr hg
  rw [weight,coeff_coe] at e
  rw [← e,← coeff_sub] at hh
  have heq : gn r g ≤ weight (f:PowerSeries (PadicComplex p)) r i := by
    rw [weight,coeff_coe]
    exact (le_max_iff.mp hh).resolve_left ((gn_index hr (f-g) i).trans_lt he).not_ge
  have hl : Last (f:PowerSeries (PadicComplex p)) r i :=
    ⟨(gn_pos hr (last_ne_poly hg)).trans_le heq,
      fun j => (hx j).trans ((max_le he.le (gn_weight hr g j)).trans heq),
      fun j hj => (hx j).trans_lt ((max_lt he (by rw [gn_of_last hr hg];exact hg.strict j hj)).trans_le heq)⟩
  rw [gn_of_last hr hl]
  exact ⟨hl,le_antisymm ((hx i).trans (max_le he.le (gn_weight hr g i))) heq⟩

theorem shifted_peak (hr : 0 < r) (hh : 0 < H)
    (he : gn r (f-X^H*g) < r^H*gn r g) :
    r^H * ‖(H:PadicComplex p)‖ * (gn r g)^2 ≤ r * gn r (pairW g f) := by
  have hg : g ≠ 0 := by intro h;rw [h,mul_zero,gn_zero,mul_zero] at he;exact (gn_nonneg hr _).not_gt he
  obtain ⟨i,_,hi⟩ := poly_last hr hg
  have hx : Last ((X^H*g : (PadicComplex p)[X]):PowerSeries (PadicComplex p)) r (H+i) := by
    have h1 : Last (PowerSeries.X^H : PowerSeries (PadicComplex p)) r H := by
      simpa using last_pow_C hr (one_ne_zero (α := PadicComplex p)) H
    simpa using h1.mul hi hr
  have e : gn r (X^H*g) = r^H*gn r g := by rw [gn_mul hr,gn_pow hr,gn_X]
  obtain ⟨hf,hf'⟩ := stable_radial hr hx (he.trans_eq e.symm)
  have h := peak_radius hr g f hi hf (by omega)
  rw [hf',e,Nat.add_sub_cancel] at h
  exact le_trans (le_of_eq (by ring)) h
end Multiplicity
