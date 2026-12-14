module

public import TiltSelect

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p : ℕ} [Fact p.Prime] {r ρ P : ℝ} {g h : (PadicComplex p)[X]}

theorem gn_mono_rad (hr : 0 < r) (h : r ≤ ρ) (g : (PadicComplex p)[X]) :
    gn r g ≤ gn ρ g := by
  apply gn_index_bound hr
  intro i
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h i) (norm_nonneg _)).trans
    (gn_index (hr.trans_le h) g i)

theorem adjust (hr : 0 < ρ) (hg : g ≠ 0) (hp : MinorCap g h ρ P)
    (f : (PadicComplex p)[X]) :
    ∃ u, gn ρ g * gn ρ u ≤ P ∧ pairW u g = pairW h g ∧ triple g u f = triple g h f := by
  obtain ⟨i,_,hi⟩ := poly_last hr hg
  have he := gn_of_last hr hi
  rw [weight,coeff_coe] at he
  have h0 : g.coeff i ≠ 0 := by
    intro e
    rw [e,norm_zero,zero_mul] at he
    exact (gn_pos hr hg).ne he.symm
  let c := h.coeff i / g.coeff i
  let u := h-C c*g
  refine ⟨u,?_,?_,triple_adjust g h f c⟩
  · rw [← le_div_iff₀' (gn_pos hr hg)]
    apply gn_index_bound hr
    intro j
    rw [le_div_iff₀' (gn_pos hr hg),he,mul_mul_mul_comm,← norm_mul,← pow_add]
    have e : g.coeff i * u.coeff j = h.coeff j*g.coeff i-h.coeff i*g.coeff j := by
      rw [show u = h-C c*g from rfl,coeff_sub,coeff_C_mul]
      unfold c;field_simp
    rw [e,add_comm]
    exact hp j i
  simp only [u,pairW,map_sub,derivative_C_mul];ring

theorem inner_cap (hr : 0 < r) (hρ : r ≤ ρ) (hg : g ≠ 0)
    (hp : MinorCap g h ρ P) (f : (PadicComplex p)[X]) :
    gn r (triple g h f)*r^3*gn ρ g ≤ gn r g * P * gn r f := by
  obtain ⟨u,hu,_,he⟩ := adjust (hr.trans_le hρ) hg hp f
  rw [← he]
  apply (mul_le_mul_of_nonneg_right (triple_norm hr g u f) (gn_nonneg (hr.trans_le hρ) _)).trans
  have hx := (mul_le_mul_of_nonneg_left (gn_mono_rad hr hρ u) (gn_nonneg (hr.trans_le hρ) g)).trans hu
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (gn_nonneg hr g))
    (gn_nonneg hr f) using 1
  ring
end Multiplicity
