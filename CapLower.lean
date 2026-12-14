module

public import TripleLower
public import Adjust

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p H : ℕ} [Fact p.Prime] {ρ P T δ : ℝ} {g h f : (PadicComplex p)[X]}

theorem cap_lower (hr : 0 < ρ) (hH : 0 < H) (hT : 1 ≤ T) (hp : 0 ≤ P)
    (hp' : P ≤ gn ρ g) (hg : gn ρ g ≤ 1)
    (hc : MinorCap g h ρ P) (hm : P ≤ T*(ρ*gn ρ (pairW h g)))
    (he : gn ρ (f-X^H*g) ≤ ρ^H * δ) (ha : ‖(H:PadicComplex p)‖ ≤ δ)
    (hd : δ < P/T^2) :
    ρ^H * ‖(H:PadicComplex p)‖ * gn ρ g * (P/T^2) ≤ gn ρ (triple g h f)*ρ^3 := by
  have ht := zero_lt_one.trans_le hT
  have hd0 := (norm_nonneg _).trans ha
  have hp0 : 0 < P := pos_of_mul_pos_left (by
    rw [div_eq_mul_inv] at hd;exact hd0.trans_lt hd) (by positivity : 0 ≤ (T^2)⁻¹)
  have hg0 := hp0.trans_le hp'
  have hgne : g ≠ 0 := by intro e;rw [e,gn_zero] at hg0;exact lt_irrefl _ hg0
  obtain ⟨u,hu,hpW,huW⟩ := adjust hr hgne hc f
  have hu1 : gn ρ u ≤ 1 := le_of_mul_le_mul_left (by rw [mul_one];exact hu.trans hp') hg0
  have hx : P/T ≤ ρ * gn ρ (pairW u g) := by
    rw [hpW,div_le_iff₀ ht,mul_comm];exact hm
  have hy := hd.trans_le ((div_le_div_of_nonneg_left hp ht (le_self_pow₀ hT (by decide : 2 ≠ 0))).trans hx)
  have he' := ((mul_le_of_le_one_right (gn_nonneg hr _) hu1).trans he).trans_lt
    (mul_lt_mul_of_pos_left hy (pow_pos hr H))
  have ha' := ((mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (gn_nonneg hr u) : 0 ≤ ‖(H:PadicComplex p)‖ * gn ρ u) hg).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hu1).trans ha)).trans_lt hy
  have hl := triple_lower hr hH g u f he' ha'
  rw [huW] at hl
  have hq := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 2)
    (by positivity : 0 ≤ ρ^H * ‖(H:PadicComplex p)‖)).trans hl
  have hq' := mul_le_mul_of_nonneg_left hq (gn_nonneg hr g)
  rw [← mul_assoc _ (gn ρ u)] at hq'
  apply le_of_mul_le_mul_left _ hp0
  apply le_trans _ (hq'.trans (mul_le_mul_of_nonneg_right hu
    (mul_nonneg (gn_nonneg hr _) (by positivity))))
  exact le_of_eq (by ring)
#print axioms cap_lower
end Multiplicity
