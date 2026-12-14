module

public import Region
public import PickRadius
public import CapLower

@[expose] public section

namespace Multiplicity
open Polynomial Real
variable {p H k b t : ℕ} [Fact p.Prime] {r s ρ δ C D : ℝ} {g h f : (PadicComplex p)[X]}

theorem strengthened (hr : 0 < r) (hrρ : r ≤ ρ) (h1 : ρ ≤ 1)
    (hc : 1 ≤ ρ^b * exp 1) (hi : Last (f:PowerSeries (PadicComplex p)) r t) (hm : H+b ≤ t)
    (he : gn 1 (f-X^H*g) ≤ δ) (hd : δ < gn r g) (hd' : 0 ≤ δ)
    (hp : MinorCap g h ρ (C*D)) (hC : 0 < C) (hD : 0 ≤ D) :
    gn r (triple g h f)*r^3 ≤ (r^b*exp 1)*(C*D)*gn r f := by
  have hg := hd'.trans_lt hd
  have hg' : g ≠ 0 := by intro e;rw [e,gn_zero] at hg;exact lt_irrefl _ hg
  have hx := inner_cap hr hrρ hg' hp f
  have hy := (gain_region hr hrρ h1 hc hi hm he hd).2
  apply le_of_mul_le_mul_right _ (gn_pos (hr.trans_le hrρ) hg')
  apply hx.trans
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hy
    (mul_nonneg hC.le hD)) (gn_nonneg hr _)).trans (by exact le_of_eq (by ring))

theorem strong_unit (hr : 0 < r) (hr1 : r ≤ 1) (hs : 1 ≤ s)
    (hw : Last (triple g h f : PowerSeries (PadicComplex p)) s k)
    (hf : gn r f ≤ r^(H+b)) (hk : k+3+b ≤ H+b)
    (hC : 0 < C) (hD : 0 ≤ D)
    (himp : gn r (triple g h f)*r^3 ≤ (r^b*exp 1)*(C*D)*gn r f) :
    gn 1 (triple g h f) ≤ (r^b)^2*exp 1*C*D := by
  have hx := outer_triple hr hr1 hs hw
  rw [one_pow,one_pow,mul_one,mul_one] at hx
  have he := hf.trans (pow_le_pow_of_le_one hr.le hr1 (show b+(k+3) ≤ H+b by omega))
  rw [pow_add] at he
  apply le_of_mul_le_mul_right _ (pow_pos hr (k+3))
  exact ((hx.trans himp).trans (mul_le_mul_of_nonneg_left he (by positivity))).trans
    (by exact le_of_eq (by ring))

theorem strong_compare (hr : 0 < r) (hrρ : r ≤ ρ) (h1 : ρ ≤ 1) (hs : 1 ≤ s)
    (hc : 1 ≤ ρ^b * exp 1) (hi : Last (f:PowerSeries (PadicComplex p)) r t) (hm : H+b ≤ t)
    (he : gn 1 (f-X^H*g) ≤ δ) (hd : δ < gn r g) (hd' : 0 ≤ δ)
    (hw : Last (triple g h f : PowerSeries (PadicComplex p)) s k)
    (hC : 0 < C) (hD : 0 < D)
    (himp : gn r (triple g h f)*r^3 ≤ (r^b*exp 1)*(C*D)*gn r f)
    (hl : ρ^H * ‖(H:PadicComplex p)‖ * gn ρ g * D ≤ gn ρ (triple g h f)*ρ^3) :
    ρ^H * ‖(H:PadicComplex p)‖ * r^(k+3) ≤
      ρ^(k+3) * r^(H+b) * r^b * C * exp 2 := by
  have h0 := hr.trans_le hrρ
  have hg := (hd'.trans_lt hd).trans_le (gn_mono_rad hr hrρ g)
  have hx := outer_triple hr hrρ (h1.trans hs) hw
  have hy := (gain_region hr hrρ h1 hc hi hm he hd).1
  have h' := himp.trans (mul_le_mul_of_nonneg_left hy (by positivity))
  have hh := (mul_le_mul_of_nonneg_right hl (pow_pos hr (k+3)).le).trans
    (hx.trans (mul_le_mul_of_nonneg_right h' (pow_pos h0 (k+3)).le))
  apply le_of_mul_le_mul_right _ (mul_pos hg hD)
  rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
  convert hh using 1 <;> ring
end Multiplicity
