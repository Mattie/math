module

public import BandTransfer
public import HighTransfer

@[expose] public section

namespace Multiplicity
open Polynomial Real
variable {p H k b t : ℕ} [Fact p.Prime] {r s ρ δ : ℝ} {g h f : (PadicComplex p)[X]}

theorem gain_region (hr : 0 < r) (hrρ : r ≤ ρ) (h1 : ρ ≤ 1)
    (hc : 1 ≤ ρ^b * exp 1)
    (hi : Last (f:PowerSeries (PadicComplex p)) r t) (hm : H+b ≤ t)
    (he : gn 1 (f-X^H*g) ≤ δ) (hd : δ < gn r g) :
    gn r f ≤ r^(H+b)*exp 1*gn ρ g ∧ gn r g ≤ r^b*exp 1*gn ρ g := by
  have hx := high_gain hr hrρ h1 hi hm he
  rw [max_eq_right (hd.le.trans (gn_mono_rad hr hrρ g))] at hx
  have hy : gn r f ≤ r^(H+b)*exp 1*gn ρ g := by
    calc
      _ ≤ gn r f * (ρ^b*exp 1) := le_mul_of_one_le_right (gn_nonneg hr f) hc
      _ ≤ r^(H+b)*gn ρ g*exp 1 := by rw [← mul_assoc];gcongr
      _ = _ := mul_right_comm _ _ _
  refine ⟨hy,le_of_mul_le_mul_right ((low_gain hr (hrρ.trans h1) he hd).trans
    (hy.trans (le_of_eq ?_))) (pow_pos hr H)⟩
  rw [pow_add];ring

theorem outer_triple (hr : 0 < r) (hrρ : r ≤ ρ) (hs : ρ ≤ s)
    (hw : Last (triple g h f : PowerSeries (PadicComplex p)) s k) :
    gn ρ (triple g h f)*ρ^3*r^(k+3) ≤ gn r (triple g h f)*r^3*ρ^(k+3) := by
  let W := triple g h f
  have h0 := hr.trans_le hrρ
  obtain ⟨i,_,hi⟩ := poly_last h0 (last_ne_poly hw)
  have ht := hi.mono hw h0 hs
  have hx : gn ρ W*r^k ≤ gn r W*ρ^k := by
    have he := pow_le_pow_right₀ ((one_le_div hr).mpr hrρ) ht
    rw [div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity)] at he
    apply le_of_mul_le_mul_right _ (pow_pos hr i)
    calc
      _ = (gn ρ W*r^i)*r^k := by ring
      _ ≤ (gn r W*ρ^i)*r^k := mul_le_mul_of_nonneg_right (gn_compare hr hrρ hi) (by positivity)
      _ = gn r W*(ρ^i*r^k) := by ring
      _ ≤ gn r W*(ρ^k*r^i) := mul_le_mul_of_nonneg_left he (gn_nonneg hr _)
      _ = _ := by ring
  rw [pow_add,pow_add]
  convert mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ ρ^3*r^3) using 1 <;> unfold W <;> ring

theorem raw_inner (hr : 0 < r) (hr1 : r ≤ 1) (hs : 1 ≤ s)
    (hw : Last (triple g h f : PowerSeries (PadicComplex p)) s k)
    (hh : gn 1 h ≤ 1) (hf : gn r f ≤ r^(H+b)) (hk : k+3+b ≤ H+b) :
    gn 1 (triple g h f) ≤ r^b*gn r g := by
  have hx := outer_triple hr hr1 hs hw
  rw [one_pow,one_pow,mul_one,mul_one] at hx
  have h' := (mul_le_of_le_one_right (gn_nonneg hr g) ((gn_shrink hr hr1 h).trans hh))
  apply le_of_mul_le_mul_right _ (pow_pos hr (k+3))
  apply (hx.trans (triple_norm hr g h f)).trans
  rw [mul_comm (r^b),mul_assoc _ (r^b),← pow_add]
  exact mul_le_mul h' (hf.trans (pow_le_pow_of_le_one hr.le hr1 (by omega)))
    (gn_nonneg hr _) (gn_nonneg hr _)
end Multiplicity
