module

public import Triple
public import PeakStable

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p H : ℕ} [Fact p.Prime] {r : ℝ}

theorem shift_identity (g h f : (PadicComplex p)[X]) (H : ℕ) :
    X * (pairW h f - X^H * pairW h g) =
      X * pairW h (f-X^H*g) + C (H:PadicComplex p)*X^H*h*g := by
  cases H with
  | zero => simp [pairW];ring
  | succ t =>
    simp only [pairW,map_sub,derivative_mul,derivative_pow_succ,derivative_X,Nat.cast_succ]
    rw [pow_succ]
    ring

theorem triple_lower (hr : 0 < r) (hh : 0 < H)
    (g h f : (PadicComplex p)[X])
    (he : gn r (f-X^H*g)*gn r h < r^H*(r*gn r (pairW h g)))
    (ha : ‖(H:PadicComplex p)‖*gn r h*gn r g < r*gn r (pairW h g)) :
    r^H * ‖(H:PadicComplex p)‖ * (r*gn r (pairW h g))^2 ≤
      gn r h * (gn r (triple g h f)*r^3) := by
  have h' : gn r (pairW h f - X^H*pairW h g) < r^H * gn r (pairW h g) := by
    apply lt_of_mul_lt_mul_left _ hr.le
    rw [show r * gn r (pairW h f - X^H*pairW h g) = gn r (X*(pairW h f - X^H*pairW h g))
      by rw [gn_mul hr,gn_X],shift_identity,mul_left_comm]
    apply (gn_add_le hr _ _).trans_lt
    rw [gn_mul hr,gn_X,gn_mul hr,gn_mul hr,gn_mul hr,gn_pow hr,gn_X,gn_C]
    apply max_lt
    · exact (pair_norm hr h _).trans_lt ((mul_comm _ _).trans_lt he)
    exact lt_of_eq_of_lt (by ring) (mul_lt_mul_of_pos_left ha (pow_pos hr H))
  have h'' := shifted_peak hr hh h'
  rw [triple_pair,gn_neg,gn_mul hr] at h''
  convert mul_le_mul_of_nonneg_right h'' (sq_nonneg r) using 1 <;> ring
#print axioms triple_lower
end Multiplicity
