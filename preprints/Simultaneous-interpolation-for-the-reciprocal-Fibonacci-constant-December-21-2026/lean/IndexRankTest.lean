module

public import IndexBinetPath
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Group

@[expose] public section

namespace FibFrame
variable {R : Type*} [CommRing R]

/-- Binet's numerator vanishes exactly when the unit ratio equals one. -/
theorem indexFibUnit_eq_zero_iff (α β δ x : Rˣ) (i j : ℤ) :
    indexFibUnit α β δ x i j = 0 ↔ (α / β)^j * (x ^ (2 : ℤ))^i = 1 := by
  have hδ (y : R) : (↑(δ⁻¹) : R) * y = 0 ↔ y = 0 := by
    constructor
    · intro h
      have H := congrArg (fun w : R => (δ : R) * w) h
      simpa only [← mul_assoc, Units.mul_inv, one_mul, mul_zero] using H
    · rintro rfl
      rw [mul_zero]
  rw [indexFibUnit, hδ, sub_eq_zero]
  change (↑(α^j * x^i) : R) = ↑(β^j * x^(-i)) ↔ _
  rw [Units.val_inj, ← div_eq_one]
  rw [div_zpow, ← zpow_mul, show 2*i=i+i by ring, zpow_add]
  have he : α ^ j * x ^ i / (β ^ j * x ^ (-i)) =
      α ^ j / β ^ j * (x ^ i * x ^ i) := by
    simp only [div_eq_mul_inv, mul_inv_rev, ← zpow_neg, neg_neg]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  rw [he]

/-- Here w is twice the path label, so the rank divisibility test can be
stated with integer arithmetic even at half-integral labels. -/
theorem indexFibUnit_rank_test (α β δ x z : Rˣ) (i j w : ℤ) (d : ℕ)
    (hd : orderOf z = 2*d)
    (ht : α / β = z ^ (-2 : ℤ)) (hx : x ^ (2 : ℤ) = z ^ (-w)) :
    indexFibUnit α β δ x i j = 0 ↔ (2*(d : ℤ)) ∣ (i*w + 2*j) := by
  rw [indexFibUnit_eq_zero_iff, ht, hx, ← zpow_mul, ← zpow_mul, ← zpow_add,
    ← orderOf_dvd_iff_zpow_eq_one, hd, Nat.cast_mul, Nat.cast_two,
    show (-2 : ℤ)*j+(-w)*i = -(i*w+2*j) by ring, dvd_neg]

end FibFrame
