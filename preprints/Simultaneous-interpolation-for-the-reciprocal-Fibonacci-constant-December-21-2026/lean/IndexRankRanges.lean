module

public import Mathlib.Algebra.Order.Ring.Int
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace FibFrame

/-- No multiple of the doubled rank lies strictly between its adjacent
multiples. This avoids integer rounding in half-integral label tests. -/
theorem indexNoRankBetween (d q v : ℤ) (hd : 0 < d)
    (hl : (2*d)*q < v) (hr : v < (2*d)*(q+1)) : ¬ (2*d) ∣ v := by
  rintro ⟨k, rfl⟩
  have h₁ : q < k := (Int.mul_lt_mul_left (by omega : 0 < 2*d)).mp hl
  have h₂ : k < q+1 := (Int.mul_lt_mul_left (by omega : 0 < 2*d)).mp hr
  omega

theorem indexNoRankOdd (d w k : ℤ) (h : w % 2 = 1) :
    ¬ (2*d) ∣ (7*w+2*k) := by
  rintro ⟨q, hq⟩
  have hh : 7*w+2*k = 2*(d*q) := by simpa [Int.mul_assoc] using hq
  omega

/-- The canonical denominators from all strides along the selected
segment near d/6 and d/4 are units by the doubled rank test. -/
theorem indexFirstCrossing_stride_range (d w r k : ℤ)
    (hd : 0 < d) (hl : 2*d < 7*w) (hr : 7*(w+4*r) < 4*d)
    (hk : 0 ≤ k ∧ k ≤ 14*r) : ¬ (2*d) ∣ (7*w+2*k) := by
  apply indexNoRankBetween d 1 _ hd
  · omega
  · omega

/-- On the alternate path the only new denominators have offsets
j-2r through j-1. For the first crossing family, twice the index is
4d minus the doubled path label, up to the explicit offset. -/
theorem indexFirstCrossing_height_range (d w r j k : ℤ)
    (hd : 0 < d) (hw : 0 < w) (hwr : w+4*r < 2*d)
    (hj : j=2*d-4*w) (hk : j-2*r ≤ k ∧ k ≤ j-1) :
    ¬ (2*d) ∣ (7*w+2*k) := by
  apply indexNoRankBetween d 1 _ hd
  · omega
  · omega

end FibFrame
