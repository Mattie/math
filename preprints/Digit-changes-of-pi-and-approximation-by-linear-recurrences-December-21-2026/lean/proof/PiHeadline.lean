import CutoffMixedMinors
import OrdinaryTheorem

/-! Revision 7, Theorems 1 and 18. Both conclusions are given in terms of
Mathlib objects alone. The first digit has exponent one, and each rational
appears once, with its canonical positive reduced denominator. -/

namespace PiHeadline
open Filter
open scoped Topology

/-- One threshold works for the change counts in every base and for both binary digits. -/
theorem digit_counts :
    ∀ᶠ N : ℕ in atTop,
      (∀ b : ℕ, 2 ≤ b →
        (Real.log (N : ℝ)) ^ 2 / 10 <
          (((Finset.range (N - 1)).filter fun k =>
            ⌊Real.pi * (b : ℝ) ^ (k + 1)⌋₊ % b ≠
            ⌊Real.pi * (b : ℝ) ^ (k + 1 + 1)⌋₊ % b).card : ℝ)) ∧
      ∀ d : ℕ, d < 2 →
        (Real.log (N : ℝ)) ^ 2 / 10 <
          (((Finset.range N).filter fun k =>
            ⌊Real.pi * (2 : ℝ) ^ (k + 1)⌋₊ % 2 = d).card : ℝ) := PiClose.digits_of_mixed_minors PiClose.mixedMinors

/-- For each fixed coefficient above four, the bound holds for all small positive errors. -/
theorem rational_count {C : ℝ} (hC : 4 < C) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      {x : ℚ | 2 ≤ x.den ∧ |Real.pi - (x : ℝ)| ≤ (x.den : ℝ) ^ (-(2 + ε))}.Finite ∧
      ({x : ℚ | 2 ≤ x.den ∧ |Real.pi - (x : ℝ)| ≤ (x.den : ℝ) ^ (-(2 + ε))}.ncard : ℝ) ≤
        C * ((1 / ε)^2 * Real.log (1 / ε)) := PiClose.ordinary_rational_count hC

end PiHeadline

#check PiHeadline.digit_counts
#check PiHeadline.rational_count
#print axioms PiHeadline.digit_counts
#print axioms PiHeadline.rational_count
