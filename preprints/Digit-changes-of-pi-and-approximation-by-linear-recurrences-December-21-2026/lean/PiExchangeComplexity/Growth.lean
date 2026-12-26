/- Adapted from Mick Darling, PiExchangeComplexity, ebcafabf (Apache-2.0).
The revised scale gap costs at most 241(a + 6) binary exponents. -/
import PiExchangeComplexity.Scales

namespace PiExchange

theorem ell_bound (a : ℕ) : ell a ≤ 241 * (a+6) := by
  apply Nat.clog_le_of_le_pow
  unfold D W
  rw [← pow_mul, show 8 = 2^3 by decide, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem loss_bound (a : ℕ) :
    dim a * ell a ≤ 241 * 409600 * (a+6)^2 * H a ^ 2 := by
  refine (Nat.mul_le_mul_left _ (ell_bound a)).trans ?_
  unfold dim
  rw [W_eq]
  exact le_of_eq (by ring)

end PiExchange
