module

public import ThinDivisors

@[expose] public section

open Polynomial

namespace Thin

variable {K : Type*} [Field K]

/-- Degree accounting for the shifted determinant after clearing a pole of
order at most `H`. The finite divisor leaves out at most `loss` of the
scalar constraints beyond the two end lists. -/
theorem degree_lower_of_shifted_det {p G : K[X]} {N H J r loss : ℕ}
    (hp : p ≠ 0) (hfin : G ∣ p) (hcop : IsCoprime G (X ^ J))
    (hz : X ^ J ∣ p) (hdeg : p.natDegree ≤ 2 * (N + H))
    (hinf : X ^ J ∣ p.reflect (2 * (N + H)))
    (hcount : r ≤ G.natDegree + 2 * J + loss) :
    r ≤ 2 * N + 2 * H + loss := by
  have hdiv : G * X ^ J ∣ p := hcop.mul_dvd hfin hz
  have hG : G ≠ 0 := by
    intro h
    exact hp (zero_dvd_iff.mp (h ▸ hfin))
  have hlower := natDegree_le_of_dvd hdiv hp
  rw [natDegree_mul hG (pow_ne_zero J X_ne_zero), natDegree_X_pow] at hlower
  have hupper := natDegree_add_le_of_dvd_reflect hp hdeg hinf
  omega

end Thin
