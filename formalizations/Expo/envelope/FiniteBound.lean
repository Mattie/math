module

public import Endpoint
public import FieldBlock
public import Mathlib.Algebra.Divisibility.Units

@[expose] public section

/-!
# An upper bound from reduction of the frequencies over a finite field

The modulus u^k need only be chosen finely enough to detect the leading value.
No assumption on separation of the frequencies, or on the residue degree of the
multipliers, enters the proof.
-/

open Polynomial

namespace Expo.FiniteBound

variable {R : Type*} [CommRing R] [IsDomain R]
  {p f q k m : ℕ} {π u : R} {I : Ideal R} {L : R[X] →ₗ[R] R}

/-- The leading index is strictly below q times the order plus the precision loss. -/
theorem bound (hp : p.Prime) (hπ : π ≠ 0) (hdiv : π ^ (p - 1) ∣ (p : R))
    (hI : ∀ z ∈ I, IsUnit (1 + z)) (hq : q = p ^ f) (hq' : 1 < q)
    (roots : List R) (hu : ∀ a ∈ roots, u ∣ a ^ q - a)
    (hr : Endpoint.Recurs L (roots.map (fun x => X - C x)).prod)
    (h : Endpoint.First p π I L m) (hk : ¬ u ^ k ∣ L (X ^ m)) :
    m < q * (roots.length + k - 1) := by
  by_contra! hle
  have hq0 : 0 < q := by omega
  have hlen : roots.length + k ≤ m / q + 1 := by
    have := (Nat.le_div_iff_mul_le hq0).mpr
      (show (roots.length + k - 1) * q ≤ m by rwa [Nat.mul_comm])
    omega
  have he : q * (m / q) + m % q = m := Nat.div_add_mod m q
  have hg := FieldBlock.good_block hp hdiv hq (Nat.mod_lt m hq0) (m / q)
  rw [he] at hg
  obtain ⟨z, hz, hz'⟩ := h.ratio hπ (FieldBlock.monic_block R hq' (m / q) (m % q))
    ((FieldBlock.natDegree_block R hq' (m / q) (m % q)).trans he) hg
  obtain ⟨A, D, eq⟩ := FieldBlock.approx_block roots hu hlen (m % q)
  apply hk
  apply (hI z hz).dvd_mul_right.mp
  rw [← hz', eq, map_add, hr _ (dvd_mul_right _ _), zero_add, ← smul_eq_C_mul,
    map_smul, smul_eq_mul]
  exact dvd_mul_right _ _

end Expo.FiniteBound
