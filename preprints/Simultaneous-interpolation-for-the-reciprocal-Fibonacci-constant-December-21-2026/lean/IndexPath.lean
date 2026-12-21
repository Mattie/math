module

public import IndexCrossing
public import Mathlib.Tactic.Ring

@[expose] public section

namespace FibonacciSpacing

open Matrix

variable {R : Type*} [CommRing R]

/-- Normalized forward a-edge in the transfer path. -/
def indexForwardEdge (eps eps' b a c l al al' : R) : Matrix (Fin 2) (Fin 2) R :=
  !![-eps * b * l, al * l; -eps * b * al', al' * al + eps' * c * a]

/-- A Binet numerator vanishes at the sum of two vanishing indices.
The expression is valid over arbitrary rings, including residue rings. -/
theorem binet_zero_add {a a' b b' : R} (ha : a - a' = 0) (hb : b - b' = 0) :
    a * b - a' * b' = 0 := by
  rw [sub_eq_zero.mp ha, sub_eq_zero.mp hb, sub_self]

/-- The edge at simultaneous slope-6 and slope-8 zeros vanishes exactly. -/
theorem indexForwardEdge_zero (eps eps' b a c l al al' : R)
    (ha : a = 0) (hl : l = 0) (hal : al' = 0) :
    indexForwardEdge eps eps' b a c l al al' = 0 := by
  rw [ha, hl, hal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [indexForwardEdge]

/-- A normalized path with a zero edge implies vanishing of the original
transfer product whenever all scalar factors cleared along it are units. -/
theorem indexPathProduct_zero {ι : Type*} [Fintype ι]
    (U A V T : Matrix ι ι R) (s : R) (hs : IsUnit s)
    (hA : A = 0) (hpath : s • T = U * A * V) : T = 0 := by
  rw [hA, Matrix.mul_zero, Matrix.zero_mul] at hpath
  obtain ⟨u, rfl⟩ := hs
  have h := congrArg (fun X : Matrix ι ι R => (↑(u⁻¹) : R) • X) hpath
  simpa [smul_smul] using h

end FibonacciSpacing
