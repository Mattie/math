module

public import ThinRows
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

open Module Polynomial
open scoped BigOperators

namespace Thin

variable {K : Type*} [Field K]

/-- A primitive column modulo a polynomial modulus. The Bézout witnesses
allow the coordinates individually to be nonunits in the quotient. -/
def PrimitiveMod (G : K[X]) (u v : K[X]) : Prop :=
  ∃ e f : K[X], G ∣ 1 - (e * u + f * v)

noncomputable def contract (A : K[X] × K[X]) (u v : K[X]) : K[X] :=
  A.1 * u + A.2 * v

theorem dvd_rowDet_of_primitive {G u v : K[X]} {A B : K[X] × K[X]}
    (hp : PrimitiveMod G u v)
    (hA : G ∣ contract A u v) (hB : G ∣ contract B u v) :
    G ∣ rowDet A B := by
  have hu : G ∣ u * rowDet A B := by
    have h := dvd_sub (hA.mul_left B.2) (hB.mul_left A.2)
    convert h using 1
    unfold rowDet contract
    ring
  have hv : G ∣ v * rowDet A B := by
    have h := dvd_sub (hB.mul_left A.1) (hA.mul_left B.1)
    convert h using 1
    unfold rowDet contract
    ring
  obtain ⟨e, f, he⟩ := hp
  have h := dvd_add ((dvd_add (hu.mul_left e) (hv.mul_left f))) (he.mul_right (rowDet A B))
  convert h using 1
  ring

theorem dvd_rowDet_at_infty {J N M : ℕ} {w : K[X]} {A B : K[X] × K[X]}
    (ha₁ : A.1.natDegree ≤ N) (ha₂ : A.2.natDegree ≤ N)
    (hb₁ : B.1.natDegree ≤ M) (hb₂ : B.2.natDegree ≤ M)
    (hA : X ^ J ∣ contract (A.1.reflect N, A.2.reflect N) 1 w)
    (hB : X ^ J ∣ contract (B.1.reflect M, B.2.reflect M) 1 w) :
    X ^ J ∣ (rowDet A B).reflect (N + M) := by
  rw [rowDet, reflect_sub, reflect_mul _ _ ha₁ hb₂, reflect_mul _ _ ha₂ hb₁]
  exact dvd_rowDet_of_primitive
    (A := (A.1.reflect N, A.2.reflect N)) (B := (B.1.reflect M, B.2.reflect M))
    (u := 1) (v := w) ⟨1, 0, by simp⟩ hA hB

theorem natDegree_add_le_of_dvd_reflect {p : K[X]} {N J : ℕ}
    (hp : p ≠ 0) (hN : p.natDegree ≤ N) (hd : X ^ J ∣ p.reflect N) :
    p.natDegree + J ≤ N := by
  by_contra! h
  have hz := X_pow_dvd_iff.mp hd (N - p.natDegree) (by omega)
  rw [coeff_reflect, revAt_le (by omega)] at hz
  have heq : N - (N - p.natDegree) = p.natDegree := by omega
  rw [heq, coeff_natDegree, leadingCoeff_eq_zero] at hz
  exact hp hz

theorem natDegree_bound_rowDet {A B : K[X] × K[X]} {N M : ℕ}
    (ha₁ : A.1.natDegree ≤ N) (ha₂ : A.2.natDegree ≤ N)
    (hb₁ : B.1.natDegree ≤ M) (hb₂ : B.2.natDegree ≤ M) :
    (rowDet A B).natDegree ≤ N + M := by
  unfold rowDet
  rw [← max_self (N + M)]
  apply natDegree_sub_le_of_le
  · exact (natDegree_mul_le ..).trans (Nat.add_le_add ha₁ hb₂)
  · exact (natDegree_mul_le ..).trans (Nat.add_le_add ha₂ hb₁)

end Thin
