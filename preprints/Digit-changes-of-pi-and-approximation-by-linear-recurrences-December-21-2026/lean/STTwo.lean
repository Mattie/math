import BinaryST
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Algebraic.Basic

/-! Specialize the integer Subspace Theorem to the prime 2 and coordinate
forms at that prime. The coefficient subfield at infinity is still arbitrary. -/

noncomputable section

namespace BinaryRank.Shift

local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

/-- Signature of the integer Subspace Theorem with coefficient field F. -/
def IntegerST (F : Subfield ℂ) : Prop :=
  ∀ (S : Finset Nat.Primes) (d : Type) [Fintype d],
    2 ≤ Fintype.card d → ∀ (A : Matrix d d ℂ) (B : ∀ p : S, Matrix d d (PadicAlgCl p.val.val)),
    LinearIndependent ℂ A.row →
    (∀ p, LinearIndependent (PadicAlgCl p.val.val) (B p).row) →
    (∀ i j, A i j ∈ F) →
    (∀ p i j, IsAlgebraic ℚ (B p i j)) → ∀ ε : ℝ, 0 < ε →
    ∃ U : Finset (Submodule ℚ (d → ℚ)), (∀ W ∈ U, W ≠ ⊤) ∧
      ∀ x : d → ℤ, x ≠ 0 →
        (∏ i, ‖A.mulVec (fun j => x j) i‖) *
          (∏ p : S, ∏ i, ‖(B p).mulVec (fun j => x j) i‖) ≤ ‖x‖ ^ (-ε) →
        ∃ W ∈ U, (fun j => (x j : ℚ)) ∈ W

/-- The one fixed prime is sufficient. -/
theorem at_two {F : Subfield ℂ} (hst : IntegerST F) (d : Type) [Fintype d]
    (hd : 2 ≤ Fintype.card d) (A : Matrix d d ℂ) (ha : LinearIndependent ℂ A.row)
    (hA : ∀ i j, A i j ∈ F) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Finset (Submodule ℚ (d → ℚ)), (∀ W ∈ U, W ≠ ⊤) ∧
      ∀ x : d → ℤ, x ≠ 0 →
        (∏ i, ‖A.mulVec (fun j => x j) i‖ * ‖(x i : PadicAlgCl 2)‖) ≤ ‖x‖ ^ (-ε) →
        ∃ W ∈ U, (fun j => (x j : ℚ)) ∈ W := by
  classical
  let two : Nat.Primes := ⟨2, Nat.prime_two⟩
  let S : Finset Nat.Primes := {two}
  let _ : Unique S := ⟨⟨⟨two, by simp [S]⟩⟩, fun p => Subtype.ext (Finset.mem_singleton.mp p.2)⟩
  let B (p : S) : Matrix d d (PadicAlgCl p.val.val) := 1
  have hb (p : S) : LinearIndependent (PadicAlgCl p.val.val) (B p).row :=
    Matrix.linearIndependent_rows_of_det_ne_zero (A := B p) (by simp [B])
  have hB (p : S) (i j : d) : IsAlgebraic ℚ (B p i j) := by
    simp only [B, Matrix.one_apply]
    split
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  obtain ⟨U, hu, h⟩ := hst S d hd A B ha hb hA hB ε hε
  refine ⟨U, hu, fun x hx he => h x hx ?_⟩
  simp only [B, Matrix.one_mulVec, Fintype.prod_unique]
  rw [Finset.prod_mul_distrib] at he
  exact he

/-- Every integral factor has 2-adic norm at most 1. This also handles zero. -/
theorem two_cancel (a : ℤ) (u : ℕ) :
    (2:ℝ)^u * ‖((a * 2^u : ℤ) : PadicAlgCl 2)‖ ≤ 1 := by
  have ht : ‖(2 : PadicAlgCl 2)‖ = (2:ℝ)⁻¹ := by
    have h := PadicAlgCl.norm_extends 2 (2:ℚ_[2])
    rw [map_ofNat] at h
    exact h.trans (by simpa using (Padic.norm_p (p := 2)))
  push_cast
  rw [norm_mul, norm_pow, ht, inv_pow, mul_left_comm, mul_inv_cancel₀ (by positivity), mul_one]
  exact IsUltrametricDist.norm_intCast_le_one _ _

end BinaryRank.Shift
