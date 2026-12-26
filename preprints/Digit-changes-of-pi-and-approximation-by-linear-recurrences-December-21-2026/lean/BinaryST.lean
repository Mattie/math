import Target

/-! A two-place form of the Subspace Theorem adapted to shifts of one denominator. -/

namespace BinaryRank

/-- A collection of adjacent sets of monomials. The coordinate `f i` is present in
both sets, and multiplication by the small correction `z` is recorded by R. -/
def BinaryST (x : ℝ) : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (f : A → B), Function.Injective f → ∀ (R : A → B → ℚ) (K : ℕ),
    ∃ U : Finset ((B → ℚ) × (B → ℚ)),
      (∀ z ∈ U, z ≠ 0) ∧
      ∀ (M q : ℕ) (p : ℤ) (n : ℕ) (u : B → ℕ) (z : ℝ),
      1 ≤ M → 1 ≤ q → q ≤ 2^(K*M) → |p| ≤ (2:ℤ)^(K*M) → n ≤ K*M →
      (∀ j, u j ≤ K*M) →
      (∀ i, ∑ j, (R i j : ℝ) * 2^(u j) = z * 2^(u (f i))) →
      (2:ℝ)^M * (q:ℝ)^Fintype.card B *
        |(q:ℝ) * 2^n * (x - z) - p|^Fintype.card A ≤ 1 →
      ∃ w ∈ U, ∑ j, (2:ℝ)^(u j) *
        ((w.1 j : ℝ) * ((q:ℝ) * 2^n) + (w.2 j : ℝ) * (p:ℝ)) = 0

end BinaryRank
