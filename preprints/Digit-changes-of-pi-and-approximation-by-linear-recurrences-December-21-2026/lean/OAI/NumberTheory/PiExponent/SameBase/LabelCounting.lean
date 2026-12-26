import Mathlib

/-!
# The pigeonhole count behind Lemma C

If the rows of a determinant carry pairwise distinct labels, and only the labels in a finite set
`S` can have weight at most `τ`, then all but `S.card` of the rows have weight above `τ`. So the
total weight is at least `τ * (number of rows - S.card)`.

This is Step 5 of Lemma C in `HANDOFF.md`, stated abstractly.

This file is an addition to OpenAI's library made on a local branch.
-/

namespace OAI

namespace PiExponent

namespace SameBase

open scoped BigOperators

theorem sum_weight_ge_of_injective_labels {ι Λ : Type*} [Fintype ι]
    (label : ι → Λ) (hinj : Function.Injective label) (W : Λ → ℝ)
    (hW : ∀ i, 0 ≤ W (label i)) (τ : ℝ) (hτ : 0 ≤ τ) (S : Finset Λ)
    (hS : ∀ i, W (label i) ≤ τ → label i ∈ S) :
    τ * ((Fintype.card ι : ℝ) - S.card) ≤ ∑ i, W (label i) := by
  classical
  let low : Finset ι := Finset.univ.filter fun i => W (label i) ≤ τ
  have hlow : low.card ≤ S.card := by
    apply Finset.card_le_card_of_injOn label
    · intro i hi
      exact hS i (by simpa [low] using hi)
    · exact hinj.injOn
  have hhigh : ∑ i ∈ lowᶜ, τ ≤ ∑ i, W (label i) :=
    calc ∑ i ∈ lowᶜ, τ ≤ ∑ i ∈ lowᶜ, W (label i) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' : ¬ W (label i) ≤ τ := by simpa [low] using hi
          exact (not_le.mp hi').le
      _ ≤ ∑ i, W (label i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hW i)
  have hcard : (lowᶜ.card : ℝ) = (Fintype.card ι : ℝ) - low.card := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _)]
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at hhigh
  have hlowR : (low.card : ℝ) ≤ S.card := by exact_mod_cast hlow
  have hmul := mul_le_mul_of_nonneg_left hlowR hτ
  linarith

end SameBase

end PiExponent

end OAI
