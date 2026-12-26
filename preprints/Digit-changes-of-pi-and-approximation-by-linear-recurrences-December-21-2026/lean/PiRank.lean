import SparseApproximation
import STPi
import OrderLimit
import Mathlib.Analysis.Real.Pi.Irrational

/-! The first bit after the radix point is indexed by zero.
The limits measure the least order of a real affine recurrence. -/

namespace PiRank

open Filter BinaryRank
open scoped Topology

private theorem order_pi : HalfOrder Real.pi :=
  halfOrder_of_sparseLower _ Real.pi_pos.le
    (sparseLower_of_binaryST pi_binaryST irrational_pi)

theorem sparse :
    ∀ C E : ℕ, ∀ᶠ M : ℕ in atTop,
      ∀ (q : ℕ) (p : ℤ) (n : ℕ) (a : Fin E → ℤ) (s : Fin E → ℕ),
        1 ≤ q → q ≤ 2 ^ (C * M) → n ≤ C * M →
        (∀ i, |a i| ≤ 1) → (∀ i, s i ≤ C * M) →
        1 ≤ (2 : ℝ) ^ M * (q : ℝ) *
          |(q : ℝ) * (2 : ℝ) ^ n *
            (Real.pi - ∑ i : Fin E, (a i : ℝ) / (2 : ℝ) ^ (s i)) - (p : ℝ)| := by
  exact sparseLower_of_binaryST pi_binaryST irrational_pi

theorem lower :
    ∀ C E : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ n d : ℕ, n ≤ C * N → ∀ v : ℕ → Fin 2,
        (∃ m : ℕ, m ≤ d ∧ ∃ c : ℝ, ∃ a : Fin m → ℝ,
          ∀ j : ℕ, j + d < N → ((v (j + m)).val : ℝ) =
            c + ∑ i : Fin m, a i * ((v (j + i.val)).val : ℝ)) →
        ((Finset.range N).filter fun k =>
          ⌊Real.pi * (2 : ℝ) ^ (n + k + 1)⌋₊ % 2 ≠ (v k).val).card ≤ E →
        (1 / 2 - ε) * (N : ℝ) ≤ (d : ℝ) := by
  exact order_pi

theorem upper :
    ∀ (v : ℕ → Fin 2) (N : ℕ),
      ∃ m : ℕ, m ≤ N / 2 ∧ ∃ c : ℝ, ∃ a : Fin m → ℝ,
        ∀ j : ℕ, j + N / 2 < N → ((v (j + m)).val : ℝ) =
          c + ∑ i : Fin m, a i * ((v (j + i.val)).val : ℝ) := by
  exact affine_half

theorem edited_limit :
    ∀ (C E : ℕ) (n : ℕ → ℕ) (v : ℕ → ℕ → Fin 2),
      (∀ᶠ N : ℕ in atTop, n N ≤ C * N ∧
        ((Finset.range N).filter fun k =>
          ⌊Real.pi * (2 : ℝ) ^ (n N + k + 1)⌋₊ % 2 ≠ (v N k).val).card ≤ E) →
      ∃ d : ℕ → ℕ,
        (∀ N : ℕ,
          (∃ m : ℕ, m ≤ d N ∧ ∃ c : ℝ, ∃ a : Fin m → ℝ,
            ∀ j : ℕ, j + d N < N → ((v N (j + m)).val : ℝ) =
              c + ∑ i : Fin m, a i * ((v N (j + i.val)).val : ℝ)) ∧
          ∀ t : ℕ,
            (∃ m : ℕ, m ≤ t ∧ ∃ c : ℝ, ∃ a : Fin m → ℝ,
              ∀ j : ℕ, j + t < N → ((v N (j + m)).val : ℝ) =
                c + ∑ i : Fin m, a i * ((v N (j + i.val)).val : ℝ)) →
            d N ≤ t) ∧
        Tendsto (fun N => (d N : ℝ) / (N : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
  intro C E n v h
  refine ⟨fun N => affineOrder (v N) N, ?_, order_pi.tendsto_edited C E n v h⟩
  exact fun N => ⟨affineOrder_spec _ _, fun _ h' => affineOrder_min h'⟩

theorem prefix_limit :
    ∃ d : ℕ → ℕ,
      (∀ N : ℕ,
        (∃ m : ℕ, m ≤ d N ∧ ∃ c : ℝ, ∃ a : Fin m → ℝ,
          ∀ j : ℕ, j + d N < N →
            ((⌊Real.pi * (2 : ℝ) ^ (j + m + 1)⌋₊ % 2 : ℕ) : ℝ) =
              c + ∑ i : Fin m, a i *
                ((⌊Real.pi * (2 : ℝ) ^ (j + i.val + 1)⌋₊ % 2 : ℕ) : ℝ)) ∧
        ∀ t : ℕ,
          (∃ m : ℕ, m ≤ t ∧ ∃ c : ℝ, ∃ a : Fin m → ℝ,
            ∀ j : ℕ, j + t < N →
              ((⌊Real.pi * (2 : ℝ) ^ (j + m + 1)⌋₊ % 2 : ℕ) : ℝ) =
                c + ∑ i : Fin m, a i *
                  ((⌊Real.pi * (2 : ℝ) ^ (j + i.val + 1)⌋₊ % 2 : ℕ) : ℝ)) →
          d N ≤ t) ∧
      Tendsto (fun N => (d N : ℝ) / (N : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
  refine ⟨fun N => affineOrder (binaryDigit Real.pi) N, ?_, order_pi.tendsto_prefix⟩
  intro N
  exact ⟨affineOrder_spec (binaryDigit Real.pi) N,
    fun t h => affineOrder_min (v := binaryDigit Real.pi) (N := N) (d := t) h⟩

end PiRank
