module

public import Tuples

@[expose] public section

set_option autoImplicit false

namespace Erdos406Runs.Witness
open Finset

theorem marksSq (S : Finset ℕ) (Q : ℤ) :
    (marks S Q)^2 = ∑ p ∈ pairs S, pairMult p * Q^pairIndex p := by
  unfold marks pairs
  rw [sq, sum_mul, sum_filter, sum_product]
  simp only [mul_sum, ← pow_add]
  have splitPair (i j : ℕ) : Q^(i+j) =
      (if i ≤ j then Q^(i+j) else 0) + (if j < i then Q^(j+i) else 0) := by
    by_cases h : i ≤ j
    · simp [h, not_lt.mpr h]
    · simp [h, lt_of_not_ge h, add_comm]
  conv_lhs => enter [2, i, 2, j]; rw [splitPair]
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun i j => if j < i then Q^(j+i) else 0), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [pairMult, pairIndex, h, h.le, h.ne, two_mul]
  · simp [pairMult, pairIndex, h]
  · simp [h.not_ge, h.not_gt]

private theorem rotateSum (S : Finset ℕ) (f : ℕ → ℕ → ℕ → ℤ) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, f i j k) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, f k i j := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- Insert the free mark before any equal entries of the ordered pair.
The second and third positions therefore require a strict increase. -/
private theorem insertMark (S : Finset ℕ) (Q : ℤ) (w : ℕ × ℕ → ℤ)
    (v : ℕ × ℕ × ℕ → ℤ)
    (hv : ∀ i j k : ℕ, i ≤ j → j ≤ k →
      w (j,k) + (if i < j then w (i,k) else 0) +
        (if j < k then w (i,j) else 0) = v (i,j,k)) :
    marks S Q * (∑ p ∈ pairs S, w p * Q^pairIndex p) =
      ∑ p ∈ trips S, v p * Q^triIndex p := by
  let term (i j k : ℕ) := w (j,k) * Q^(i+j+k)
  let a (i j k : ℕ) := if i ≤ j ∧ j ≤ k then term i j k else 0
  let b (i j k : ℕ) := if j < i ∧ i ≤ k then term i j k else 0
  let c (i j k : ℕ) := if j ≤ k ∧ k < i then term i j k else 0
  have splitTerm (i j k : ℕ) :
      Q^i * (if j ≤ k then w (j,k) * Q^(j+k) else 0) =
        a i j k + b i j k + c i j k := by
    have ht : Q^i * (w (j,k) * Q^(j+k)) = term i j k := by
      unfold term
      rw [add_assoc, pow_add Q i, mul_left_comm]
    unfold a b c
    split_ifs <;> omega
  unfold marks pairs trips
  rw [sum_filter, sum_filter, sum_product, sum_product, sum_mul]
  simp only [pairIndex, triIndex, sum_product, mul_sum, splitTerm, sum_add_distrib]
  rw [sum_comm (f := fun i j => ∑ k ∈ S, b i j k), rotateSum S c,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  unfold a b c term
  by_cases h : i ≤ j ∧ j ≤ k
  · rw [← hv i j k h.1 h.2, add_comm j i, show k+i+j = i+j+k by omega]
    simp only [h.1, h.2, true_and, and_true, ↓reduceIte, add_mul]
    split_ifs <;> simp
  · split_ifs <;> omega

theorem marksCu (S : Finset ℕ) (Q : ℤ) :
    (marks S Q)^3 = ∑ p ∈ trips S, triMult p * Q^triIndex p := by
  rw [pow_succ', marksSq]
  apply insertMark
  intro i j k hij hjk
  simp only [pairMult, triMult]
  split_ifs <;> omega

theorem marksOff (S : Finset ℕ) (Q : ℤ) :
    marks S Q * off S Q = ∑ p ∈ trips S, crossMult p * Q^triIndex p := by
  unfold off
  apply insertMark S Q (fun p => if p.1 = p.2 then 0 else 1)
  intro i j k hij hjk
  simp only [crossMult]
  split_ifs <;> omega


end Erdos406Runs.Witness
