module

public import Residual
public import SplitDigits
public import Triangle

@[expose] public section

/-!
# First nonzero residual moment in digit order

Here "first" means that the digit sum is compared before the numerical index.
The comparison is against all natural numbers, including higher powers of p.
The coefficient ring may have zero divisors.
-/

open Polynomial Finset

namespace Expo.Split

variable {p m n b : ℕ} {R ι : Type*} [CommRing R] [CharP R p]

/-- An index detected by a linear functional which vanishes on all earlier rows. -/
def Detects {V : Type*} [Zero V] (p : ℕ) (φ : ℕ → V) (m : ℕ) : Prop :=
  φ m ≠ 0 ∧ ∀ j, (Nat.digits p j).sum < (Nat.digits p m).sum ∨
    (Nat.digits p j).sum = (Nat.digits p m).sum ∧ j < m → φ j = 0

theorem cost (hp : p.Prime) (U : Finset ι) (d : ι → ℕ) (x : ι → R)
    (w : ℕ → ι → R) (hm : ∀ i ∈ U, d i ≤ p) (hx : ∀ i ∈ U, x i ^ p = x i)
    (hn : ∑ i ∈ U, d i ≤ n)
    (h : Detects p (Moments.hasseRow U d x w) m) (hs : (Nat.digits p m).sum < p) :
    ∃ B A, m = B * p + A ∧ A < p ∧ (B + 1) * (B + 2 + 2 * A) / 2 ≤ n := by
  obtain ⟨B, A, hle, hA, hd, heq⟩ := SplitDigits.compress hp m
  let φ := Moments.hasseRow U d x w
  have hφ := heq φ (Moments.hasse_high_reduce hp U d x w hm hx)
  have hB : B < p := by omega
  have he : m = B * p + A := by
    by_contra hne
    exact h.1 (hφ.trans (h.2 _ (.inr ⟨(SplitDigits.sum_two hp hB hA).trans hd.symm,
      lt_of_le_of_ne hle (Ne.symm hne)⟩)))
  refine ⟨B, A, he, hA, ?_⟩
  have ht : A + B < p := by omega
  apply Triangle.capacity_multiplicities U d (s := A + B) rfl _ hn
  apply Moments.hasse_marked_rows hp ht rfl U d x w hm hx
  · intro t ht' i hi
    apply h.2
    left
    rw [SplitDigits.sum_two hp (by omega) (by omega)]
    omega
  · exact he ▸ h.1
  · intro i hi hit
    apply h.2
    right
    rw [SplitDigits.sum_two hp (by omega) (by omega)]
    refine ⟨by omega, ?_⟩
    have := Nat.mul_le_mul_right p (show A + B - i + 1 ≤ B by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

/-- The cost test follows from annihilation and separation of the earlier rows. -/
theorem bound (hp : p.Prime) (U : Finset ι) (d : ι → ℕ) (x : ι → R)
    (L : R[X] →ₗ[R] R) (hd : ∀ i ∈ U, d i ≤ p) (hx : ∀ i ∈ U, x i ^ p = x i)
    (hu : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → IsUnit (x i - x j))
    (ha : ∀ P : R[X], (∏ i ∈ U, (X - C (x i)) ^ d i) ∣ P → L P = 0)
    (hn : ∑ i ∈ U, d i ≤ n)
    (h : Detects p (fun j => L (X ^ j)) m) (hs : (Nat.digits p m).sum < p)
    (hlo : Triangle.T (b + 1) ≤ n) (hhi : n < Triangle.T (b + 2)) :
    m ≤ b * p + Triangle.bonus n b := by
  obtain ⟨w, hw⟩ := Residual.exists_hasse_weights L U x d hu ha
  rw [funext hw] at h
  obtain ⟨B, A, rfl, hA, hc⟩ := cost hp U d x w hd hx hn h hs
  exact Triangle.optimize hA hlo hhi hc

end Expo.Split
