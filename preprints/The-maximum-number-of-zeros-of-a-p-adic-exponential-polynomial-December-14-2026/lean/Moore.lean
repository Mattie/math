module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section

/-!
# Moment witnesses from a geometric progression of frequencies

Use the coefficients of the polynomial with roots `a ^ (p ^ i)` for
`i < ℓ`. At the frequencies `a ^ j` the moment of order `t` is its value
at `a ^ t`. Appending the frequency zero cancels the constant moment.
-/

open Finset Polynomial

namespace Expo.Moore

variable {R F : Type*} [CommRing R] [Nontrivial R] [CommRing F] [IsDomain F]
  {p ℓ : ℕ}

/-- The same weights give a product formula at every order. -/
theorem factored_weights (p ℓ : ℕ) (a : R) :
    ∃ w : ℕ → R, ∀ t : ℕ,
      ∑ j ∈ range (ℓ + 1), w j * (a ^ j) ^ t = ∏ i ∈ range ℓ, (a ^ t - a ^ (p ^ i)) := by
  let P : Polynomial R := ∏ i ∈ range ℓ, (X - C (a ^ (p ^ i)))
  have hd : P.natDegree = ℓ := by
    simp only [P, natDegree_finsetProd_X_sub_C_eq_card, card_range]
  refine ⟨P.coeff, fun t => ?_⟩
  have hpow (j : ℕ) : (a ^ j) ^ t = (a ^ t) ^ j := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  calc
    _ = P.eval (a ^ t) := by rw [eval_eq_sum_range, hd]; simp only [hpow]
    _ = _ := by simp [P, eval_prod]

/-- Vanishing holds already in the source ring. The last moment stays
nonzero after mapping to the target domain. -/
theorem exists_weights (φ : R →+* F) (a : R)
    (ha : ∀ i < ℓ, (φ a) ^ (p ^ ℓ) ≠ (φ a) ^ (p ^ i)) :
    ∃ w : ℕ → R,
      (∀ i < ℓ, ∑ j ∈ range (ℓ + 1), w j * (a ^ j) ^ (p ^ i) = 0) ∧
      φ (∑ j ∈ range (ℓ + 1), w j * (a ^ j) ^ (p ^ ℓ)) ≠ 0 := by
  obtain ⟨w, hw⟩ := factored_weights p ℓ a
  refine ⟨w, ?_, ?_⟩
  · intro i hi
    rw [hw]
    exact prod_eq_zero (mem_range.mpr hi) (sub_self _)
  · rw [hw, map_prod]
    refine prod_ne_zero_iff.mpr fun i hi => ?_
    rw [map_sub, map_pow, map_pow]
    exact sub_ne_zero.mpr (ha i (mem_range.mp hi))

/-- If the last iterate is new, the first `ℓ + 1` iterates are all different.
A positive period of at most `ℓ` for the ordinary powers would force a collision. -/
theorem no_short_period {M : Type*} [Monoid M] {x : M}
    (ha : ∀ i < ℓ, x ^ (p ^ ℓ) ≠ x ^ (p ^ i)) {d : ℕ} (hd : 0 < d) (hdℓ : d ≤ ℓ) :
    x ^ d ≠ 1 := by
  intro he
  have hmod (n : ℕ) : x ^ n = x ^ (n % d) := by
    calc
      _ = x ^ (d * (n / d) + n % d) := by rw [Nat.div_add_mod]
      _ = _ := by rw [pow_add, pow_mul, he, one_pow, one_mul]
  have hsep (i j : ℕ) (hij : i < j) (hj : j ≤ ℓ) : p ^ i % d ≠ p ^ j % d := by
    intro h
    have heq : x ^ (p ^ i) = x ^ (p ^ j) := by rw [hmod (p ^ i), hmod (p ^ j), h]
    apply ha (i + (ℓ - j)) (by omega)
    calc
      _ = (x ^ (p ^ j)) ^ (p ^ (ℓ - j)) := by
        rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hj]
      _ = _ := by rw [← heq, ← pow_mul, ← pow_add]
  have hc : (range d).card < (range (ℓ + 1)).card := by rw [card_range, card_range]; omega
  obtain ⟨i, hi, j, hj, hne, hij⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := fun k => p ^ k % d) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hd))
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hsep i j hlt (Nat.le_of_lt_succ (mem_range.mp hj)) hij
  · exact hsep j i hlt (Nat.le_of_lt_succ (mem_range.mp hi)) hij.symm

omit [Nontrivial R] in
/-- The chosen geometric progression and its final zero have distinct images. -/
theorem separated_frequencies (hp : 0 < p) (φ : R →+* F) (a : R)
    (ha : ∀ i < ℓ, (φ a) ^ (p ^ ℓ) ≠ (φ a) ^ (p ^ i)) :
    Set.InjOn (fun j : ℕ => φ (if j = ℓ + 1 then 0 else a ^ j)) (range (ℓ + 2)) := by
  have hne (i j : ℕ) (hij : i < j) (hj : j < ℓ + 2) :
      φ (if i = ℓ + 1 then 0 else a ^ i) ≠ φ (if j = ℓ + 1 then 0 else a ^ j) := by
    have hn : (φ a) ^ i ≠ 0 := by
      by_cases hi : i = 0
      · simp [hi]
      refine pow_ne_zero _ fun h => ha 0 (by omega) ?_
      rw [h, zero_pow (pow_ne_zero _ hp.ne'), zero_pow (pow_ne_zero _ hp.ne')]
    rw [ite_eq_right (show i ≠ ℓ + 1 by omega), map_pow]
    by_cases hj' : j = ℓ + 1
    · rwa [ite_eq_left hj', map_zero]
    rw [ite_eq_right hj', map_pow]
    intro he
    apply no_short_period ha (d := j - i) (by omega) (by omega)
    apply mul_left_cancel₀ hn
    rw [← pow_add, Nat.add_sub_of_le hij.le, mul_one, he]
  intro i hi j hj he
  rcases lt_trichotomy i j with hlt | rfl | hlt
  · exact (hne i j hlt (mem_range.mp hj) he).elim
  · rfl
  · exact (hne j i hlt (mem_range.mp hi) he.symm).elim

/-- Add a final zero frequency to kill the constant moment without changing
any of the positive moments. Even the reduced frequencies are distinct. -/
theorem exists_separated_moments (hp : 0 < p) (φ : R →+* F) (a : R)
    (ha : ∀ i < ℓ, (φ a) ^ (p ^ ℓ) ≠ (φ a) ^ (p ^ i)) :
    ∃ u w : ℕ → R, Set.InjOn (φ ∘ u) (range (ℓ + 2)) ∧
      (∑ j ∈ range (ℓ + 2), (u j) ^ 0 * w j) = 0 ∧
      (∀ i < ℓ, ∑ j ∈ range (ℓ + 2), (u j) ^ (p ^ i) * w j = 0) ∧
      φ (∑ j ∈ range (ℓ + 2), (u j) ^ (p ^ ℓ) * w j) ≠ 0 := by
  obtain ⟨w, hzero, hlast⟩ := exists_weights φ a ha
  let u (j : ℕ) := if j = ℓ + 1 then 0 else a ^ j
  let v (j : ℕ) := if j = ℓ + 1 then -(∑ i ∈ range (ℓ + 1), w i) else w j
  have hsum (t : ℕ) : ∑ j ∈ range (ℓ + 2), (u j) ^ t * v j =
      (∑ j ∈ range (ℓ + 1), w j * (a ^ j) ^ t) + (0 : R) ^ t * (-(∑ j ∈ range (ℓ + 1), w j)) := by
    rw [sum_range_succ]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      simp [u, v, (mem_range.mp hj).ne, mul_comm]
    · simp [u, v]
  refine ⟨u, v, separated_frequencies hp φ a ha, ?_, ?_, ?_⟩
  · rw [hsum]
    simp
  · intro i hi
    rw [hsum, hzero i hi, zero_pow (pow_ne_zero _ hp.ne'), zero_mul, add_zero]
  · rwa [hsum, zero_pow (pow_ne_zero _ hp.ne'), zero_mul, add_zero]

/-- The moment equations alone. -/
theorem exists_moments (hp : 0 < p) (φ : R →+* F) (a : R)
    (ha : ∀ i < ℓ, (φ a) ^ (p ^ ℓ) ≠ (φ a) ^ (p ^ i)) :
    ∃ u w : ℕ → R,
      (∑ j ∈ range (ℓ + 2), (u j) ^ 0 * w j) = 0 ∧
      (∀ i < ℓ, ∑ j ∈ range (ℓ + 2), (u j) ^ (p ^ i) * w j = 0) ∧
      φ (∑ j ∈ range (ℓ + 2), (u j) ^ (p ^ ℓ) * w j) ≠ 0 := by
  obtain ⟨u, w, _, h⟩ := exists_separated_moments hp φ a ha
  exact ⟨u, w, h⟩

end Expo.Moore
