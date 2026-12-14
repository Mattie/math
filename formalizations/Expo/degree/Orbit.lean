module

public import Ball
public import Moore
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.RingTheory.Ideal.Quotient.Basic

@[expose] public section

/-!
# Separated moment witnesses in the unit ball

We choose a root of `X * ∏ i < ℓ, (X ^ (p ^ ℓ) - X ^ (p ^ i)) = 1`.
The initial factor `X` keeps the polynomial nonconstant even for `ℓ = 0`.
Such a root lies in the unit ball, where the identity ensures that every
displayed difference is a unit. The construction works for any integer
base greater than one, independently of the residue characteristic.
-/

open Finset Polynomial

namespace Expo.Orbit

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem cut_prime : (Ball.cut K zero_lt_one).IsPrime := by
  refine ⟨Ball.cut_proper zero_lt_one le_rfl, ?_⟩
  intro x y hxy
  rw [Ball.cut_mem, Ball.cut_mem]
  change ‖(x : K) * (y : K)‖ < 1 at hxy
  rw [norm_mul] at hxy
  by_contra! h
  exact hxy.not_ge (one_le_mul_of_one_le_of_one_le h.1 h.2)

theorem norm_eq_one {x : Ball.integers K}
    (h : Ideal.Quotient.mk (Ball.cut K zero_lt_one) x ≠ 0) : ‖(x : K)‖ = 1 := by
  refine (Ball.le_one x).antisymm (le_of_not_gt fun hlt => h ?_)
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((Ball.cut_mem zero_lt_one x).mpr hlt)

variable [IsAlgClosed K] {p : ℕ}

/-- A unit and all its required orbit differences are simultaneously units. -/
theorem exists_product_one (hp : 1 < p) (ℓ : ℕ) :
    ∃ a : Ball.integers K, a * (∏ i ∈ range ℓ, (a ^ (p ^ ℓ) - a ^ (p ^ i))) = 1 := by
  let P : Polynomial K := ∏ i ∈ range ℓ, (X ^ (p ^ ℓ) - X ^ (p ^ i))
  have hP : P ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr fun he => ?_
    have hd := congrArg natDegree he
    rw [natDegree_X_pow, natDegree_X_pow] at hd
    exact (Nat.pow_lt_pow_right hp (mem_range.mp hi)).ne' hd
  have hd : (X * P - C (1 : K)).degree ≠ 0 := by
    intro he
    have h := natDegree_eq_zero_iff_degree_le_zero.mpr he.le
    rw [natDegree_sub_C, natDegree_mul X_ne_zero hP, natDegree_X] at h
    omega
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hd
  have he : x * (∏ i ∈ range ℓ, (x ^ (p ^ ℓ) - x ^ (p ^ i))) = 1 := by
    simpa only [IsRoot, eval_sub, eval_mul, eval_X, eval_C, P, eval_prod, eval_pow,
      sub_eq_zero] using hx
  have hle : ‖x‖ ≤ 1 := by
    by_contra! h
    have hfactor (i : ℕ) (hi : i ∈ range ℓ) : 1 ≤ ‖x ^ (p ^ ℓ) - x ^ (p ^ i)‖ := by
      have hlt : ‖-(x ^ (p ^ i))‖ < ‖x ^ (p ^ ℓ)‖ := by
        rw [norm_neg, norm_pow, norm_pow]
        exact pow_lt_pow_right₀ h (Nat.pow_lt_pow_right hp (mem_range.mp hi))
      rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
        max_eq_left hlt.le, norm_pow]
      exact one_le_pow₀ h.le
    have hprod := one_le_prod₀ hfactor
    have hnorm := congrArg (fun z : K => ‖z‖) he
    rw [norm_mul, norm_prod, norm_one] at hnorm
    exact h.not_ge (hnorm ▸ le_mul_of_one_le_right (norm_nonneg x) hprod)
  refine ⟨⟨x, hle⟩, ?_⟩
  apply (Ball.integers K).subtype_injective
  simp only [map_mul, map_prod, map_sub, map_pow, map_one]
  exact he

/-- A root of the product equation has a new last iterate in any
nontrivial homomorphic image of the integral ring. -/
theorem exists_new_iterate {F : Type*} [CommRing F] [Nontrivial F]
    (hp : 1 < p) (ℓ : ℕ) (φ : Ball.integers K →+* F) :
    ∃ a : Ball.integers K, ∀ i < ℓ, (φ a) ^ (p ^ ℓ) ≠ (φ a) ^ (p ^ i) := by
  obtain ⟨a, he⟩ := exists_product_one (K := K) hp ℓ
  have h := congrArg φ he
  simp only [map_mul, map_prod, map_sub, map_pow, map_one] at h
  refine ⟨a, fun i hi hi' => ?_⟩
  have hz : (∏ k ∈ range ℓ, ((φ a) ^ (p ^ ℓ) - (φ a) ^ (p ^ k))) = 0 :=
    prod_eq_zero (mem_range.mpr hi) (sub_eq_zero.mpr hi')
  rw [hz, mul_zero] at h
  exact zero_ne_one h

/-- The frequencies are pairwise at distance one. All required vanishing
moments vanish exactly, and the final moment is a unit. -/
theorem exists_separated_moments (hp : 1 < p) (ℓ : ℕ) :
    ∃ u w : ℕ → Ball.integers K,
      (∀ i ∈ range (ℓ + 2), ∀ j ∈ range (ℓ + 2), i ≠ j → ‖(u i : K) - (u j : K)‖ = 1) ∧
      (∑ j ∈ range (ℓ + 2), (u j) ^ 0 * w j) = 0 ∧
      (∀ i < ℓ, ∑ j ∈ range (ℓ + 2), (u j) ^ (p ^ i) * w j = 0) ∧
      ‖((∑ j ∈ range (ℓ + 2), (u j) ^ (p ^ ℓ) * w j : Ball.integers K) : K)‖ = 1 := by
  let φ := Ideal.Quotient.mk (Ball.cut K zero_lt_one)
  have : (Ball.cut K zero_lt_one).IsPrime := cut_prime
  obtain ⟨a, ha⟩ := exists_new_iterate hp ℓ φ
  obtain ⟨u, w, hsep, hzero, hlow, hlast⟩ :=
    Moore.exists_separated_moments (Nat.zero_lt_of_lt hp) φ a ha
  refine ⟨u, w, ?_, hzero, hlow, norm_eq_one hlast⟩
  intro i hi j hj hij
  apply norm_eq_one (x := u i - u j)
  rw [map_sub, sub_ne_zero]
  exact fun he => hij (hsep hi hj he)

/-- Moment witnesses at the prime of the given norm. The construction above
is independent of the residue characteristic. -/
theorem exists_moments (hp : p.Prime) (_hpK : ‖(p : K)‖ < 1) (ℓ : ℕ) :
    ∃ u w : ℕ → Ball.integers K,
      (∑ j ∈ range (ℓ + 2), (u j) ^ 0 * w j) = 0 ∧
      (∀ i < ℓ, ∑ j ∈ range (ℓ + 2), (u j) ^ (p ^ i) * w j = 0) ∧
      ‖((∑ j ∈ range (ℓ + 2), (u j) ^ (p ^ ℓ) * w j : Ball.integers K) : K)‖ = 1 := by
  obtain ⟨u, w, _, h⟩ := exists_separated_moments (K := K) hp.one_lt ℓ
  exact ⟨u, w, h⟩

end Expo.Orbit
