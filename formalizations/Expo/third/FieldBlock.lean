module

public import Weighted
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

/-!
# The approximate annihilator for a finite residue field

If `P` has the coefficient bound with exponent one, `P ^ d` has the bound
with exponent equal to the base-`p` digit sum of `d`. We apply this to
`X ^ q - X` for a power `q` of `p`. Multiplying by `X ^ r` for `r < q`
adds the digit sum of `r` with no carry.

If every prescribed root is a zero of `B` modulo `u`, then `B ^ d` is a
multiple of the product of their linear factors modulo `u ^ k` as soon as
`roots.length + k ≤ d + 1`. The proof keeps multiplicities and supplies
polynomial witnesses for the congruence.
-/

namespace Expo.FieldBlock

open Polynomial Expo.Weighted

variable {R : Type*} [CommRing R] {p q f r : ℕ} {π : R}

/-- Peel off the units digit. Each further digit uses the prime-power
closure of the bound with exponent one. -/
theorem good_pow_digits (hp : p.Prime) (hdiv : π ^ (p - 1) ∣ (p : R))
    {P : R[X]} (hP : good p π 1 P) (d : ℕ) :
    good p π (Nat.digits p d).sum (P ^ d) := by
  induction d using Nat.strongRecOn generalizing P with
  | ind d ih =>
    by_cases hd : d = 0
    · simpa [hd] using good_one p π
    have hpos := Nat.pos_of_ne_zero hd
    have hhigh := ih (d / p) (Nat.div_lt_self hpos hp.one_lt) (good_pow_prime hp hdiv hP)
    have h := good_mul hp (good_pow hp hP (d % p)) hhigh
    rw [← pow_mul, ← pow_add, Nat.mod_add_div] at h
    rwa [Nat.digits_def' hp.one_lt hpos, List.sum_cons]

/-- Concatenate the low `f` digits of `r` (padded with zeros) with those of `d`. -/
theorem digit_sum_block (hp : p.Prime) (hq : q = p ^ f) (hr : r < q) (d : ℕ) :
    (Nat.digits p (q * d + r)).sum = (Nat.digits p r).sum + (Nat.digits p d).sum := by
  subst q
  by_cases hd : d = 0
  · simp [hd]
  have hlen := (Nat.digits_length_le_iff hp.one_lt r).mpr hr
  have h := Nat.digits_append_zeroes_append_digits (n := r)
    (k := f - (Nat.digits p r).length) hp.one_lt (Nat.pos_of_ne_zero hd)
  rw [Nat.add_sub_of_le hlen, Nat.add_comm r] at h
  rw [← h, List.sum_append, List.sum_append, List.sum_const_nat, Nat.mul_zero, Nat.add_zero]

theorem good_X_pow (p : ℕ) (π : R) (r : ℕ) :
    good p π (Nat.digits p r).sum (X ^ r) := by
  rw [X_pow_eq_monomial]
  apply good_monomial
  simp

/-- Both exponents in the residue polynomial have digit sum one. -/
theorem good_residue (hp : p.Prime) (π : R) (hq : q = p ^ f) :
    good p π 1 (X ^ q - X) := by
  have hX : good p π 1 X := by
    simpa [Nat.digits_of_lt p 1 Nat.one_ne_zero hp.one_lt] using good_X_pow p π 1
  refine good_sub ?_ hX
  have hd : (Nat.digits p q).sum = 1 := by
    subst q
    induction f with
    | zero => simp [Nat.digits_of_lt p 1 Nat.one_ne_zero hp.one_lt]
    | succ f ih => rw [pow_succ, digit_sum_mul_base hp, ih]
  simpa only [hd] using good_X_pow p π q

/-- The coefficient bound for the block of degree `q * d + r`. -/
theorem good_block (hp : p.Prime) (hdiv : π ^ (p - 1) ∣ (p : R))
    (hq : q = p ^ f) (hr : r < q) (d : ℕ) :
    good p π (Nat.digits p (q * d + r)).sum (X ^ r * (X ^ q - X) ^ d) := by
  rw [digit_sum_block hp hq hr]
  exact good_mul hp (good_X_pow p π r) (good_pow_digits hp hdiv (good_residue hp π hq) d)

theorem monic_residue (R : Type*) [CommRing R] [Nontrivial R] (hq : 1 < q) :
    (X ^ q - X : R[X]).Monic := by
  apply (monic_X_pow q).sub_of_left
  apply degree_lt_degree
  rwa [natDegree_X, natDegree_X_pow]

theorem monic_block (R : Type*) [CommRing R] [Nontrivial R] (hq : 1 < q) (d r : ℕ) :
    (X ^ r * (X ^ q - X) ^ d : R[X]).Monic :=
  (monic_X_pow r).mul ((monic_residue R hq).pow d)

theorem natDegree_block (R : Type*) [CommRing R] [Nontrivial R] (hq : 1 < q) (d r : ℕ) :
    (X ^ r * (X ^ q - X) ^ d : R[X]).natDegree = q * d + r := by
  have hm := monic_residue R hq
  have hlt : (X : R[X]).natDegree < (X ^ q : R[X]).natDegree := by
    rwa [natDegree_X, natDegree_X_pow]
  rw [(monic_X_pow r).natDegree_mul (hm.pow d), hm.natDegree_pow,
    natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow, natDegree_X_pow,
    Nat.mul_comm d q, Nat.add_comm]

/-- In one factor of `B ^ d`, write `B = (X - a) Q + u c`. In the first
summand one fewer linear factor remains, in the second one fewer power
of `u` remains. Roots need not be distinct. -/
theorem approx_pow (B : R[X]) {u : R} (roots : List R)
    (hu : ∀ a ∈ roots, u ∣ B.eval a) {d k : ℕ} (hlen : roots.length + k ≤ d + 1) :
    ∃ A D : R[X], B ^ d = (roots.map (fun a => X - C a)).prod * A + C (u ^ k) * D := by
  induction d using Nat.strongRecOn generalizing roots k with
  | ind d ih =>
    cases roots with
    | nil => exact ⟨B ^ d, 0, by simp⟩
    | cons a xs =>
      cases k with
      | zero => exact ⟨0, B ^ d, by simp⟩
      | succ k =>
        rw [List.length_cons] at hlen
        cases d with
        | zero => omega
        | succ d =>
          obtain ⟨A₀, D₀, h₀⟩ := ih d (Nat.lt_succ_self d) xs
            (fun x hx => hu x (List.mem_cons_of_mem _ hx)) (k := k + 1) (by omega)
          obtain ⟨A₁, D₁, h₁⟩ := ih d (Nat.lt_succ_self d) (a :: xs) hu
            (k := k) (by rw [List.length_cons]; omega)
          obtain ⟨Q, hQ⟩ := (X_sub_C_dvd_sub_C_eval : X - C a ∣ B - C (B.eval a))
          obtain ⟨c, hc⟩ := hu a (by simp)
          have hfac : B = (X - C a) * Q + C u * C c := by
            rw [← map_mul, ← hc, ← hQ, sub_add_cancel]
          refine ⟨Q * A₀ + C u * C c * A₁, (X - C a) * Q * D₀ + C c * D₁, ?_⟩
          rw [pow_succ']
          conv_lhs => lhs; rw [hfac]
          rw [add_mul]
          conv_lhs => lhs; rw [h₀]
          rw [h₁, List.map_cons, List.prod_cons, pow_succ u, map_mul]
          ring

/-- The field block is a multiple of the prescribed characteristic
polynomial modulo `u ^ k` whenever the residue condition holds. -/
theorem approx_block {u : R} (roots : List R) (hu : ∀ a ∈ roots, u ∣ a ^ q - a)
    {d k : ℕ} (hlen : roots.length + k ≤ d + 1) (r : ℕ) :
    ∃ A D : R[X], X ^ r * (X ^ q - X) ^ d =
      (roots.map (fun a => X - C a)).prod * A + C (u ^ k) * D := by
  have hB : ∀ a ∈ roots, u ∣ (X ^ q - X : R[X]).eval a := by
    simpa only [eval_sub, eval_X_pow, eval_X] using hu
  obtain ⟨A, D, heq⟩ := approx_pow _ roots hB hlen
  refine ⟨X ^ r * A, X ^ r * D, ?_⟩
  rw [heq]
  ring

end Expo.FieldBlock
