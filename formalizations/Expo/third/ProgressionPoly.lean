module

public import FieldBlock
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Basic

@[expose] public section

/-! # Approximate annihilators supported on a progression

Write `M = p ^ b`. For each residue representative `a`, a single factor
`X ^ M - C (a ^ M)` accounts for up to `M` roots in that class modulo `u`.
Extra copies increase the precision to `u ^ w`. Multiplying the factors
over all classes preserves the restriction on exponents.
-/

namespace Expo.Third

open Polynomial

variable {R : Type*} [CommRing R] {p M : ℕ}

private noncomputable def factors (l : List R) : R[X] :=
  (l.map (fun x ↦ X - C x)).prod

private theorem factors_append (l r : List R) :
    factors (l ++ r) = factors l * factors r := by
  simp only [factors, List.map_append, List.prod_append]

/-- Reduce modulo the constant polynomial `C u`. The quotient can be
trivial when `u` is a unit. Otherwise it has characteristic `p`. -/
private theorem block_mod (hp : p.Prime) (u : R) (hu : u ∣ (p : R))
    (a : R) (l : List R) (hc : ∀ x ∈ l, u ∣ x - a)
    (b : ℕ) (hlen : l.length ≤ p ^ b) :
    ∃ Q D : R[X], X ^ (p ^ b) - C (a ^ (p ^ b)) = factors l * Q + C u * D := by
  let I := Ideal.span ({C u} : Set R[X])
  let f := Ideal.Quotient.mk I
  have hf (P : R[X]) : f P = 0 ↔ C u ∣ P :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hchar : (p : R[X] ⧸ I) = 0 := by
    rw [← map_natCast f, hf, ← map_natCast (C : R →+* R[X])]
    exact map_dvd C hu
  have hpow : f (X ^ (p ^ b) - C (a ^ (p ^ b))) = f (X - C a) ^ (p ^ b) := by
    rcases subsingleton_or_nontrivial (R[X] ⧸ I) with h | h
    · exact Subsingleton.elim _ _
    · have : Fact p.Prime := ⟨hp⟩
      have : CharP (R[X] ⧸ I) p := by
        rw [← CharP.ringChar_of_prime_eq_zero hp hchar]
        infer_instance
      rw [map_sub, map_pow, map_pow, map_pow, map_sub, sub_pow_char_pow]
  have hprod : f (factors l) = f (X - C a) ^ l.length := by
    clear hlen
    induction l with
    | nil => simp [factors]
    | cons x xs ih =>
      have hx : f (C x) = f (C a) := by
        rw [← sub_eq_zero, ← map_sub, hf, ← map_sub]
        exact map_dvd C (hc x (by simp))
      have he : factors (x :: xs) = (X - C x) * factors xs := by
        simp [factors]
      rw [he, map_mul, map_sub, hx, ← map_sub, ih (fun y hy ↦ hc y (by simp [hy])),
        List.length_cons, pow_succ']
  let Q := (X - C a) ^ (p ^ b - l.length)
  have hd : C u ∣ X ^ (p ^ b) - C (a ^ (p ^ b)) - factors l * Q := by
    unfold Q
    rw [← hf, map_sub, hpow, map_mul, hprod, map_pow, ← pow_add,
      Nat.add_sub_of_le hlen, sub_self]
  obtain ⟨D, hD⟩ := hd
  exact ⟨Q, D, (sub_eq_iff_eq_add'.mp hD)⟩

/-- In the product with one more copy of `V`, the main term removes a
prefix of at most `M` linear factors. The error term removes one power
of `u`. This is the block version of the argument for `FieldBlock.approx_pow`. -/
private theorem blocks_pow (u a : R) (V : R[X])
    (hV : ∀ s : List R, (∀ x ∈ s, u ∣ x - a) → s.length ≤ M →
      ∃ Q D : R[X], V = factors s * Q + C u * D)
    (l : List R) (hc : ∀ x ∈ l, u ∣ x - a)
    {d w : ℕ} (hlen : l.length + w * M < (d + 1) * M) :
    ∃ A B : R[X], V ^ d = factors l * A + C (u ^ w) * B := by
  induction d generalizing l w with
  | zero =>
    cases w with
    | zero => exact ⟨0, 1, by simp⟩
    | succ w => rw [Nat.succ_mul, Nat.one_mul] at hlen; omega
  | succ d ih =>
    cases w with
    | zero => exact ⟨0, V ^ (d + 1), by simp⟩
    | succ w =>
      have hl : l.length + w * M < (d + 1) * M := by
        rw [Nat.succ_mul w, Nat.succ_mul (d + 1)] at hlen
        omega
      have hdrop : ∃ A B : R[X],
          V ^ d = factors (l.drop M) * A + C (u ^ (w + 1)) * B := by
        by_cases hsmall : l.length < M
        · exact ⟨V ^ d, 0, by simp [List.drop_eq_nil_of_le hsmall.le, factors]⟩
        refine ih (l.drop M) (fun x hx ↦ hc x (List.mem_of_mem_drop hx)) ?_
        rw [List.length_drop, Nat.succ_mul w]
        omega
      obtain ⟨A₀, B₀, h₀⟩ := hdrop
      obtain ⟨A₁, B₁, h₁⟩ := ih l hc hl
      obtain ⟨Q, D, he⟩ := hV (l.take M) (fun x hx ↦ hc x (List.mem_of_mem_take hx))
        (by rw [List.length_take]; exact min_le_left _ _)
      have hprod : factors l = factors (l.take M) * factors (l.drop M) := by
        rw [← factors_append, List.take_append_drop]
      refine ⟨Q * A₀ + C u * D * A₁, factors (l.take M) * Q * B₀ + D * B₁, ?_⟩
      rw [pow_succ']
      conv_lhs => lhs; rw [he]
      rw [add_mul]
      conv_lhs => lhs; rw [h₀]
      rw [h₁, hprod, pow_succ u, map_mul]
      ring

/-- For a single residue class use exactly `l.length / M + w` copies.
The quotient rounds down, leaving the stated additive degree allowance. -/
private theorem class_pow (hp : p.Prime) (u : R) (hu : u ∣ (p : R))
    (a : R) (l : List R) (hc : ∀ x ∈ l, u ∣ x - a) (b w : ℕ) :
    ∃ A B : R[X], (X ^ (p ^ b) - C (a ^ (p ^ b))) ^ (l.length / (p ^ b) + w) =
      factors l * A + C (u ^ w) * B := by
  have hM := pow_pos hp.pos b
  refine blocks_pow u a _ (fun s hs ↦ block_mod hp u hu a s hs b) l hc ?_
  rw [Nat.succ_mul, Nat.add_mul]
  have := Nat.div_add_mod' l.length (p ^ b)
  have := Nat.mod_lt l.length hM
  omega

/-- Splitting a list by membership in one class preserves multiplicities. -/
private theorem split_class (u a : R) (S l : List R)
    (hc : ∀ x ∈ l, ∃ y ∈ a :: S, u ∣ x - y) :
    ∃ s t : List R, (∀ x ∈ s, u ∣ x - a) ∧ (∀ x ∈ t, ∃ y ∈ S, u ∣ x - y) ∧
      s.length + t.length = l.length ∧ factors l = factors s * factors t := by
  classical
  let f (x : R) := decide (u ∣ x - a)
  have hperm := List.filter_append_perm f l
  refine ⟨l.filter f, l.filter (fun x ↦ !f x), ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  · intro x hx
    obtain ⟨hx, hne⟩ := List.mem_filter.mp hx
    have hxa : ¬ u ∣ x - a := by simpa [f] using hne
    obtain ⟨y, hy, he⟩ := hc x hx
    rcases List.mem_cons.mp hy with rfl | hy
    · exact (hxa he).elim
    · exact ⟨y, hy, he⟩
  · simpa only [List.length_append] using hperm.length_eq
  · rw [← factors_append]
    exact (hperm.map (fun x ↦ X - C x)).prod_eq.symm

/-- Construct the polynomial before substituting `X ^ (p ^ b)` for `X`. -/
private theorem progression_expand [Nontrivial R] (hp : p.Prime) (u : R) (hu : u ∣ (p : R))
    (S l : List R) (hc : ∀ x ∈ l, ∃ a ∈ S, u ∣ x - a) (b w : ℕ) :
    ∃ P A B : R[X], P.Monic ∧ P.natDegree * p ^ b ≤ l.length + S.length * w * p ^ b ∧
      expand R (p ^ b) P = factors l * A + C (u ^ w) * B := by
  induction S generalizing l with
  | nil =>
    have hl : l = [] := by
      cases l with
      | nil => rfl
      | cons x xs => simpa using hc x (by simp)
    exact ⟨1, 1, 0, monic_one, by simp, by simp [hl, factors]⟩
  | cons a S ih =>
    obtain ⟨s, t, hs, ht, hlen, hprod⟩ := split_class u a S l hc
    obtain ⟨A₀, B₀, h₀⟩ := class_pow hp u hu a s hs b w
    obtain ⟨P, A₁, B₁, hP, hdeg, h₁⟩ := ih t ht
    let D : R[X] := (X - C (a ^ (p ^ b))) ^ (s.length / (p ^ b) + w)
    have hm : D.Monic := (monic_X_sub_C _).pow _
    have hD : expand R (p ^ b) D = factors s * A₀ + C (u ^ w) * B₀ := by
      unfold D
      rw [map_pow, map_sub, expand_X, expand_C]
      exact h₀
    have hsize : D.natDegree * p ^ b ≤ s.length + w * p ^ b := by
      unfold D
      rw [(monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, Nat.mul_one, Nat.add_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    refine ⟨D * P, A₀ * A₁, B₀ * expand R (p ^ b) P + factors s * A₀ * B₁,
      hm.mul hP, ?_, ?_⟩
    · rw [hm.natDegree_mul hP, List.length_cons, Nat.add_mul, Nat.succ_mul S.length,
        Nat.add_mul (S.length * w)]
      omega
    · rw [map_mul, hprod, hD, h₁]
      ring

/-- A monic approximate annihilator supported on multiples of `p ^ b`.
Each listed residue representative contributes at most `w * p ^ b` to
the excess degree, regardless of how many roots it represents. -/
theorem progression_poly {R : Type*} [CommRing R] [IsDomain R] {p : ℕ}
    (hp : p.Prime) (u : R) (hu : u ∣ (p : R))
    (S l : List R) (hc : ∀ x ∈ l, ∃ a ∈ S, u ∣ x - a) (b w : ℕ) (hw : 1 ≤ w) :
    ∃ P A B : R[X], P.Monic ∧ P.natDegree ≤ l.length + S.length * w * p ^ b ∧
      (∀ j, P.coeff j ≠ 0 → p ^ b ∣ j) ∧
      P = (l.map (fun a ↦ X - C a)).prod * A + C (u ^ w) * B := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  obtain ⟨P, A, B, hm, hdeg, he⟩ := progression_expand hp u hu S l hc b (k + 1)
  have hM := pow_pos hp.pos b
  refine ⟨expand R (p ^ b) P, A, B, hm.expand hM, ?_, ?_, he⟩
  · rwa [natDegree_expand]
  · intro j hj
    by_contra h
    exact hj (by rw [coeff_expand hM, ite_eq_right h])

end Expo.Third
