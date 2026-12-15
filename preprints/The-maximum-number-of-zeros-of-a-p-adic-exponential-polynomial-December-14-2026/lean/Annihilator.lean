module

public import Capacity
public import Weighted
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

/-!
# Monic annihilators with prescribed linear factors

A block of degree `p ^ a` carries `a + 1` roots counted with multiplicity.
When adding a root, the new polynomial is a multiple of the old one and
the complementary factor vanishes at the new root. This also works when
the new root is already on the list.
-/

open Polynomial

namespace Expo.Annihilator

variable {R : Type*} [CommRing R] [Nontrivial R] {p : ℕ}

/-- A block filled to its full capacity. -/
theorem exists_full_block (hp : 2 ≤ p) (good : Polynomial R → Prop)
    (hlin : ∀ x : R, good (X - C x))
    (hstep : ∀ {P : Polynomial R}, good P → ∀ b : R, good (P ^ p - C b * P))
    (a : ℕ) (roots : List R) (hlen : roots.length = a + 1) :
    ∃ H : Polynomial R, H.Monic ∧ H.natDegree = p ^ a ∧
      (roots.map (fun x => X - C x)).prod ∣ H ∧ good H := by
  induction a generalizing roots with
  | zero =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
    exact ⟨X - C x, monic_X_sub_C x, by simp, by simp, hlin x⟩
  | succ a ih =>
    cases roots with
    | nil => simp at hlen
    | cons x xs =>
      obtain ⟨P, hmon, hdeg, hdvd, hg⟩ := ih xs (by simpa using hlen)
      let b := (P ^ (p - 1)).eval x
      have hlt : (C b * P).natDegree < (P ^ p).natDegree := by
        refine (natDegree_C_mul_le b P).trans_lt ?_
        rw [hmon.natDegree_pow, hdeg]
        have hpos : 0 < p ^ a := Nat.pow_pos (by omega)
        simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right (show 1 < p from hp) hpos
      refine ⟨P ^ p - C b * P, (hmon.pow p).sub_of_left (degree_lt_degree hlt),
        ?_, ?_, hstep hg b⟩
      · rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hmon.natDegree_pow, hdeg, pow_succ']
      · have hfactor : P ^ p - C b * P = (P ^ (p - 1) - C b) * P := by
          rw [sub_mul, ← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [List.map_cons, List.prod_cons, hfactor]
        exact mul_dvd_mul X_sub_C_dvd_sub_C_eval hdvd

/-- Pad unused places with zeros, including when the entire block is empty. -/
theorem exists_block (hp : 2 ≤ p) (good : Polynomial R → Prop)
    (hlin : ∀ x : R, good (X - C x))
    (hstep : ∀ {P : Polynomial R}, good P → ∀ b : R, good (P ^ p - C b * P))
    (a : ℕ) (roots : List R) (hlen : roots.length ≤ a + 1) :
    ∃ H : Polynomial R, H.Monic ∧ H.natDegree = p ^ a ∧
      (roots.map (fun x => X - C x)).prod ∣ H ∧ good H := by
  let padding := List.replicate (a + 1 - roots.length) (0 : R)
  have hfull : (roots ++ padding).length = a + 1 := by
    rw [List.length_append, List.length_replicate, Nat.add_sub_of_le hlen]
  obtain ⟨P, hmon, hdeg, hdvd, hg⟩ :=
    exists_full_block hp good hlin hstep a (roots ++ padding) hfull
  rw [List.map_append, List.prod_append] at hdvd
  exact ⟨P, hmon, hdeg, dvd_trans (dvd_mul_right _ _) hdvd, hg⟩

/-- Combining blocks requires only four closure properties of the coefficient bound. -/
theorem exists_of_rules (hp : 2 ≤ p) (good : ℕ → Polynomial R → Prop)
    (hone : good 0 1)
    (hlin : ∀ x : R, good 1 (X - C x))
    (hstep : ∀ {P : Polynomial R}, good 1 P → ∀ b : R, good 1 (P ^ p - C b * P))
    (hmul : ∀ {d e : ℕ} {P Q : Polynomial R}, good d P → good e Q → good (d + e) (P * Q))
    (m : ℕ) (roots : List R) (h : roots.length ≤ Capacity.weight (Capacity.blocks p m)) :
    ∃ H : Polynomial R, H.Monic ∧ H.natDegree = m ∧
      (roots.map (fun x => X - C x)).prod ∣ H ∧ good (Nat.digits p m).sum H := by
  have combine (bs : List ℕ) (groups : List (List R))
      (hgroups : List.Forall₂ (fun a g => g.length ≤ a + 1) bs groups) :
      ∃ H : Polynomial R, H.Monic ∧ H.natDegree = (bs.map (fun a => p ^ a)).sum ∧
        (groups.flatten.map (fun x => X - C x)).prod ∣ H ∧ good bs.length H := by
    induction hgroups with
    | nil => exact ⟨1, monic_one, by simp, by simp, hone⟩
    | @cons a xs bs gs hx _ ih =>
      obtain ⟨P, hP, dP, divP, gP⟩ := exists_block hp (good 1) hlin hstep a xs hx
      obtain ⟨Q, hQ, dQ, divQ, gQ⟩ := ih
      refine ⟨P * Q, hP.mul hQ, ?_, ?_, ?_⟩
      · rw [hP.natDegree_mul hQ, dP, dQ, List.map_cons, List.sum_cons]
      · rw [List.flatten_cons, List.map_append, List.prod_append]
        exact mul_dvd_mul divP divQ
      · rw [List.length_cons, Nat.add_comm]
        exact hmul gP gQ
  obtain ⟨groups, hflat, hgroups⟩ := Capacity.partition _ _ h
  simpa only [Capacity.sum_blocks hp, Capacity.length_blocks, hflat] using
    combine _ _ hgroups

/-- A monic annihilator whose degree and coefficient bound use the same digits.
The prescribed factors may repeat. -/
theorem exists_good (hp : p.Prime) {π : R} (hdiv : π ^ (p - 1) ∣ (p : R))
    (m : ℕ) (roots : List R) (h : roots.length ≤ Capacity.weight (Capacity.blocks p m)) :
    ∃ H : Polynomial R, H.Monic ∧ H.natDegree = m ∧
      (roots.map (fun x => X - C x)).prod ∣ H ∧ Weighted.good p π (Nat.digits p m).sum H :=
  exists_of_rules hp.two_le (Weighted.good p π) (Weighted.good_one p π)
    (Weighted.good_linear hp π) (Weighted.good_step hp hdiv) (Weighted.good_mul hp) m roots h

end Expo.Annihilator
