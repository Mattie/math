module

public import classify.finite.Rules
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace PiIntegral.Bulk

def Span (l h P : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ p ∈ s, l ≤ p ∧ p < h ∧ p.Prime) ∧ ∏ p ∈ s, p = P

theorem factors (n x l h : ℕ) (hs : sorted n x l h = true) :
    ∃ s : Finset ℕ, (∀ p ∈ s, l ≤ p ∧ p < h) ∧ ∏ p ∈ s, p = packedProd n x := by
  induction n generalizing x l with
  | zero => exact ⟨∅, by simp, by simp [packedProd]⟩
  | succ n ih =>
    simp only [sorted, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨s, hs', he⟩ := ih _ _ hs.2
    refine ⟨insert (x % 4194304) s, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hps
      · exact hs.1
      · have := hs' p hps
        omega
    · have hx : x % 4194304 ∉ s := fun hx => by have := hs' _ hx; omega
      rw [Finset.prod_insert hx, he, packedProd]

theorem primeSpan (n x l h m P : ℕ) (hs : sorted n x l h = true)
    (hl : 2 < l) (hh : h ≤ m*m) (he : packedProd n x = P)
    (hc : Nat.gcd P (Nat.factorial m) = 1) : Span l h P := by
  obtain ⟨s, ht, hp⟩ := factors n x l h hs
  refine ⟨s, ?_, hp.trans he⟩
  intro p hps
  have ⟨h₁,h₂⟩ := ht p hps
  refine ⟨h₁,h₂,?_⟩
  by_contra np
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) np
  have hm : p.minFac ≤ m := by
    by_contra! hm
    have := Nat.mul_le_mul hm.le hm.le
    rw [sq] at hsq
    omega
  have hd : p ∣ P := by
    rw [← he, ← hp]
    exact Finset.dvd_prod_of_mem id hps
  have hq := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
  have hd' := Nat.dvd_gcd ((Nat.minFac_dvd p).trans hd)
    (Nat.dvd_factorial (by omega) hm)
  rw [hc] at hd'
  have := Nat.eq_one_of_dvd_one hd'
  omega

end PiIntegral.Bulk
