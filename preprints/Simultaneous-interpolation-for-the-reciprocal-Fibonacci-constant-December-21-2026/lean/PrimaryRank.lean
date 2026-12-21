module

public import PrimaryAtoms

@[expose] public section

namespace FibonacciPrimary
open Finset MeasureScout MeasureScout.Density

theorem mem_newPrimes_iff {d p : ℕ} (hd : 0 < d) :
    p ∈ newPrimes d ↔ p.Prime ∧ p ∣ Nat.fib d ∧
      ∀ j : ℕ, 0 < j → j < d → ¬ p ∣ Nat.fib j := by
  constructor
  · intro h
    have hh := new_exponent hd h
    exact ⟨hh.1,hh.2.1,hh.2.2.1⟩
  · intro h
    have hold : ¬ p ∣ pre Nat.fib (d-1) := by
      intro hf
      obtain ⟨j,hj,he⟩ := pre_factorization_exists (n:=d-1) (p:=p)
      have hp : 0 < (pre Nat.fib (d-1)).factorization p := h.1.factorization_pos_of_dvd
        (pre_pos (fun _ hi => Nat.fib_pos.mpr hi) _).ne' hf
      rw [he] at hp
      have hj0 : 0 < j := by
        by_contra! hz
        have : j = 0 := Nat.eq_zero_of_le_zero hz
        simp [this] at hp
      exact h.2.2 j hj0 (by omega) (Nat.dvd_of_factorization_pos hp.ne')
    have hs : (step Nat.fib d).factorization p = (Nat.fib d).factorization p := by
      rw [step_factorization hd, Nat.factorization_eq_zero_of_not_dvd hold, Nat.sub_zero]
    have hpos : 0 < (step Nat.fib d).factorization p := by
      rw [hs]
      exact h.1.factorization_pos_of_dvd (Nat.fib_pos.mpr hd).ne' h.2.1
    exact mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hpos.ne',hold⟩

theorem newPrimes_disjoint {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a ≠ b) :
    Disjoint (newPrimes a) (newPrimes b) := by
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have ha' := (mem_newPrimes_iff ha).mp hpa
  have hb' := (mem_newPrimes_iff hb).mp hpb
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact hb'.2.2 a ha hlt ha'.2.1
  · exact ha'.2.2 b hb hlt hb'.2.1

end FibonacciPrimary
