module

public import IntervalData

@[expose] public section

/-! A multiset of at most two occurrences per ternary digit. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals
open Erdos406Runs.Witness Erdos406Runs.Restart Finset

def Targets (n w : ℕ) (P : ℤ) (I : Finset ℕ) (d : ℕ → ℕ) :=
  (∀ i ∈ I, i < 2*n ∧ d i < w) ∧ (∑ i ∈ I, (3:ℤ)^d i) = P

variable {n : ℕ}

theorem digits {P : ℤ} (h : 0 ≤ P) (lt : P < 3^n) :
    ∃ I d, Targets n n P I d := by
  induction n generalizing P with
  | zero =>
    rw [pow_zero] at lt
    exact ⟨∅,fun _ => 0,by simp [Targets,show P=0 by omega]⟩
  | succ n ih =>
    rw [pow_succ] at lt
    obtain ⟨I,d,b,r⟩ := ih (P:=P/3) (by omega) (by omega)
    let f := fun i => if i < 2*n then d i+1 else 0
    have a : (∑ i ∈ I, (3:ℤ)^f i) = 3 * (P/3) := by
      rw [← r,mul_sum]
      apply sum_congr rfl
      intro i hi
      simp [f,(b i hi).1,pow_succ']
    have c (i : ℕ) (hi : i ∈ I) : i < 2*(n+1) ∧ f i < n+1 := by
      have := b i hi
      unfold f
      split <;> omega
    have ni : 2*n ∉ I := fun hi => (lt_irrefl _ (b _ hi).1)
    have nj : 2*n+1 ∉ insert (2*n) I := by
      simp only [mem_insert]
      rintro (he | h')
      · omega
      · have := b _ h'
        omega
    rcases (show P%3=0 ∨ P%3=1 ∨ P%3=2 by omega) with h' | h' | h'
    · exact ⟨I,f,c,by omega⟩
    · refine ⟨insert (2*n) I,f,?_,?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · simp [f]
        · exact c i hi
      · rw [sum_insert ni,a,show f (2*n) = 0 by simp [f],pow_zero]
        omega
    · refine ⟨insert (2*n+1) (insert (2*n) I),f,?_,?_⟩
      · intro i hi
        simp only [mem_insert] at hi
        rcases hi with rfl | rfl | hi
        · simp [f]; omega
        · simp [f]
        · exact c i hi
      · rw [sum_insert nj,sum_insert ni,a,show f (2*n) = 0 by simp [f],
          show f (2*n+1) = 0 by simp [f],pow_zero]
        omega

theorem shiftedTargets {P : ℤ} (h : 0 ≤ P) (lt : P < 3^n) (l : ℕ) :
    ∃ I d, Targets n (l+n) (3^l*P) I d := by
  obtain ⟨I,d,b,r⟩ := digits h lt
  refine ⟨I,fun i => l+d i,?_,?_⟩
  · intro i hi
    exact ⟨(b i hi).1,Nat.add_lt_add_left (b i hi).2 l⟩
  · rw [← r,mul_sum]
    exact sum_congr rfl fun i _ => pow_add _ _ _

lemma inverseTwo (v : ℤ) (n : ℕ) :
    ∃ u : ℤ, 0 ≤ u ∧ u < 3^n ∧ 2*u ≡ v [ZMOD (3:ℤ)^n] := by
  let t := -aa n*v
  have ht : t%3^n ≡ t [ZMOD (3:ℤ)^n] := Int.emod_emod ..
  refine ⟨_,Int.emod_nonneg _ (pos3i n).ne',Int.emod_lt_of_pos _ (pos3i n),
    (ht.mul_left 2).trans ?_⟩
  rw [show 2*t = v + 3^n*(-v) by unfold t; rw [←two]; ring]
  exact Int.add_mul_emod_self_left ..

theorem inverseEight (v : ℤ) (n : ℕ) :
    ∃ u : ℤ, 0 ≤ u ∧ u < 3^n ∧ 8*u ≡ v [ZMOD (3:ℤ)^n] := by
  obtain ⟨x,_,_,h⟩ := inverseTwo v n
  obtain ⟨y,_,_,g⟩ := inverseTwo x n
  obtain ⟨z,hz,lz,f⟩ := inverseTwo y n
  refine ⟨z,hz,lz,?_⟩
  rw [show 8*z=2*(2*(2*z)) by ring]
  exact (((f.mul_left 2).trans g).mul_left 2).trans h

end Erdos406Runs.Intervals
