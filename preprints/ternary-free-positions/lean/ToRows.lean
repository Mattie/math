module

public import Correct
public import IntervalData

@[expose] public section

/-! At the initial carry vector the first two independent inputs are
exactly the initial row and the initial row plus the common slope. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Paired
open Erdos406Runs.Witness Erdos406Runs.FirstZeroLow

theorem tidy_bits (n : Nat) (z : Int) :
    tidy n z ↔ ∀ i < n, bit z i ≤ 1 := by
  induction n generalizing z with
  | zero => simp [tidy]
  | succ n ih =>
    rw [tidy, ih]
    have e (i : Nat) : bit (z/3) i = bit z (i+1) := by
      rw [bit, bit, pow_succ', Int.ediv_ediv_of_nonneg (by decide)]
    constructor
    · rintro ⟨a,b⟩ (_|i) hi
      · simpa [bit] using a
      · rw [← e]
        exact b i (by omega)
    · intro h
      exact ⟨by simpa [bit] using h 0 (by omega), fun i hi => by rw [e]; exact h _ (by omega)⟩

theorem tidy_clean (n : Nat) (z : Int) : tidy n z ↔ CleanTo n z := by
  rw [tidy_bits]
  exact ⟨clean_at, fun h => h.bit_le⟩

theorem row_constants (j : Nat) (hj : j ≤ 8) :
    ((A j * (A j-1) / 4 : Nat) : Int) = cc j := by
  interval_cases j <;> decide +kernel

theorem initial_rows (k n : Nat) (c w v : Int) (hk : k ≤ 7) :
    rows n c w v (constants k) ((constants k).map Prod.fst) ↔
    ∀ j, 2 ≤ j → j ≤ k+1 → CleanTo n (Pattern w (v-w) c j) := by
  induction k with
  | zero => simp [constants, rows]; omega
  | succ k ih =>
    change rows n c w v ((A (k+2), A (k+2)*(A (k+2)-1)/4)::constants k)
      (A (k+2)::(constants k).map Prod.fst) ↔ _
    rw [rows, ih (by omega), tidy_clean, row_constants (k+2) (by omega),
        sub_self, zero_add]
    constructor
    · rintro ⟨top, rest⟩ j hj h
      by_cases e : j = k+2
      · subst j
        exact top
      · exact rest j hj (by omega)
    · intro h
      exact ⟨h (k+2) (by omega) (by omega), fun j hj h' => h j hj (by omega)⟩

theorem initial_works {J n : Nat} {c : Int} (hJ : 1 ≤ J) (h8 : J ≤ 8) :
    survives (constants (J-1)) (init J) n c ↔ Works J n c := by
  simp only [survives, init, List.mem_singleton, exists_eq_left, tidy_clean,
             initial_rows (J-1) n c _ _ (by omega), Nat.sub_add_cancel hJ]
  constructor
  · rintro ⟨w,v,hw,hv,h⟩
    refine ⟨w,v-w,fun j hj => ?_⟩
    match j with
    | 0 => simpa [Pattern,aa,cc,A,Erdos406Runs.Restart.curve] using hw
    | 1 =>
      rw [Pattern,show aa 1 = 1 by decide,show cc 1 = 0 by decide,one_mul,zero_mul,
        add_zero,add_sub_cancel]
      exact hv
    | j+2 => exact h _ (by omega) hj
  · rintro ⟨w,y,h⟩
    refine ⟨w,w+y,?_,?_,?_⟩
    · simpa [Pattern,aa,cc,A,Erdos406Runs.Restart.curve] using h 0 (by omega)
    · simpa [Pattern,show aa 1 = 1 by decide,show cc 1 = 0 by decide] using h 1 hJ
    · rw [add_sub_cancel_left]
      exact fun j _ h' => h j h'

end Erdos406Runs.Intervals.Paired
