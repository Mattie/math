module

public import PowerTest
public import AllWidthFamily
public import ShortPair
public import TwoOnes

@[expose] public section

/-! Sharp two-parameter theorem for the projections of genuine clean power chains. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long
open Paired Paired.Balanced

variable {J l n m : ℕ} {c : ℤ}

/-- The *same residue class* witnesses sharpness of the two independent bounds. -/
theorem critical_class (hl : 3 ≤ l) (hn : 0 < n) :
    Projects l J n (8*(1+(3:ℤ)^(l-1))) ↔
      J < 2*l+1+l%2 ∨ n < 2*((3*l+1)/2) := by
  constructor
  · intro h
    by_contra! e
    exact sharp_family_not_admissible hl ((detects hl e.1 e.2 _).mp h)
  · rintro (h|h)
    · obtain ⟨d,e,a⟩ := all_width_family_residue hl
      exact ⟨d,e,sufficient hn (fewer (a n) (by omega) le_rfl)⟩
    exact ⟨_,Int.ModEq.refl _,(width_fails hl hn h J).1⟩

/-- Both thresholds are necessary, even if the other parameter can be arbitrarily large. -/
theorem exact_window (hl : 3 ≤ l) (hn : 0 < n) :
    (∀ c : ℤ, (∃ d : ℤ, d ≡ c [ZMOD (3:ℤ)^l] ∧ Occurs J n d) ↔
      (∃ q : ℤ, 16*q ≡ c [ZMOD (3:ℤ)^l] ∧ SignRule l q)) ↔
      2*l+1+l%2 ≤ J ∧ 2*((3*l+1)/2) ≤ n := by
  change TestsAll l J n ↔ _
  constructor
  · intro h
    have e := (critical_class (J:=J) hl hn).not.mp
      (fun p => sharp_family_not_admissible hl ((h _).mp p))
    omega
  · exact fun h => detects hl h.1 h.2

/-- An equivalent formulation in terms of a single integer lifting to all windows. -/
theorem exact_lift_window (hl : 3 ≤ l) (hn : 0 < n) :
    (∀ c : ℤ, Projects l J n c ↔
      ∃ d : ℤ, d ≡ c [ZMOD (3:ℤ)^l] ∧ ∀ K m : ℕ, 0 < m → Occurs K m d) ↔
      2*l+1+l%2 ≤ J ∧ 2*((3*l+1)/2) ≤ n := by
  simp_rw [common_lift]
  exact exact_window hl hn

/-- A uniform test for a prefix of paired letters, regardless of any higher letters. -/
theorem paired_initial (w : List Bool) (hm : 2 ≤ m)
    (hj : 4*m ≤ J) (hn : 6*m-2 ≤ n) (a : Occurs J n (coefficient w)) :
    (w.take m).count true ≤ 1 := by
  apply count_true_le_one_of_take_admissible
  apply (detects (l:=2*m-1) (J:=J) (n:=n) (by omega) (by unfold lastIndex; omega)
    (by unfold width; omega) _).mp
  exact ⟨_,Int.ModEq.refl _,a⟩

theorem paired_sharp (w : List Bool) (hm : 2 ≤ w.length)
    (hj : 4*w.length ≤ J) (hn : 6*w.length-2 ≤ n) :
    Occurs J n (coefficient w) ↔ w.count true ≤ 1 := by
  refine ⟨fun a => ?_, fun h => (paired_all w).mpr h _ _ (by omega)⟩
  simpa using paired_initial w hm hj hn a

/-- For each length m ≥ 2, a word with exactly the two endpoint letters set
works at any smaller positive width, even if there are arbitrarily many rows. -/
theorem paired_width_exact (hm : 2 ≤ m) (hj : 4*m ≤ J) (hn : 0 < n) :
    (∀ w : List Bool, w.length = m → (Occurs J n (coefficient w) ↔ w.count true ≤ 1)) ↔
      6*m-2 ≤ n := by
  constructor
  · intro h
    by_contra! hw
    have hd : 1 ≤ m-1 := by omega
    have len : (spacedWord (m-1)).length = m := by rw [spacedWord_length hd]; omega
    have occ := (width_fails (l:=2*m-1) (by omega) hn (by unfold width; omega) J).1
    have eq : coefficient (spacedWord (m-1)) = 8*(1+(3:ℤ)^(2*m-1-1)) := by
      rw [coefficient_spacedWord hd,show 2*m-1-1=2*(m-1) by omega,pow_mul]
      norm_num
    rw [←eq] at occ
    have := (h _ len).mp occ
    rw [spacedWord_count] at this
    omega
  · intro hw w e
    exact paired_sharp w (by omega) (by omega) (by omega)

theorem paired_diagonal (hm : 2 ≤ m) (hn : 0 < n) :
    (∀ w : List Bool, w.length = m → (Occurs n n (coefficient w) ↔ w.count true ≤ 1)) ↔
      6*m-2 ≤ n := by
  constructor
  · intro h
    by_contra! hw
    have hd : 1 ≤ m-1 := by omega
    have len : (spacedWord (m-1)).length = m := by rw [spacedWord_length hd]; omega
    have occ := (width_fails (l:=2*m-1) (by omega) hn (by unfold width; omega) n).1
    have eq : coefficient (spacedWord (m-1)) = 8*(1+(3:ℤ)^(2*m-1-1)) := by
      rw [coefficient_spacedWord hd,show 2*m-1-1=2*(m-1) by omega,pow_mul]
      norm_num
    rw [←eq] at occ
    have := (h _ len).mp occ
    rw [spacedWord_count] at this
    omega
  · exact fun hw => (paired_width_exact hm (by omega) hn).mpr hw

end Erdos406Runs.Intervals.Long
