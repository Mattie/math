module

public import Projection
public import Universal
public import PairedRule

@[expose] public section

/-! Passing from quadratic rows to genuine powers with the prescribed cubic cut. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long
open Paired Paired.Balanced

variable {J l n : ℕ} {c : ℤ}

/-- A single integer lift suffices, independently of both the width and the length. -/
theorem common_lift (c : ℤ) (l : ℕ) :
    (∃ d : ℤ, d ≡ c [ZMOD (3:ℤ)^l] ∧ ∀ J n : ℕ, 0 < n → Occurs J n d) ↔
      Admissible l c := by
  constructor
  · rintro ⟨d,e,h⟩
    have h' := necessary (J:=3*l+3) (n:=4*l+3) (by omega) (by omega)
      (h _ _ (by omega))
    obtain ⟨q,r,s⟩ := necessary_prefix h' (l:=l) (by omega) (by omega)
    exact ⟨q,r.trans e,s⟩
  · intro a
    obtain ⟨d,e,h⟩ := zero_extend a
    exact ⟨d,e,fun J n hn => sufficient hn (work_at_width (h n) J)⟩

theorem occurs_projection (hj : 3*l+1 ≤ J) (hn : 4*l ≤ n)
    (h3 : 3 ≤ J) (hle : J ≤ n) (c : ℤ) :
    (∃ d : ℤ, d ≡ c [ZMOD (3:ℤ)^l] ∧ Occurs J n d) ↔ Admissible l c := by
  simp_rw [criterion h3 hle]
  exact works_projection hj hn c

/-- No lift is taken in this statement. The coefficient stays fixed. -/
theorem all_widths (c : ℤ) :
    (∀ J n : ℕ, 0 < n → Occurs J n c) ↔ ∀ l, Admissible l c := by
  constructor
  · intro h l
    exact necessary_prefix
      (necessary (J:=3*l+3) (n:=4*l+3) (by omega) (by omega) (h _ _ (by omega)))
      (by omega) (by omega)
  · exact fun h J n hn => sufficient hn (work_at_width (h n) J)

/-- Even cofinal occurrence, without requiring all widths, suffices. -/
theorem cofinal (c : ℤ) :
    (∀ r : ℕ, ∃ J n : ℕ, r ≤ J ∧ J ≤ n ∧ Occurs J n c) ↔
      ∀ J n : ℕ, 0 < n → Occurs J n c := by
  constructor
  · intro h
    apply (all_widths c).mpr
    intro l
    obtain ⟨J,n,r,s,a⟩ := h (4*l+3)
    exact necessary_prefix (necessary (by omega) s a) (by omega) (by omega)
  · exact fun h r => ⟨r+1,r+1,by omega,le_rfl,h _ _ (by omega)⟩

/-- The all-length language on paired words. Bits are listed low first. -/
theorem paired_all (w : List Bool) :
    (∀ J n : ℕ, 0 < n → Occurs J n (coefficient w)) ↔ w.count true ≤ 1 :=
  (all_widths _).trans (paired_sign_rule_iff_count_true_le_one w)

theorem paired_finite (w : List Bool)
    (hj : 6*w.length+1 ≤ J) (hn : 8*w.length ≤ n) (h3 : 3 ≤ J) (hle : J ≤ n) :
    Occurs J n (coefficient w) ↔ w.count true ≤ 1 := by
  constructor
  · intro h
    obtain ⟨q,e,s⟩ := necessary_prefix (l:=2*w.length) (necessary h3 hle h)
      (by omega) (by omega)
    exact count_true_le_one_of_paired_sign_rule e s
  · exact fun h => (paired_all w).mpr h _ _ (by omega)

end Erdos406Runs.Intervals.Long
