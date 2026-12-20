module

public import Universal
public import Forbidden
public import ToRows
public import Closure7
public import Closure8

@[expose] public section

/-! Classification of the paired coefficients at genuine interior intervals. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Paired

theorem sevenRows {m n : Nat} {f : Bits} (hf : Padded f m) (hn : 0 < n) :
    Occurs 6 n (8 * value f m) := sevenPowers hf hn

theorem eight (w : List Bool) {n : Nat} (hn : 2*w.length+10 ≤ n) :
    Occurs 7 n (coefficient w) ↔ ¬ somewhere forbidden7 (paddedWord w) := by
  rw [criterion (by decide) (by omega), ← initial_works (by decide) (by decide),
    J7.verified.result w (by omega), avoidance7]

theorem nine (w : List Bool) {n : Nat} (hn : 2*w.length+12 ≤ n) :
    Occurs 8 n (coefficient w) ↔ ¬ somewhere forbidden8 (paddedWord w) := by
  rw [criterion (by decide) (by omega), ← initial_works (by decide) (by decide),
    J8.verified.result w (by omega), avoidance8]

end Erdos406Runs.Intervals.Paired
