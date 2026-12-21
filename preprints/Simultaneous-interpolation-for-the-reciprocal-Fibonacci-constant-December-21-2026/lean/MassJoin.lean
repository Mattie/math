module

public import MassBounds

@[expose] public section

namespace FibonacciMass

theorem block_append (s n m : ℕ) :
    block s (n+m) = block s n ++ block (s+n) m := by
  simp [block, List.range_add, List.flatMap_append, List.flatMap_map, add_assoc]

theorem block_last {s n : ℕ} (hn : 0 < n)
    (hb : before (s+n) ≠ none) : (block s n).getLast? = before (s+n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [show s + (k+1) = s+k+1 by omega] at hb ⊢
  change (block s (k+1)).getLast? = _
  rw [block_append, List.getLast?_append]
  have h : (block (s+k) 1).getLast? = before (s+k+1) := by simp [block, before]
  rw [h]
  cases hc : before (s+k+1) with
  | none => contradiction
  | some a => rfl

structure Checked (start n count : ℕ) (credit : ℤ) : Prop where
  scan_ok : scan (before start) (block start n) = some ⟨count, credit⟩
  positive : 0 < n
  endpoint : before (start+n) ≠ none

theorem Checked.append {s n m c d : ℕ} {u v : ℤ}
    (a : Checked s n c u) (b : Checked (s+n) m d v) :
    Checked s (n+m) (c+d) (u+v) := by
  refine ⟨?_, Nat.add_pos_left a.positive m, ?_⟩
  · rw [block_append]
    change _ = some (combine ⟨c,u⟩ ⟨d,v⟩)
    apply scan_append a.scan_ok
    rw [block_last a.positive a.endpoint]
    cases he : before (s+n) with
    | none => exact (a.endpoint he).elim
    | some r => simpa only [he, Option.some_or] using b.scan_ok
  · simpa only [Nat.add_assoc] using b.endpoint

end FibonacciMass
