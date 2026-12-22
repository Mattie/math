module

public import classify.finite.Good
public import classify.finite.Table

@[expose] public section

namespace PiIntegral.Bulk

theorem fact_eq (m : ℕ) : fact m = m.factorial := by
  induction m with
  | zero => rfl
  | succ m ih => rw [fact, Nat.factorial_succ, ih]

def concrete : Rules where
  span := Span
  rows := Rows table
  good := Good table
  cover := Cover table
  primeSpan := by
    intro n x l h m P F hF hs hl hh he hc
    exact primeSpan n x l h m P hs hl hh he (by rw [← fact_eq, hF]; exact hc)
  extend := by
    intro i j N M hr hs k hk hk'
    rcases Nat.eq_or_lt_of_le hk' with h | h
    · exact dvd_mul_of_dvd_right (hs k h.ge h.le) _
    · exact dvd_mul_of_dvd_left (hr k hk (by omega)) _
  useSpan := useSpan
  join := by
    intro lo hi a b l m n h w u A B x y hc
    exact join (lo:=x) (hi:=y) (l:=l) (m:=m) (n:=n) (h:=h) (w:=w) (u:=u)
      (fun L hx hy => A L (by omega) (by omega))
      (fun L hx hy => B L (by omega) (by omega)) (by omega)
  finish := by
    intro x y l h w A lo hi k hc
    exact finish (l:=l) (h:=h) (w:=w) (lo:=lo) (hi:=hi)
      (fun L hl hh => A L (by omega) (by omega)) k hc.2.2
  merge := merge

theorem dvd_rowProd {k c n : ℕ} (hc : c < n) :
    fastNum (k-c) c ∣ rowProd k n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rowProd]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hc) with rfl | h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) _

theorem dvd_table (a b : ℕ) : fastNum a b ∣ table (a+b) := by
  simpa only [table, Nat.add_sub_cancel] using
    dvd_rowProd (k:=a+b) (c:=b) (n:=a+b+1) (by omega)

end PiIntegral.Bulk
