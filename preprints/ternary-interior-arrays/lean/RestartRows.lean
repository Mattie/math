module

public import RestartPowers
public import GrowWord

@[expose] public section

/-! A triangular selection of digits from a clean array.
At column i we keep rows 0 through i+1, and repeat the last of them. -/
set_option autoImplicit false
namespace Erdos406Runs.Restart
open Erdos406Runs.FirstZeroLow Erdos406Runs.FirstZeroPowers
open Erdos406Runs.GrowWord

variable {U : Rows} {a u x v p j J l : Nat} {c : Int}

def selectRows (U : Rows) (p : Nat) : Rows
  | 0 => U 0/3^p
  | i+1 => selectRows U p i % 3^i + 3^i*(U (i+1)/3^(p+i))

theorem high (U : Rows) (p j : Nat) :
    selectRows U p j / 3^j = U j / 3^(p+j) := by
  cases j with
  | zero => simp [selectRows]
  | succ j =>
    rw [selectRows,Nat.pow_succ,←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (pos _),
      Nat.div_eq_of_lt (Nat.mod_lt _ (pos _)),Nat.zero_add,Nat.div_div_eq_div_mul,
      ← Nat.add_assoc,Nat.pow_succ]

theorem clipped {m t w : Nat} (ht : t ≤ m) (h : Clean m w) :
    Clean t (w % 3^t) := by
  intro i hi
  have dv : 3^i * 3 ∣ 3^t := by rw [←Nat.pow_succ]; exact Nat.pow_dvd_pow _ hi
  rw [← Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ dv,Nat.mod_mul_right_div_self]
  exact h i (by omega)

theorem tail {m t w n : Nat} (ht : t+n ≤ m) (h : Clean m w) :
    Clean n (w / 3^t) := by
  intro i hi
  have a := h (t+i) (by omega)
  rw [Nat.pow_add,← Nat.div_div_eq_div_mul] at a
  exact a

theorem selectedClean (jl : J ≤ l) (cl : ∀ i ≤ J, Clean (p+l) (U i)) :
    ∀ j ≤ J, Clean l (selectRows U p j) := by
  intro j h
  induction j with
  | zero => exact tail (by omega) (cl 0 h)
  | succ j ih =>
    rw [selectRows]
    have left := clipped (t:=j) (by omega) (ih (by omega))
    have right := tail (t:=p+j) (n:=l-j) (by omega) (cl (j+1) h)
    simpa only [Nat.add_sub_of_le (show j≤l by omega)] using
      join (Nat.mod_lt _ (pos j)) left right

theorem selectedDiff (U : Rows) (p j : Nat) :
    delta (selectRows U p) j = 3^j*quo U p j := by
  have h := Nat.mod_add_div (selectRows U p j) (3^j)
  rw [high] at h
  have hi := congrArg Int.ofNat h
  simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul, Int.natCast_pow] at hi
  rw [delta,selectRows,quo]
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
  grind only

def curve : Nat → Int
  | 0 => 0
  | i+1 => curve i + 3^i*A i

theorem curveValue (j : Nat) : 4*curve j = (A j:Int)*(A j-1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have eq := congrArg Int.ofNat (twice j)
    simp at eq
    rw [curve,up]
    simp only [Int.natCast_add,Int.natCast_pow]
    grind only

abbrev State := Nat → Int

/-- There is one common first row. All differences come from clean words
of the same width. -/
def Feasible (J l : Nat) (v : State) : Prop :=
  ∃ (y : Int) (V : Rows), (∀ j ≤ J, Clean l (V j)) ∧
    ∀ j, 1 ≤ j → j ≤ J → ∃ z : Int,
      (V j:Int) - V 0 = (A j:Int)*y + v j + 3^l*z

def start (c : Int) : State := fun j => curve j*c

theorem fromQuotients (jl : J ≤ l) (cl : ∀ i ≤ J, Clean (p+l) (U i))
    (form : ∀ i, i < J → ∃ z : Int,
      quo U p i = quo U p 0 + A i*c + 3^(l-i)*z) :
    Feasible J l (start c) := by
  refine ⟨quo U p 0,selectRows U p,selectedClean jl cl,?_⟩
  suffices h : ∀ j ≤ J, ∃ z : Int, (selectRows U p j:Int) - selectRows U p 0 =
      (A j:Int)*quo U p 0 + curve j*c + 3^l*z from fun j _ h1 => h j h1
  intro j h
  induction j with
  | zero => exact ⟨0,by simp [A,curve]⟩
  | succ j ih =>
    obtain ⟨z,old⟩ := ih (by omega)
    obtain ⟨t,changeQ⟩ := form j h
    have inc := selectedDiff U p j
    unfold delta at inc
    rw [changeQ,Int.mul_add,←Int.mul_assoc _ ((3:Int)^(l-j)),←Int.pow_add,
      Nat.add_sub_of_le (show j≤l by omega)] at inc
    refine ⟨z+t,?_⟩
    rw [up,curve]
    simp only [Int.natCast_add,Int.natCast_pow]
    grind only

/-- The exact comparison starts with all six (or J) incoming carries zero. -/
theorem fromPowers (ha : 1 ≤ a) (hx : x = u % 3^a) (range : v+l ≤ a)
    (cut : Cut x J v l c) (hj : 3 ≤ J) (jl : J ≤ l)
    (cl : ∀ i ≤ J, Clean (height a+v+l) (normalized a u i)) :
    Feasible J l (start c) :=
  fromQuotients jl cl (powerQuotients ha hx range cut hj jl cl)

end Erdos406Runs.Restart
