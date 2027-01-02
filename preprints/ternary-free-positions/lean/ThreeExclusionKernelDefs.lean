module
public import TopGap
@[expose] public section

set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap
open Erdos406Runs.FirstZeroLow Erdos406Runs.Witness

def coeffNat (d r : ℕ) : ℕ := 1+3^d+3^(d+r)

def prepare (x : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range 7).map fun j =>
    let a := A j
    (a*x*x,6*a*x,B j*x*x*x)

def digitTests (data : List (ℕ × ℕ × ℕ)) (p w : ℕ) : Bool :=
  data.all (fun (u,_,_) => (w+u)/p%3 != 2) &&
  let m := p*3
  let signs := data.map fun (_,v,b) => (v*w+b+m/2)/m%3
  (signs.all (· != 1) || signs.all (· != 2))

def canExtend (data : List (ℕ × ℕ × ℕ)) (p w : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 =>
    (digitTests data p w && canExtend data (p*3) w n) ||
    (digitTests data p (w+p) && canExtend data (p*3) (w+p) n)

def natCase (d r : ℕ) : Bool :=
  canExtend (prepare (coeffNat d r)) 1 0 (2*(d+r)+6)

def natRow (d : ℕ) : Bool :=
  (List.range (17-d)).all fun j => !natCase d (7+j)

end Erdos406Runs.Intervals.Long.Gap
