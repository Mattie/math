module

public import Spacing

@[expose] public section

namespace FibonacciMass
open FibonacciSpacing.Numeric

def rho : ℚ := 3/9.86960440109
def scale : ℚ := 10^30
def theta : ℚ := 9999999999/10000000000

inductive Mode
  | eightPos | sixPos | eightNeg | sixNeg | onePos | oneNeg | twoPos | sixOther
  deriving DecidableEq, BEq

def Mode.slope : Mode → ℕ
  | .eightPos | .eightNeg => 8
  | .sixPos | .sixNeg | .sixOther => 6
  | .onePos | .oneNeg => 1
  | .twoPos => 2

def Mode.positive : Mode → Bool
  | .eightNeg | .sixNeg | .oneNeg => false
  | _ => true

def Mode.sign (m : Mode) : ℚ := if m.positive then 1 else -1

def Mode.cutoff : Mode → ℚ
  | .eightPos => a
  | .sixPos => b
  | .eightNeg => c
  | .sixNeg => e
  | .onePos => u
  | .oneNeg => v
  | .twoPos => z
  | .sixOther => i

def Mode.factor : Mode → ℚ
  | .twoPos => 6
  | _ => 1

def Mode.layerOK (m : Mode) (n : ℕ) : Prop :=
  0 < n ∧ n ≤ 12288 ∧ match m with
  | .eightPos => n = 1 ∨ n % 8 = 5 ∨ n % 8 = 7
  | .sixPos => n % 6 = 1
  | .eightNeg => n % 8 = 2
  | .sixNeg => n % 12 = 4
  | .onePos | .oneNeg => True
  | .twoPos => n % 2 = 1
  | .sixOther => n % 12 = 2

instance (m : Mode) (n : ℕ) : Decidable (m.layerOK n) := by
  cases m <;> unfold Mode.layerOK <;> infer_instance

structure Label where
  mode : Mode
  layer : ℕ

def Label.center (l : Label) : ℚ := l.layer / (l.mode.slope : ℚ)
def Label.gapAt (l : Label) (k : ℕ) : ℚ :=
  let x := k * l.mode.sign * l.center
  ((x.floor : ℚ) + 1 - x) / k
def Mode.guardedGrid (m : Mode) (k : ℕ) : Prop :=
  k = 6 ∨ (k = 7 ∧ m ≠ .twoPos) ∨ k = 8

def Label.gap (l : Label) : ℚ :=
  if l.mode = .twoPos then min (l.gapAt 6) (l.gapAt 8)
  else min (l.gapAt 6) (min (l.gapAt 7) (l.gapAt 8))

def Label.initial (l : Label) : ℚ :=
  min l.mode.cutoff (theta*f*l.gap/(l.center + max 0 l.mode.sign*l.gap))

structure Row extends Label where
  y : ℚ

def Label.row (l : Label) (prev : Option Label) : Row :=
  let y := l.initial
  let adjusted := match prev with
    | none => y
    | some p =>
      if p.mode.positive && !l.mode.positive && decide (p.center < l.center) then
        min y (max 0 ((theta*f*(l.center-p.center)-l.center*p.initial)/p.center))
      else y
  ⟨l, adjusted⟩

def Row.Y (r : Row) : ℚ := min r.mode.cutoff (r.y*g/f)
def Row.lo (r : Row) : ℚ := min (f/r.center) ((f-r.mode.sign*r.y)/r.center)
def Row.hi (r : Row) : ℚ := max (f/r.center) ((f-r.mode.sign*r.y)/r.center)
def Row.base (r : Row) : ℚ :=
  rho/(r.center^2*r.mode.factor)*r.y*(g+f-r.mode.sign*r.y)
def Row.bonus (r : Row) : ℚ :=
  rho/(r.center^2*r.mode.factor)*(r.Y-r.y)*(f+2*g-r.mode.sign*(2*r.y+r.Y))/3
def Row.credit (r : Row) : ℤ := (scale*r.base).floor + (scale*r.bonus).floor

def Row.Valid (r : Row) : Prop :=
  r.mode.layerOK r.layer ∧ 0 < r.y ∧ r.y ≤ r.Y ∧
  r.Y ≤ r.mode.cutoff ∧ r.mode.cutoff < f ∧ f*r.Y ≤ g*r.y ∧
  r.y < r.gap * min f (f-r.mode.sign*r.y) / r.center

instance (r : Row) : Decidable r.Valid := by unfold Row.Valid; infer_instance

def separated (a b : Row) : Prop :=
  b.hi < a.lo ∨ (b.hi = a.lo ∧ a.center = b.center ∧
    a.mode = .oneNeg ∧ b.mode = .onePos)

instance (a b : Row) : Decidable (separated a b) := by
  unfold separated
  infer_instance

def labelsAt (m : ℕ) : List Label :=
  ([⟨.oneNeg,m⟩, ⟨.onePos,m⟩, ⟨.eightPos,8*m+1⟩,
    ⟨.sixPos,6*m+1⟩, ⟨.eightNeg,8*m+2⟩, ⟨.sixOther,6*m+2⟩,
    ⟨.twoPos,2*m+1⟩, ⟨.eightPos,8*m+5⟩, ⟨.sixNeg,6*m+4⟩,
    ⟨.eightPos,8*m+7⟩] : List Label).filter
      (fun l => decide (l.mode.layerOK l.layer))

def rowsAfter : Option Label → List Label → List Row
  | _, [] => []
  | prev, l::ls =>
    let row := l.row prev
    if 0 < row.y then row::rowsAfter (some l) ls else rowsAfter (some l) ls

def cell (m : ℕ) : List Row :=
  let prev := if m = 0 then none else (labelsAt (m-1)).getLast?
  rowsAfter prev (labelsAt m)

def block (start n : ℕ) : List Row :=
  (List.range n).flatMap fun j => cell (start+j)

def before (start : ℕ) : Option Row :=
  if start = 0 then none else (cell (start-1)).getLast?

structure Totals where
  count : ℕ
  credit : ℤ
  deriving DecidableEq, BEq

def rowOK (prev : Option Row) (r : Row) : Bool :=
  decide r.Valid && match prev with
  | none => true
  | some a => decide (separated a r)

def scan : Option Row → List Row → Option Totals
  | _, [] => some ⟨0,0⟩
  | prev, r::rows =>
    if rowOK prev r then
      (scan (some r) rows).map fun s => ⟨s.count+1,s.credit+r.credit⟩
    else none

end FibonacciMass
