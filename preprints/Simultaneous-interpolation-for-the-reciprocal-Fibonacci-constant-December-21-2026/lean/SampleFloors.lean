module

public import MassCore

@[expose] public section

namespace FibonacciSample
open FibonacciMass

def sideFloor (r : Row) (k : ℕ) (farAbove : Bool) : ℤ :=
  (k*(r.layer:ℤ))/(r.mode.slope:ℤ) -
    if !farAbove && decide (r.mode.slope ∣ k*r.layer) then 1 else 0

def carry (r : Row) (farAbove : Bool) : ℤ :=
  2*sideFloor r 7 farAbove-sideFloor r 6 farAbove-sideFloor r 8 farAbove

theorem carry_table {r : Row} (hr : r.mode.layerOK r.layer) :
    (carry r false, carry r true) =
      (match r.mode with
      | .eightPos => if r.layer = 1 then (0,-1) else (1,0)
      | .sixPos | .sixOther => (1,0)
      | .eightNeg | .sixNeg => (0,-1)
      | .onePos | .oneNeg => (0,0)
      | .twoPos => (1,-1)) := by
  have hL := hr.1
  cases hm : r.mode <;> simp only [hm, Mode.layerOK] at hr <;>
    simp only [carry,sideFloor,hm,Mode.slope,Bool.not_false,Bool.not_true,Bool.true_and,
      Bool.false_and, Bool.false_eq_true, ite_false, decide_eq_true_eq]
  all_goals
    rcases hr with ⟨hp,_,hc⟩
    push_cast
    try simp only [Prod.mk.injEq]
    split_ifs <;> (try simp only [Prod.mk.injEq]) <;> omega

def paidSide (r : Row) (above : Bool) : Prop :=
  0 < sideFloor r 8 above ∧ carry r above ≤ 0

theorem paid_table {r : Row} (hr : r.mode.layerOK r.layer) :
    (paidSide r false ↔ r.mode = .onePos ∨ r.mode = .oneNeg ∨
       r.mode = .eightNeg ∨ r.mode = .sixNeg) ∧ paidSide r true := by
  have hb := congrArg Prod.fst (carry_table hr)
  have ha := congrArg Prod.snd (carry_table hr)
  have hlo : 0 < r.layer := hr.1
  cases hm : r.mode <;> simp only [hm,Mode.layerOK] at hr
  all_goals
    simp only [hm] at hb ha
    simp [paidSide,sideFloor,hm,Mode.slope,hb,ha]
    try split_ifs at *
    all_goals omega

end FibonacciSample
