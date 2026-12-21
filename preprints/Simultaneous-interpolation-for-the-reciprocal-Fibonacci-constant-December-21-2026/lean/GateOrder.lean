module

public import GateVanishing
public import GateRange

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass
namespace FibFrame.Gates
open Packed

def gateCondition (A : O[X] × O[X]) (b : Cell) : Prop :=
  poly b.1 b.2 ∣ A.1 * (integralColumn b.1 b.2).1 + A.2 * (integralColumn b.1 b.2).2

theorem field_condition_iff (m : Mode) (r : ℕ) (A : O[X] × O[X]) :
    (G m r ∣ Thin.contract (Prod.map inclPoly inclPoly A)
      (column m r).1 (column m r).2) ↔ gateCondition A (m,r) := by
  rw [column_eq,gateCondition]
  simp only [Thin.contract,Prod.map_fst,Prod.map_snd,← map_mul,← map_add]
  exact Polynomial.map_dvd_map goldenOrderIncl incl_injective (monic m r)

theorem order_vanish {m : Mode} {r : ℕ} {A : O[X] × O[X]}
    (hr : allowed m r)
    (hA : poly m r ∣ A.1 * (integralColumn m r).1 + A.2 * (integralColumn m r).2)
    (z : O[X] × O[X]) :
    poly m r ∣ A.1 * ((integralPath m r).act z).1 + A.2 * ((integralPath m r).act z).2 :=
  integral_vanish hr ((field_condition_iff m r A).mpr hA) z

end FibFrame.Gates
