module

public import GateRank
public import LeadUnits

@[expose] public section

/- At a rank-one modulus a single primitive column detects both columns.
The auxiliary row (-v₂,v₁) turns the second contraction into a determinant. -/
set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass
namespace FibFrame.Gates
open Packed

section
variable {K : Type*} [Field K]
def vanish (g : K[X]) (A : K[X] × K[X]) (M : Block K[X]) : Prop :=
  ∀ z, g ∣ Thin.contract A (M.act z).1 (M.act z).2

theorem vanish_of_column {g : K[X]} {M : Block K[X]} {j : ℕ}
    {A : K[X] × K[X]} (hd : g ∣ M.det)
    (hp : PrimitiveMod g (chooseColumn M j).1 (chooseColumn M j).2)
    (ha : g ∣ Thin.contract A (chooseColumn M j).1 (chooseColumn M j).2) : vanish g A M := by
  intro z
  let B := (-(M.act z).2, (M.act z).1)
  have hb : g ∣ Thin.contract B (chooseColumn M j).1 (chooseColumn M j).2 := by
    convert hd.mul_right ((j:K[X])*z.1-z.2) using 1
    simp only [Thin.contract,B,chooseColumn,Block.act,Block.det]
    ring
  have hh := dvd_rowDet_of_primitive hp ha hb
  convert hh using 1
  simp only [rowDet,B,Thin.contract]
  ring

theorem vanish_choice {g : K[X]} {M : Block K[X]}
    {A : K[X] × K[X]} (h : vanish g A M) (j : ℕ) :
    g ∣ Thin.contract A (chooseColumn M j).1 (chooseColumn M j).2 := by
  simpa only [chooseColumn,Block.act,mul_one,mul_comm _ (j:K[X])] using h (1,j)

end

theorem path_vanish {m : Mode} {r : ℕ} {A : GoldenField[X] × GoldenField[X]}
    (hr : allowed m r) (hA : G m r ∣ Thin.contract A (column m r).1 (column m r).2) :
    vanish (G m r) A (path m r) :=
  vanish_of_column (j := pick m r) (path_det hr) (primitive_column hr) hA

theorem integral_vanish {m : Mode} {r : ℕ} {A : O[X] × O[X]}
    (hr : allowed m r) (hA : G m r ∣ Thin.contract (Prod.map inclPoly inclPoly A)
      (column m r).1 (column m r).2) (z : O[X] × O[X]) :
    poly m r ∣ A.1 * ((integralPath m r).act z).1 + A.2 * ((integralPath m r).act z).2 := by
  have h := path_vanish hr hA (Prod.map inclPoly inclPoly z)
  change G m r ∣ Thin.contract _ (((integralPath m r).map inclPoly).act _).1
    (((integralPath m r).map inclPoly).act _).2 at h
  rw [← Block.map_act] at h
  apply (Polynomial.map_dvd_map goldenOrderIncl incl_injective (monic m r)).mp
  change G m r ∣ inclPoly _
  rw [map_add,map_mul,map_mul]
  exact h

end FibFrame.Gates
