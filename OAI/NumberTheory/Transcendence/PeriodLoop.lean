module
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Algebra.Group.TransferInstance

@[expose] public section
noncomputable section

abbrev PeriodLoop (X : Type*) [TopologicalSpace X] (x : X) :=
  Path.Homotopic.Quotient x x

namespace PeriodLoop
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X}
def equiv (x : X) : PeriodLoop X x ≃ FundamentalGroup X x where
  toFun := FundamentalGroup.fromPath
  invFun := FundamentalGroup.toPath
  left_inv _ := rfl
  right_inv _ := rfl

instance (x : X) : Group (PeriodLoop X x) := (equiv x).group

theorem one_def : (1 : PeriodLoop X x) = .refl x := rfl
theorem mul_def {p q : PeriodLoop X x} : p * q = q.trans p := rfl
theorem inv_def {p : PeriodLoop X x} : p⁻¹ = p.symm := rfl

def map (f : C(X, Y)) (x : X) : PeriodLoop X x →* PeriodLoop Y (f x) where
  toFun p := (equiv (f x)).symm (FundamentalGroup.map f x (equiv x p))
  map_one' := by exact congrArg (equiv (f x)).symm (map_one (FundamentalGroup.map f x))
  map_mul' p q := congrArg (equiv (f x)).symm (map_mul (FundamentalGroup.map f x) (equiv x p) (equiv x q))
end PeriodLoop
