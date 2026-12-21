module

public import WithinCost
public import FiberDet

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass Finset
open scoped goldenRatio
namespace FibFrame.Gates
open Packed
open FibonacciSpacing FibonacciPrimary
variable {n J N k : ℕ}

def side : Source k → Bool := Sum.elim (fun _ => false) (fun _ => true)
def exponent : Source k → ℕ := Sum.elim Fin.val Fin.val
theorem exponent_lt (q : Source k) : exponent q < k := by cases q <;> exact Fin.isLt _
theorem source_ext (p q : Source k) (hs : side p = side q) (hd : exponent p = exponent q) :
    p = q := by
  cases p <;> cases q <;> first | contradiction | exact congrArg _ (Fin.ext hd)

def reflectedSource (N : ℕ) : Source (N+1) ≃ Source (N+1) :=
  Equiv.sumCongr Fin.revPerm Fin.revPerm

theorem reflected_side (q : Source (N+1)) : side (reflectedSource N q) = side q := by
  cases q <;> rfl

theorem reflected_exponent (q : Source (N+1)) :
    exponent (reflectedSource N q) = N - exponent q := by
  cases q <;> simp [exponent,reflectedSource,Fin.revPerm,Fin.val_rev]

def component {R : Type*} (s : Bool) (z : R × R) : R := if s then z.2 else z.1
def basisInput (q : Source k) : GoldenField[X] × GoldenField[X] :=
  if side q then (0, X ^ exponent q) else (X ^ exponent q,0)

theorem input_basis (q : Source k) :
    input (Pi.single q (1:GoldenField)) = basisInput q := by
  change ((∑ i : Fin k, monomial i.val ((Pi.single q 1 : Source k → GoldenField) (.inl i))),
    (∑ i : Fin k, monomial i.val ((Pi.single q 1 : Source k → GoldenField) (.inr i)))) = _
  cases q with
  | inl i =>
    rw [sum_eq_single i]
    · simp [basisInput,side,exponent,monomial_one_right_eq_X_pow]
    · intro j _ hj
      simp [hj]
    · simp
  | inr i =>
    have h : (∑ j : Fin k, monomial j.val ((Pi.single (.inr i) 1 : Source k → GoldenField)
        (.inr j))) = X^i.val := by
      rw [sum_eq_single i]
      · simp [monomial_one_right_eq_X_pow]
      · intro j _ hj
        simp [hj]
      · simp
    rw [h]
    simp [basisInput,side,exponent]

theorem reflect_basis (q : Source (N+1)) :
    flipPair N (basisInput q) = basisInput (reflectedSource N q) := by
  have h := Nat.le_of_lt_succ (exponent_lt q)
  simp only [flipPair,basisInput,reflected_side,reflected_exponent]
  split <;> simp [reflect_monomial,revAt_le h]

def jetValue (w : PowerSeries GoldenField) (t : ℕ) (s : Bool) (j : ℕ) : GoldenField :=
  if s then (if j ≤ t then PowerSeries.coeff (t-j) w else 0) else if t = j then 1 else 0

theorem basis_coeff (q : Source k) (w : PowerSeries GoldenField) (i : Fin J) :
    ((basisInput q).1 + (basisInput q).2 * w.trunc J).coeff i.val =
      jetValue w i.val (side q) (exponent q) := by
  have hi : i.val - exponent q < J := lt_of_le_of_lt (Nat.sub_le ..) i.isLt
  unfold basisInput jetValue
  split <;> simp [coeff_X_pow_mul',coeff_X_pow,PowerSeries.coeff_trunc,hi]

theorem basis_zero (n : ℕ) (u v : ℤ) (q : Source (N+1)) (i : Fin J) :
    fieldMatrix n J u v (N+1) (.inr (.inl i)) q =
      jetValue minusJet i.val (side q) (exponent q) := by
  simpa only [Matrix.mulVec_single_one,Matrix.col_apply,input_basis,basis_coeff]
    using coordinate_zero (n:=n) u v (Pi.single q 1) i

theorem basis_infty (n : ℕ) (u v : ℤ) (q : Source (N+1)) (i : Fin J) :
    fieldMatrix n J u v (N+1) (.inr (.inr i)) q =
      jetValue plusJet i.val (side q) (N-exponent q) := by
  simpa only [Matrix.mulVec_single_one,Matrix.col_apply,input_basis,Nat.add_sub_cancel,
    reflect_basis,basis_coeff,reflected_side,reflected_exponent]
    using coordinate_infty (n:=n) u v (Pi.single q 1) i

theorem basis_sample (J : ℕ) (u v : ℤ) (q : Source (N+1)) (a : Fin (gridCount n)) :
    let i := gridStart n+a.val
    fieldMatrix n J u v (N+1) (.inl (.inr a)) q =
      (goldenX i)^exponent q * component (side q) (testZ i u v) := by
  have he := coordinate_sample (n:=n) (J:=J) u v (Pi.single q 1) a
  simp only [Matrix.mulVec_single_one,Matrix.col_apply,input_basis,basisInput,component] at he ⊢
  split at he <;> simp_all

theorem basis_gate (J : ℕ) (u v : ℤ) (q : Source (N+1)) (b : (cells n : Type)) (i : Fiber b.val) :
    fieldMatrix n J u v (N+1) (.inl (.inl ⟨b,i⟩)) q =
      (X^exponent q * component (side q) (column b.val.1 b.val.2) %ₘ G b.val.1 b.val.2).coeff i.val := by
  have he := coordinate_gate (n:=n) (J:=J) u v (Pi.single q 1) b i
  simp only [Matrix.mulVec_single_one,Matrix.col_apply,input_basis,basisInput,component,Thin.contract] at he ⊢
  split at he <;> simp_all

end FibFrame.Gates
