module

public import PolyWr

@[expose] public section

namespace Multiplicity
open Polynomial

variable {p n : ℕ} [Fact p.Prime]

theorem lead_jet (g : (PadicComplex p)[X]) (f : Fin n → (PadicComplex p)[X]) :
    lead (fun j => jet g (f j)) = g^tri n * initial f := by
  let A := Matrix.of fun (i j : Fin n) => hasseDeriv i.val (f j)
  have e : rows (fun j => jet g (f j)) Fin.val =
      Matrix.of fun i j => g ^ i.val * A i j := by
    ext i j
    simp [rows, jet_coeff, A]
  rw [lead, rd, e, Matrix.det_mul_column (fun i : Fin n => g ^ i.val) A,
    Finset.prod_pow_eq_pow_sum, initial, mul_left_comm]
  rfl

theorem init_step (f : Fin (n+1) → (PadicComplex p)[X]) (hg : f 0 ≠ 0) :
    (f 0)^n * initial f = f 0 * initial (fun i : Fin n => pairW (f 0) (f i.succ)) := by
  let g := f 0
  let G := unitJet g
  let I := PowerSeries.invOfUnit G 1
  let q := fun j => quotientJet g (f j)
  let w := fun j : Fin n => pairW g (f j.succ)
  have h0 : PowerSeries.coeff 0 I = 1 := by simp [I, PowerSeries.coeff_invOfUnit]
  have hq : tailDer q = fun j => I * (I * jet g (w j)) := by
    funext j
    exact quotient_derived hg _
  have hq0 : q 0 = PowerSeries.C g := quotient_self g
  have he := lead_jet g f
  rw [show (fun j => jet g (f j)) = (fun j => G * q j) from funext fun j => jet_factor g _,
    lead_unit _ _ (unitJet_zero g),lead_const_col hq0,hq,lead_unit _ _ h0,
    lead_unit _ _ h0,lead_jet,tri_succ,pow_add, mul_assoc, mul_left_comm g] at he
  exact mul_left_cancel₀ (pow_ne_zero (tri n) hg) he.symm

theorem init_pair (f : Fin (n+2) → (PadicComplex p)[X]) (hg : f 0 ≠ 0) :
    initial (fun i : Fin (n+1) => pairW (f 0) (f i.succ)) = (f 0)^n * initial f := by
  have h := init_step f hg
  rw [pow_succ',mul_assoc] at h
  exact mul_left_cancel₀ hg h.symm
#print axioms init_pair
end Multiplicity
