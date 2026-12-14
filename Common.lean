module

public import Residue

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n : ℕ} [Fact p.Prime]

theorem lead_const_mul {R : Type*} [CommRing R] (F : Fin n → PowerSeries R) (c : R) :
    lead (fun i => PowerSeries.C c * F i) = c^n * lead F := by
  have he : rows (fun i => PowerSeries.C c * F i) Fin.val =
      Matrix.of (fun i j => c * rows F Fin.val i j) := by
    ext i j
    simp [rows,PowerSeries.coeff_C_mul]
  rw [lead,rd,he,Matrix.det_mul_column (fun _ => c) (rows F Fin.val),
    Finset.prod_const,Finset.card_univ,Fintype.card_fin, lead,rd,mul_left_comm]

theorem init_common (f : Fin n → (PadicComplex p)[X]) {g : (PadicComplex p)[X]} (hg : g ≠ 0) :
    initial (fun j => g * f j) = g^n * initial f := by
  have he := lead_jet g (fun j => g*f j)
  simp only [jet_mul,jet_self,mul_assoc] at he
  rw [lead_const_mul,lead_unit _ _ (unitJet_zero g),lead_jet,mul_left_comm] at he
  exact mul_left_cancel₀ (pow_ne_zero (tri n) hg) he.symm

theorem init_X (f : Fin n → (PadicComplex p)[X]) (a : ℕ) :
    gn 1 (initial (fun j => X^a * f j)) = gn 1 (initial f) := by
  rw [init_common f (pow_ne_zero _ X_ne_zero),gn_mul one_pos,gn_pow one_pos,
    gn_pow one_pos,gn_X,one_pow,one_pow,one_mul]

theorem init_X_mul (f : Fin n → (PadicComplex p)[X]) :
    gn 1 (initial (fun j => X * f j)) = gn 1 (initial f) := by
  simpa using init_X f 1

noncomputable def bracket (g f : (PadicComplex p)[X]) := X*pairW g f

noncomputable def twist (g f : (PadicComplex p)[X]) (H : ℕ) :=
  bracket g f + C (H:PadicComplex p) * (g*f)

theorem bracket_shift (g f : (PadicComplex p)[X]) (H : ℕ) :
    bracket g (X^H*f) = X^H * twist g f H := by
  unfold twist bracket pairW
  rw [derivative_mul,derivative_X_pow]
  cases H with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel,pow_succ]
    simp only [Nat.cast_succ,map_add,map_one,map_natCast]
    ring
end Multiplicity
