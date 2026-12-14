module

public import RowExpansion

@[expose] public section

namespace Multiplicity
open PowerSeries
noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ}

def lead (F : Fin n → PowerSeries R) : R :=
  (∏ i : Fin n, (i.val.factorial : R)) * rd F Fin.val

def tailDer (F : Fin (n+1) → PowerSeries R) (i : Fin n) := derivative (F i.succ)

theorem lead_unit (F : Fin n → PowerSeries R) (G : PowerSeries R) (hG : coeff 0 G = 1) :
    lead (fun i => G * F i) = lead F := by rw [lead, rd_unit F G hG]; rfl

theorem rd_const_col {F : Fin (n+1) → PowerSeries R} {g : R} (hF : F 0 = C g)
    (J : Fin (n+1) → ℕ) (t : Fin (n+1)) (ht : J t = 0)
    (L : Fin n → ℕ) (hL : ∀ i, J (t.succAbove i) = L i + 1) :
    (∏ i, ((L i + 1 : ℕ) : R)) * rd F J =
      (-1:R)^t.val * g * rd (tailDer F) L := by
  have hcol : rd F J = (-1:R)^t.val * g *
      ((rows F J).submatrix t.succAbove Fin.succ).det := by
    rw [rd, Matrix.det_succ_column_zero, Finset.sum_eq_single t]
    · simp [rows, hF, ht]
    · intro i _ hi
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
      simp [rows, hF, hL]
    · simp
  have hd : rd (tailDer F) L = (∏ i, ((L i + 1 : ℕ) : R)) *
      ((rows F J).submatrix t.succAbove Fin.succ).det := by
    rw [rd, ← Matrix.det_mul_column]
    congr 1
    ext i j
    simp [rows, tailDer, coeff_derivative, hL, mul_comm]
  rw [hcol, hd, mul_left_comm]

theorem lead_const_col {F : Fin (n+1) → PowerSeries R} {g : R} (hF : F 0 = C g) :
    lead F = g * lead (tailDer F) := by
  have eq := rd_const_col hF Fin.val 0 rfl Fin.val (fun i => by simp)
  simp only [Fin.val_zero, pow_zero, one_mul] at eq
  unfold lead
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
    Fin.val_succ, Nat.factorial_succ, Nat.cast_mul, Finset.prod_mul_distrib]
  rw [mul_comm (∏ i : Fin n, ((i.val+1 : ℕ) : R)), mul_assoc, eq, mul_left_comm]

end
end Multiplicity
