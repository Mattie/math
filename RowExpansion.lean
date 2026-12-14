module

public import Shift
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

namespace Multiplicity
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] {n : ℕ}

def rows (F : Fin n → PowerSeries R) (J : Fin n → ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => coeff (J i) (F j)

def rd (F : Fin n → PowerSeries R) (J : Fin n → ℕ) := (rows F J).det

theorem rd_mul (F : Fin n → PowerSeries R) (G : PowerSeries R) (J : Fin n → ℕ) :
    rd (fun j => G * F j) J =
      ∑ q ∈ Fintype.piFinset (fun i => Finset.antidiagonal (J i)),
        (∏ i, coeff (q i).1 G) * rd F (fun i => (q i).2) := by
  let φ := (Matrix.detRowAlternating (n := Fin n) (R := R)).toMultilinearMap
  let u := fun (_ : Fin n) (x : ℕ × ℕ) (j : Fin n) => coeff x.1 G * coeff x.2 (F j)
  have e : rows (fun j => G * F j) J =
      Matrix.of (fun i => ∑ x ∈ Finset.antidiagonal (J i), u i x) := by
    ext i j
    simp [rows, Finset.sum_apply, u, coeff_mul]
  rw [rd, e]
  change φ (fun i => ∑ x ∈ Finset.antidiagonal (J i), u i x) = _
  rw [φ.map_sum_finset (α := fun _ => ℕ × ℕ) u]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact Matrix.det_mul_column (fun i => coeff (q i).1 G) (rows F (fun i => (q i).2))

theorem rd_repeat (F : Fin n → PowerSeries R) (J : Fin n → ℕ)
    (h : ¬ Function.Injective J) : rd F J = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,hij,hne⟩ := h
  apply Matrix.det_zero_of_row_eq hne
  funext k
  simp [rows, hij]

private theorem regressive {J : Fin n → ℕ} (hle : ∀ i, J i ≤ i.val)
    (hi : Function.Injective J) (i : Fin n) : J i = i.val := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_contra hne
    have hlt := lt_of_le_of_ne (hle i) hne
    let j : Fin n := ⟨J i, hlt.trans i.isLt⟩
    have hji : j < i := hlt
    exact hji.ne (hi (ih j hji))

/-- Multiplication by a unit of constant coefficient one preserves the initial minor. -/
theorem rd_unit (F : Fin n → PowerSeries R) (G : PowerSeries R) (hG : coeff 0 G = 1) :
    rd (fun j => G * F j) Fin.val = rd F Fin.val := by
  rw [rd_mul, Finset.sum_eq_single (fun i : Fin n => (0,i.val))]
  · simp [hG]
  · intro q hq hne
    have hsum (i : Fin n) : (q i).1 + (q i).2 = i.val :=
      Finset.mem_antidiagonal.mp (Fintype.mem_piFinset.mp hq i)
    have hn : ¬ Function.Injective (fun i => (q i).2) := by
      intro hi
      have he := regressive (J := fun i => (q i).2) (fun i => by have := hsum i; omega) hi
      apply hne
      funext i
      exact Prod.ext (by have := he i; have := hsum i; simp only at *; omega) (he i)
    rw [rd_repeat F _ hn, mul_zero]
  · intro h
    exact (h (Fintype.mem_piFinset.mpr fun i => Finset.mem_antidiagonal.mpr (zero_add _))).elim

end
end Multiplicity
