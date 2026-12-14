module

public import Pivot

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n : ℕ} [Fact p.Prime]
noncomputable section

def mix (g : Fin n → (PadicComplex p)[X]) (M : Matrix (Fin n) (Fin n) (PadicComplex p)) :=
  fun j => lin g (fun i => M i j)

theorem mix_init (g : Fin n → (PadicComplex p)[X]) (M : Matrix (Fin n) (Fin n) (PadicComplex p)) :
    initial (mix g M) = C M.det * initial g := by
  let U := Matrix.of fun i j : Fin n => (derivative^[i.val]) (g j)
  have he : Matrix.of (fun i j : Fin n => (derivative^[i.val]) (mix g M j)) =
      U * M.map C := by
    ext i j : 1
    simp [U,mix,lin,iterate_derivative_sum,iterate_derivative_C_mul,Matrix.mul_apply]
    simp [mul_comm]
  rw [ordinary_init,ordinary_init,he,Matrix.det_mul,RingHom.map_det,mul_comm];rfl

theorem mix_coeff (g : Fin n → (PadicComplex p)[X]) (M : Matrix (Fin n) (Fin n) (PadicComplex p))
    (J : Fin n → ℕ) :
    Matrix.of (fun i j => (mix g M j).coeff (J i)) =
      Matrix.of (fun i j => (g j).coeff (J i)) * M := by
  ext i j
  simp [mix,lin,finsetSum_coeff,Matrix.mul_apply,mul_comm]

theorem mix_minor (g : Fin n → (PadicComplex p)[X]) (M : Matrix (Fin n) (Fin n) (PadicComplex p))
    (J : Fin n → ℕ) : minor (mix g M) J = minor g J * M.det := by
  rw [minor,mix_coeff,Matrix.det_mul];rfl

def extendLow {K : Type*} [Field K] (M : Matrix (Fin n) (Fin n) K) (c : Fin n → K) (d : K) :
    Matrix (Fin (n+1)) (Fin (n+1)) K :=
  Matrix.of fun i => appendCol (fun j => appendCol (fun k => M k j) (c j) i)
    (appendCol (fun _ => 0) d i)

theorem extend_det {K : Type*} [Field K] (M : Matrix (Fin n) (Fin n) K)
    (c : Fin n → K) (d : K) : (extendLow M c d).det = d * M.det := by
  let a := Fin.last n
  have he : (extendLow M c d).submatrix a.succAbove a.succAbove = M := by
    ext i j
    simp [a,extendLow]
  rw [Matrix.det_succ_column _ a,Finset.sum_eq_single a]
  · rw [he];simp [extendLow,a,← two_mul,pow_mul]
  · intro i _ hi
    cases i using Fin.lastCases with
    | last => exact (hi rfl).elim
    | cast i => simp [extendLow,a]
  simp

theorem extend_mix (g : Fin n → (PadicComplex p)[X]) (f : (PadicComplex p)[X])
    (M : Matrix (Fin n) (Fin n) (PadicComplex p)) (c : Fin n → PadicComplex p)
    (d : PadicComplex p) :
    mix (appendCol g f) (extendLow M c d) =
      appendCol (fun i => mix g M i + C (c i)*f) (C d*f) := by
  funext i
  cases i using Fin.lastCases <;> simp [mix,lin,Fin.sum_univ_castSucc,extendLow]
end
end Multiplicity
