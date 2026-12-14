module

public import Located

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n t j : ℕ} [Fact p.Prime] {g : Fin n → (PadicComplex p)[X]}
  {f : (PadicComplex p)[X]} {J : Fin n → ℕ}

def Pivot (g : Fin n → (PadicComplex p)[X]) (J : Fin n → ℕ) : Prop :=
  Matrix.of (fun i k => (g k).coeff (J i)) = 1

theorem Pivot.det (h : Pivot g J) : minor g J = 1 := by
  rw [minor,show Matrix.of (fun i k => (g k).coeff (J i)) = 1 from h,Matrix.det_one]

theorem Pivot.exchange (h : Pivot g J) (i : Fin n) (j : ℕ) :
    minor g (Function.update J i j) = (g i).coeff j := by
  let a := fun k => (g k).coeff j
  have he : Matrix.of (fun l k => (g k).coeff (Function.update J i j l)) =
      (1 : Matrix (Fin n) (Fin n) (PadicComplex p)).updateRow i
        (∑ t, a t • (1 : Matrix (Fin n) (Fin n) (PadicComplex p)) t) := by
    ext l k
    by_cases hl : l = i
    · subst l; simp [Finset.sum_apply,Matrix.one_apply,a]
    have e : (g k).coeff (J l) = (1 : Matrix (Fin n) (Fin n) (PadicComplex p)) l k :=
      congrArg (fun M : Matrix (Fin n) (Fin n) (PadicComplex p) => M l k) h
    simp [hl,e]
  rw [minor,he,Matrix.det_updateRow_sum,Matrix.det_one,smul_eq_mul,mul_one]

theorem pivot_augment (g : Fin n → (PadicComplex p)[X]) (f : (PadicComplex p)[X])
    (ht : ∀ i, (g i).coeff t = 0) (hf : f.coeff t = 1) (J : Fin n → ℕ) :
    minor (appendCol g f) (appendCol J t) = minor g J := by
  rw [← coeff_residual,residual_split,coeff_add,finsetSum_coeff,coeff_C_mul,hf,mul_one]
  simp [coeff_C_mul,ht]

theorem sum_update_lower (J : Fin n → ℕ) (i : Fin n) (j : ℕ) :
    j ≤ ∑ a, Function.update J i j a := by
  simpa using Finset.single_le_sum (f := Function.update J i j) (fun a _ => Nat.zero_le _)
    (Finset.mem_univ i)

theorem sum_aug (J : Fin n → ℕ) (j : ℕ) :
    (∑ i, appendCol J j i) = (∑ i, J i)+j := by
  rw [Fin.sum_univ_castSucc];simp
end Multiplicity
