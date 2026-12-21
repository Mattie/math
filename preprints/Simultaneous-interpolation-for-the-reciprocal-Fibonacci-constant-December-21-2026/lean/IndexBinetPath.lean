module

public import Block
public import IndexPath
public import Mathlib.Algebra.Polynomial.Laurent

@[expose] public section

noncomputable section
namespace FibFrame

open LaurentPolynomial
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Laurent Binet values with signed offsets; all coefficient denominators
are carried by the specified unit δ. -/
def indexFibLaurent (α β δ : Rˣ) (i j : ℤ) : R[T;T⁻¹] :=
  C (↑(δ⁻¹) : R) * (C (↑(α ^ j) : R) * T i - C (↑(β ^ j) : R) * T (-i))

def indexLucLaurent (α β : Rˣ) (i j : ℤ) : R[T;T⁻¹] :=
  C (↑(α ^ j) : R) * T i + C (↑(β ^ j) : R) * T (-i)

def indexFibUnit (α β δ x : Rˣ) (i j : ℤ) : R :=
  ↑(δ⁻¹) * ((↑(α ^ j) : R) * ↑(x ^ i) - ↑(β ^ j) * ↑(x ^ (-i)))

theorem indexFibLaurent_eval (f : R →+* S) (α β δ : Rˣ) (x : Sˣ) (i j : ℤ) :
    eval₂ f x (indexFibLaurent α β δ i j) =
      indexFibUnit (α.map f) (β.map f) (δ.map f) x i j := by
  simp only [indexFibLaurent, indexFibUnit, map_mul, map_sub, eval₂_C, eval₂_T,
    ← map_zpow, Units.coe_map, Units.coe_map_inv]
  rfl

theorem indexFibUnit_add_zero (α β δ x : Rˣ) (i j k l : ℤ)
    (h : indexFibUnit α β δ x i j = 0) (h' : indexFibUnit α β δ x k l = 0) :
    indexFibUnit α β δ x (i+k) (j+l) = 0 := by
  unfold indexFibUnit at *
  have hz (y : R) (hy : (↑(δ⁻¹) : R) * y = 0) : y = 0 := by
    have H := congrArg (fun z : R => (δ : R) * z) hy
    simpa only [← mul_assoc, Units.mul_inv, one_mul, mul_zero] using H
  have hh := sub_eq_zero.mp (hz _ h)
  have hh' := sub_eq_zero.mp (hz _ h')
  rw [neg_add, zpow_add, zpow_add, zpow_add, zpow_add]
  simp only [Units.val_mul]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (↑(β ^ j) : R), hh, hh', sub_self, mul_zero]

/-- The ordinary a-edge at affine slope indices. Its two selected zero
factors force the added Binet factor to vanish as well. -/
def indexStepALaurent (α β δ : Rˣ) (a h t : ℤ) : Block R[T;T⁻¹] :=
  let l := a+2*h+t
  let s : R[T;T⁻¹] := C (↑((-1 : Rˣ) ^ (a+h)) : R)
  let s' : R[T;T⁻¹] := C (↑((-1 : Rˣ) ^ (l+h)) : R)
  let f := indexFibLaurent α β δ
  ⟨-s*f 7 (a+t+1)*f 8 (l+2), f 14 (a+l+2)*f 8 (l+2),
    -s*f 7 (a+t+1)*f 14 (a+l+3),
    f 14 (a+l+3)*f 14 (a+l+2)+s'*f 7 (a+2*h+1)*f 6 (a+1)⟩

theorem indexStepALaurent_zero (f : R →+* S) (α β δ : Rˣ) (x : Sˣ) (a h t : ℤ)
    (ha : indexFibUnit (α.map f) (β.map f) (δ.map f) x 6 (a+1) = 0)
    (hl : indexFibUnit (α.map f) (β.map f) (δ.map f) x 8 (a+2*h+t+2) = 0) :
    ((indexStepALaurent α β δ a h t).map (eval₂ f x)).mat = 0 := by
  have hs := indexFibUnit_add_zero _ _ _ _ _ _ _ _ ha hl
  rw [show (6 : ℤ)+8=14 by norm_num,
    show a+1+(a+2*h+t+2)=a+(a+2*h+t)+3 by omega] at hs
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [indexStepALaurent, Block.map, Block.mat, indexFibLaurent_eval, ha, hl, hs]

end FibFrame
