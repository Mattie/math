module

public import IndexBinetPath

@[expose] public section

noncomputable section
namespace FibFrame
open LaurentPolynomial

variable {R : Type*} [CommRing R]

def indexStepTLaurent (α β δ : Rˣ) (a h t : ℤ) : Block R[T;T⁻¹] :=
  let L := a+2*h+t
  let e := C (↑((-1 : Rˣ) ^ (a+h)) : R)
  let f := indexFibLaurent α β δ
  ⟨0, f 8 (L+2), -e*f 7 (a+t+1), f 14 (a+L+2)+e*f 1 (t+1)⟩

def indexStepFixedLALaurent (α β δ : Rˣ) (a h t : ℤ) : Block R[T;T⁻¹] :=
  let L := a+2*h+t
  let e := C (↑((-1 : Rˣ) ^ (a+h)) : R)
  let f := indexFibLaurent α β δ
  ⟨-e*f 1 t, f 8 (L+1), -e*f 7 (a+t+1), f 14 (a+L+2)⟩

def indexBackCoeffLaurent (α β δ : Rˣ) (a h t : ℤ) : R[T;T⁻¹] :=
  C (↑((-1 : Rˣ) ^ (a+h)) : R) * indexFibLaurent α β δ 7 (a+t+1)

def indexStepBackTLaurent (α β δ : Rˣ) (a h t : ℤ) : Block R[T;T⁻¹] :=
  let L := a+2*h+t
  let e := C (↑((-1 : Rˣ) ^ (a+h)) : R)
  let f := indexFibLaurent α β δ
  ⟨f 14 (a+L+2)+e*f 1 (t+1), -f 8 (L+2), indexBackCoeffLaurent α β δ a h t, 0⟩

def indexStepFixedLHLaurent (α β δ : Rˣ) (a h t : ℤ) : Block R[T;T⁻¹] :=
  let B := indexBackCoeffLaurent α β δ a h t
  let C' := indexBackCoeffLaurent α β δ a h (t+1)
  let d := C (↑((-1 : Rˣ) ^ h) : R) * indexLucLaurent α β 7 (a+2*h+1)
  let U := indexStepBackTLaurent α β δ a h t
  let V := indexStepBackTLaurent α β δ a h (t+1)
  let M := U.mul V
  ⟨B*C'+d*B*V.a-M.a, d*B*V.b-M.b, d*B*V.c-M.c, B*C'+d*B*V.d-M.d⟩

/-- Iterate a-type fixed-L moves starting at offsets (a,h,t). -/
def indexManyFixedLALaurent (α β δ : Rˣ) (a h t : ℤ) : ℕ → Block R[T;T⁻¹]
  | 0 => Block.eye
  | n+1 => (indexManyFixedLALaurent α β δ (a+1) h (t-1) n).mul
    (indexStepFixedLALaurent α β δ a h t)

/-- Iterate t-type moves with all frame offsets explicit. -/
def indexManyTLaurent (α β δ : Rˣ) (a h t : ℤ) : ℕ → Block R[T;T⁻¹]
  | 0 => Block.eye
  | n+1 => (indexStepTLaurent α β δ a h (t+n)).mul
    (indexManyTLaurent α β δ a h t n)

/-- The height steps are regular after clearing two slope-seven
denominators per step. -/
def indexManyFixedLHLaurent (α β δ : Rˣ) (a h t : ℤ) : ℕ → Block R[T;T⁻¹]
  | 0 => Block.eye
  | n+1 => (indexManyFixedLHLaurent α β δ a (h+1) (t-2) n).mul
    (indexStepFixedLHLaurent α β δ a h (t-2))

def indexHeightDenLaurent (α β δ : Rˣ) (a h t : ℤ) : ℕ → R[T;T⁻¹]
  | 0 => 1
  | n+1 => indexHeightDenLaurent α β δ a (h+1) (t-2) n *
    (indexBackCoeffLaurent α β δ a h (t-2) *
      indexBackCoeffLaurent α β δ a h (t-1))

/-- Complete alternate path as a product of integral Laurent matrices. -/
def indexCrossingLaurent (α β δ : Rˣ) (r i j : ℕ) : Block R[T;T⁻¹] :=
  let t₁ := -((i : ℤ)-1)
  let t₂ := t₁+(j : ℤ)-2
  let t₃ := t₂-(12*(r : ℤ)-(i : ℤ))
  let t₄ := t₃-2*(r : ℤ)
  let P₁ := indexManyFixedLALaurent α β δ 0 0 0 (i-1)
  let P₂ := indexManyTLaurent α β δ ((i : ℤ)-1) 0 t₁ (j-2)
  let P₃ := indexStepALaurent α β δ ((i : ℤ)-1) 0 t₂
  let P₄ := indexManyFixedLALaurent α β δ (i : ℤ) 0 t₂ (12*r-i)
  let P₅ := indexManyFixedLHLaurent α β δ (12*(r : ℤ)) 0 t₃ r
  let P₆ := indexManyTLaurent α β δ (12*(r : ℤ)) (r : ℤ) t₄ (16*r+1-j)
  (P₆.mul P₅).mul (P₄.mul ((P₃.mul P₂).mul P₁))


/-- Values at the kth shift, with the same sign convention as FibFrame.orbit. -/
def indexStrideValuesLaurent (α β δ : Rˣ) (k : ℕ) : Values R[T;T⁻¹] where
  fib i j := C ((-1 : R)^(i*k)) * indexFibLaurent α β δ i ((j : ℤ)+2*k*i)
  lucas i j := C ((-1 : R)^(i*k)) * indexLucLaurent α β i ((j : ℤ)+2*k*i)

def indexStrideManyLaurent (α β δ : Rˣ) : ℕ → Block R[T;T⁻¹]
  | 0 => Block.eye
  | r+1 => ((indexStrideValuesLaurent α β δ r).transfer).mul
      (indexStrideManyLaurent α β δ r)

def indexStrideDenLaurent (α β δ : Rˣ) : ℕ → R[T;T⁻¹]
  | 0 => 1
  | r+1 => indexStrideDenLaurent α β δ r *
      (indexStrideValuesLaurent α β δ r).denProd 12

def indexCrossingDenLaurent (α β δ : Rˣ) (r j : ℕ) : R[T;T⁻¹] :=
  indexHeightDenLaurent α β δ (12*(r : ℤ)) 0 ((j : ℤ)-1-12*(r : ℤ)) r
end FibFrame
