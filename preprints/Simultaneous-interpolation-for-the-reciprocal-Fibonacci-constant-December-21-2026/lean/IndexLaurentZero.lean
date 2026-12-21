module

public import IndexLaurentSteps
public import IndexWalkCompose

@[expose] public section

noncomputable section
namespace FibFrame
open LaurentPolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

def indexZeroBlock : Block S := ⟨0, 0, 0, 0⟩

theorem indexBlock_mul_zero (M : Block S) : M.mul indexZeroBlock = indexZeroBlock := by
  cases M
  simp [Block.mul,indexZeroBlock]

theorem indexBlock_zero_mul (M : Block S) : indexZeroBlock.mul M = indexZeroBlock := by
  cases M
  simp [Block.mul,indexZeroBlock]

/-- Path vanishing in any residue algebra. The normalization of the
height steps only multiplies by integral Laurent entries. -/
theorem indexCrossingLaurent_zero
    (f : R →+* S) (α β δ : Rˣ) (x : Sˣ) (r i j : ℕ)
    (ha : indexFibUnit (α.map f) (β.map f) (δ.map f) x 6 (i : ℤ) = 0)
    (hl : indexFibUnit (α.map f) (β.map f) (δ.map f) x 8 (j : ℤ) = 0) :
    (indexCrossingLaurent α β δ r i j).map (eval₂ f x) = indexZeroBlock := by
  have h := indexStepALaurent_zero f α β δ x ((i : ℤ)-1) 0
    (-((i : ℤ)-1)+(j : ℤ)-2)
  have hs := h (by simpa using ha)
    (by convert hl using 2; ring)
  have hp : ((indexStepALaurent α β δ ((i : ℤ)-1) 0
      (-((i : ℤ)-1)+(j : ℤ)-2)).map (eval₂ f x)) = indexZeroBlock := by
    apply indexBlock_mat_injective
    have hz : (indexZeroBlock (S := S)).mat = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    exact hs.trans hz.symm
  simp only [indexCrossingLaurent, Block.map_mul, hp, indexBlock_zero_mul, indexBlock_mul_zero]

end FibFrame
