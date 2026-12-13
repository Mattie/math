module

public import LambertGap.RationalLocal

@[expose] public section

/-! Coefficient-field transport of the rational Lambert determinant. -/

namespace LambertGap.RootLocal

noncomputable section

variable {K L : Type*} [Field K] [Field L]

open scoped nonZeroDivisors in
theorem mapPolynomial_nonZeroDivisors (f : K →+* L) :
    (Polynomial K)⁰ ≤ (RatFunc L)⁰.comap
      ((algebraMap (Polynomial L) (RatFunc L)).comp (Polynomial.mapRingHom f)) := by
  intro P hP
  change _ ∈ (RatFunc L)⁰
  rw [mem_nonZeroDivisors_iff_ne_zero] at hP ⊢
  apply RatFunc.algebraMap_ne_zero
  simpa using (Polynomial.map_injective f f.injective).ne hP

/-- Extend a field homomorphism to rational functions by mapping coefficients. -/
def mapRatFunc (f : K →+* L) : RatFunc K →+* RatFunc L :=
  RatFunc.liftRingHom
    ((algebraMap (Polynomial L) (RatFunc L)).comp (Polynomial.mapRingHom f))
    (mapPolynomial_nonZeroDivisors f)

@[simp] theorem mapRatFunc_algebraMap (f : K →+* L) (P : Polynomial K) :
    mapRatFunc f (algebraMap (Polynomial K) (RatFunc K) P) =
      algebraMap (Polynomial L) (RatFunc L) (P.map f) := by
  exact RatFunc.liftRingHom_algebraMap _ _ _

@[simp] theorem mapRatFunc_X (f : K →+* L) :
    mapRatFunc f RatFunc.X = RatFunc.X := by
  simp [mapRatFunc]

@[simp] theorem mapRatFunc_C (f : K →+* L) (Y : K) :
    mapRatFunc f (RatFunc.C Y) = RatFunc.C (f Y) := by
  simp [mapRatFunc]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp] theorem mapRatFunc_determinant (f : K →+* L) (Y : K) (rows cols : ι → ℤ) :
    mapRatFunc f (rationalDeterminant Y rows cols) =
      rationalDeterminant (f Y) rows cols := by
  unfold rationalDeterminant
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change mapRatFunc f (borderedEntry RatFunc.X (RatFunc.C Y) (rows i) (cols j)) = _
  by_cases hi : rows i < 0 <;> by_cases hj : cols j < 0 <;>
    simp [borderedEntry, hi, hj, coreEntry, map_zpow₀, map_div₀]

end

end LambertGap.RootLocal
