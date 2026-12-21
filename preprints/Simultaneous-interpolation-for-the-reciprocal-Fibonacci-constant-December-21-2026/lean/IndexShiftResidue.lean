module

public import IndexPrimitiveProduct

@[expose] public section

noncomputable section
open LaurentPolynomial Polynomial
namespace FibFrame

variable {R S : Type*} [CommRing R] [CommRing S]

def indexShift (α x : Rˣ) (k : ℕ) : Rˣ :=
  (-(α^2))^k * x

theorem indexShift_pow (α x : Rˣ) (k i : ℕ) :
    ((indexShift α x k)^i : Rˣ) = (-1 : Rˣ)^(i*k) * α^(2*k*i) * x^i := by
  rw [indexShift, mul_pow, neg_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  rw [Nat.mul_comm i k, Nat.mul_assoc]

theorem indexShift_inv (α β x : Rˣ) (h : α*β = (-1 : Rˣ)) (k : ℕ) :
    (indexShift α x k)⁻¹ = indexShift β x⁻¹ k := by
  have hs : (-(α^2)) * (-(β^2)) = 1 := by
    rw [neg_mul_neg, ← mul_pow, h]
    simp
  rw [indexShift, indexShift, mul_inv_rev, ← inv_pow,
    inv_eq_of_mul_eq_one_right hs, mul_comm]

theorem indexStrideValuesLaurent_residue (f : R →+* S) (α β δ : Rˣ) (x : Sˣ)
    (hab : (α.map f.toMonoidHom)*(β.map f.toMonoidHom) = (-1 : Sˣ)) (k : ℕ) :
    (indexStrideValuesLaurent α β δ k).map (LaurentPolynomial.eval₂ f x) =
      indexUnitValues (α.map f.toMonoidHom) (β.map f.toMonoidHom)
        (δ.map f.toMonoidHom) (indexShift (α.map f.toMonoidHom) x k) := by
  let A := α.map f.toMonoidHom
  let B := β.map f.toMonoidHom
  let D := δ.map f.toMonoidHom
  let y := indexShift A x k
  have hy (i : ℕ) : y^i = (-1 : Sˣ)^(i*k)*A^(2*k*i)*x^i := indexShift_pow A x k i
  have hy' (i : ℕ) : (y⁻¹)^i = (-1 : Sˣ)^(i*k)*B^(2*k*i)*(x⁻¹)^i := by
    rw [show y⁻¹=indexShift B x⁻¹ k from indexShift_inv A B x hab k]
    exact indexShift_pow B x⁻¹ k i
  unfold Values.map indexUnitValues
  congr 1
  · funext i j
    rw [indexStrideValuesLaurent, map_mul, LaurentPolynomial.eval₂_C, indexFibLaurent_eval, map_pow, map_neg, map_one]
    change (-1 : S)^(i*k) * indexFibUnit A B D x i (j+2*k*i) =
      indexFibUnit A B D y i j
    rw [show (j : ℤ)+2*k*i=((j+2*k*i : ℕ) : ℤ) by push_cast; ring]
    simp only [indexFibUnit, zpow_natCast]
    rw [show x ^ (-((i : ℕ) : ℤ)) = (x⁻¹)^i by rw [zpow_neg,zpow_natCast,← inv_pow],
       show y ^ (-((i : ℕ) : ℤ)) = (y⁻¹)^i by rw [zpow_neg,zpow_natCast,← inv_pow], hy', hy]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, pow_add]
    ring
  · funext i j
    rw [indexStrideValuesLaurent, map_mul, LaurentPolynomial.eval₂_C, indexLucLaurent,
      map_add,map_mul,map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_C,
      LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T, map_pow, map_neg,map_one]
    have hA : f (↑(α ^ ((j : ℤ)+2*k*i)) : R) = (↑(A ^ (j+2*k*i : ℕ)) : S) := by
      rw [show (j : ℤ)+2*k*i=((j+2*k*i : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      dsimp [A]
      rw [← map_pow]
    have hB : f (↑(β ^ ((j : ℤ)+2*k*i)) : R) = (↑(B ^ (j+2*k*i : ℕ)) : S) := by
      rw [show (j : ℤ)+2*k*i=((j+2*k*i : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      dsimp [B]
      rw [← map_pow]
    rw [hA,hB]
    change (_ : S) = (↑(A ^ j) : S)*↑(y^i) + ↑(B^j)*↑((y⁻¹)^i)
    simp only [zpow_natCast,zpow_neg, ← inv_pow, hy,hy', Units.val_mul,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, pow_add]
    ring

end FibFrame
