module

public import IndexNorm
public import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Algebra.Ring.Hom.InjSurj

@[expose] public section

namespace FibonacciSpacing
open scoped goldenRatio

abbrev GoldenOrder := QuadraticAlgebra ℤ 1 1

noncomputable def goldenPlus : GoldenOrder →+* ℝ :=
  (QuadraticAlgebra.lift ⟨φ, by simp only [one_smul]; nlinarith only [Real.goldenRatio_sq]⟩).toRingHom

noncomputable def goldenMinus : GoldenOrder →+* ℝ :=
  (QuadraticAlgebra.lift ⟨ψ, by simp only [one_smul]; nlinarith only [Real.goldenConj_sq]⟩).toRingHom

/-- The integer-coordinate determinant norm is the product of the two
real embeddings, including when the determinant is negative. -/
theorem goldenNorm_real (z : GoldenOrder) :
    (Algebra.norm ℤ z : ℝ) = goldenPlus z * goldenMinus z := by
  have hn : Algebra.norm ℤ z = z.norm := QuadraticAlgebra.det_toLinearMap_eq_norm z
  rw [hn]
  change (z.norm : ℝ) = (z.re • (1 : ℝ) + z.im • φ) * (z.re • (1 : ℝ) + z.im • ψ)
  simp only [QuadraticAlgebra.norm_def, mul_one, Int.cast_sub, Int.cast_add, Int.cast_mul,
    zsmul_eq_mul, mul_one, one_mul]
  calc
    _ = (z.re : ℝ) ^ 2 + (z.re : ℝ) * z.im * (φ + ψ) + (z.im : ℝ) ^ 2 * (φ * ψ) := by
      rw [Real.goldenRatio_add_goldenConj, Real.goldenRatio_mul_goldenConj]
      ring
    _ = _ := by ring

/-- The real pair map has determinant minus √5. -/
theorem goldenPair_det : (!![1, φ; 1, ψ] : Matrix (Fin 2) (Fin 2) ℝ).det = -Real.sqrt 5 := by
  rw [Matrix.det_fin_two_of, one_mul, mul_one, ← neg_sub, Real.goldenRatio_sub_goldenConj]


theorem goldenPlus_injective : Function.Injective goldenPlus := by
  apply (injective_iff_map_eq_zero goldenPlus).mpr
  intro z hz
  change z.re • (1 : ℝ) + z.im • φ = 0 at hz
  simp only [zsmul_eq_mul, mul_one] at hz
  have hi : z.im = 0 := by
    by_contra hi
    apply Real.goldenRatio_irrational.ne_rational (-z.re) z.im
    push_cast
    apply (eq_div_iff (by exact_mod_cast hi)).mpr
    linarith only [hz, mul_comm φ (z.im : ℝ)]
  have h0 : z.re = 0 := by
    rw [hi, Int.cast_zero, zero_mul, add_zero] at hz
    exact_mod_cast hz
  exact QuadraticAlgebra.ext h0 hi
instance goldenOrder_domain : IsDomain GoldenOrder :=
  Function.Injective.isDomain goldenPlus goldenPlus_injective

end FibonacciSpacing
