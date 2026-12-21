module

public import ThinInvariantField
public import Mathlib.Algebra.QuadraticAlgebra.AlgHom
public import Mathlib.NumberTheory.Real.GoldenRatio

@[expose] public section

open Polynomial
open scoped goldenRatio

namespace Thin

abbrev GoldenField := QuadraticAlgebra ℚ 1 1
abbrev GoldenOrder := QuadraticAlgebra ℤ 1 1

instance goldenFieldRoot : Fact (∀ r : ℚ, r ^ 2 ≠ 1 + 1 * r) := by
  constructor
  intro r hr
  have h : (r : ℝ) ^ 2 = 1 + 1 * (r : ℝ) := by exact_mod_cast hr
  have hf : ((r : ℝ) - φ) * ((r : ℝ) - ψ) = 0 := by
    calc
      _ = (r : ℝ)^2 - (r : ℝ) * (φ + ψ) + φ * ψ := by ring
      _ = 0 := by rw [Real.goldenRatio_add_goldenConj, Real.goldenRatio_mul_goldenConj, h]; ring
  obtain hf | hf := mul_eq_zero.mp hf
  · exact Real.goldenRatio_irrational ⟨r, sub_eq_zero.mp hf⟩
  · exact Real.goldenConj_irrational ⟨r, sub_eq_zero.mp hf⟩

def goldenAlpha : GoldenField := QuadraticAlgebra.omega

theorem goldenAlpha_sq : goldenAlpha ^ 2 = goldenAlpha + 1 := by
  simp only [goldenAlpha, QuadraticAlgebra.omega_pow_two_eq_add, one_smul, add_comm]

theorem goldenAlpha_ne_zero : goldenAlpha ≠ 0 := by
  intro h
  have hi := congrArg QuadraticAlgebra.im h
  norm_num [goldenAlpha, QuadraticAlgebra.omega] at hi

noncomputable def goldenEmbPlus : GoldenField →+* ℝ :=
  (QuadraticAlgebra.lift ⟨φ, by simp only [one_smul]; nlinarith only [Real.goldenRatio_sq]⟩).toRingHom

noncomputable def goldenEmbMinus : GoldenField →+* ℝ :=
  (QuadraticAlgebra.lift ⟨ψ, by simp only [one_smul]; nlinarith only [Real.goldenConj_sq]⟩).toRingHom

theorem goldenEmbPlus_apply (z : GoldenField) :
    goldenEmbPlus z = (z.re : ℝ) + (z.im : ℝ) * φ := by
  change z.re • (1 : ℝ) + z.im • φ = _
  simp [Rat.smul_def]

theorem goldenEmbMinus_apply (z : GoldenField) :
    goldenEmbMinus z = (z.re : ℝ) + (z.im : ℝ) * ψ := by
  change z.re • (1 : ℝ) + z.im • ψ = _
  simp [Rat.smul_def]

@[simp] theorem goldenEmbPlus_alpha : goldenEmbPlus goldenAlpha = φ := by
  simp [goldenEmbPlus_apply, goldenAlpha, QuadraticAlgebra.omega]

@[simp] theorem goldenEmbMinus_alpha : goldenEmbMinus goldenAlpha = ψ := by
  simp [goldenEmbMinus_apply, goldenAlpha, QuadraticAlgebra.omega]

noncomputable def goldenOrderIncl : GoldenOrder →+* GoldenField :=
  QuadraticAlgebra.mapRingHom (Int.castRingHom ℚ) (1 : ℤ) (1 : ℤ)

theorem golden_norm_of_order (z : GoldenOrder) :
    goldenEmbPlus (goldenOrderIncl z) * goldenEmbMinus (goldenOrderIncl z) =
      (z.norm : ℝ) := by
  rw [goldenEmbPlus_apply, goldenEmbMinus_apply]
  change ((z.re : ℚ) + (z.im : ℚ) * φ) * ((z.re : ℚ) + (z.im : ℚ) * ψ) = _
  push_cast
  simp only [QuadraticAlgebra.norm_def, Int.cast_sub, Int.cast_add, Int.cast_mul]
  calc
    _ = (z.re : ℝ)^2 + (z.re : ℝ) * z.im * (φ + ψ) + (z.im : ℝ)^2 * (φ * ψ) := by ring
    _ = _ := by rw [Real.goldenRatio_add_goldenConj, Real.goldenRatio_mul_goldenConj]; ring

theorem golden_order_denominator (z : GoldenField) :
    ∃ D : ℕ, 0 < D ∧ ∃ a : GoldenOrder, goldenOrderIncl a = (D : GoldenField) * z := by
  let D := z.re.den * z.im.den
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ⟨z.im.den * z.re.num, z.re.den * z.im.num⟩, ?_⟩
  have hscalar : (D : GoldenField) * z = D • z := by rw [nsmul_eq_mul]
  rw [hscalar]
  ext
  · change ((z.im.den : ℤ) * z.re.num : ℤ) = (D : ℚ) * z.re
    push_cast
    dsimp [D]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  · change ((z.re.den : ℤ) * z.im.num : ℤ) = (D : ℚ) * z.im
    push_cast
    dsimp [D]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
theorem golden_order_eval_denominator (f : GoldenField[X]) :
    ∃ D : ℕ, 0 < D ∧ ∀ x : GoldenOrder, ∃ a : GoldenOrder,
      goldenOrderIncl a = (D : GoldenField) * f.eval (goldenOrderIncl x) := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨D, hD, hp⟩ := ihp
    obtain ⟨E, hE, hq⟩ := ihq
    refine ⟨D * E, Nat.mul_pos hD hE, fun x => ?_⟩
    obtain ⟨a, ha⟩ := hp x
    obtain ⟨b, hb⟩ := hq x
    refine ⟨(E : GoldenOrder) * a + (D : GoldenOrder) * b, ?_⟩
    simp only [map_add, map_mul, map_natCast, ha, hb, Nat.cast_mul, eval_add]
    ring
  | monomial n z =>
    obtain ⟨D, hD, a, ha⟩ := golden_order_denominator z
    refine ⟨D, hD, fun x => ⟨a * x^n, ?_⟩⟩
    rw [map_mul, map_pow, ha, eval_monomial, mul_assoc]

noncomputable def goldenX (n : ℕ) : GoldenField := (-goldenAlpha ^ 2) ^ n

theorem goldenX_succ (n : ℕ) : goldenX (n + 1) = (-goldenAlpha^2) * goldenX n := by
  simp [goldenX, pow_succ']

theorem goldenX_order (n : ℕ) :
    goldenOrderIncl ((-(QuadraticAlgebra.omega : GoldenOrder)^2)^n) = goldenX n := by
  have homo : goldenOrderIncl (QuadraticAlgebra.omega : GoldenOrder) = goldenAlpha :=
    QuadraticAlgebra.mapRingHom_omega (Int.castRingHom ℚ) (1 : ℤ) (1 : ℤ)
  rw [map_pow, map_neg, map_pow, homo, goldenX]

theorem golden_norm_eval_denominator (f : GoldenField[X]) :
    ∃ D : ℕ, 0 < D ∧ ∀ n, ∃ z : ℤ,
      goldenEmbPlus ((D : GoldenField) * f.eval (goldenX n)) *
        goldenEmbMinus ((D : GoldenField) * f.eval (goldenX n)) = z := by
  obtain ⟨D, hD, h⟩ := golden_order_eval_denominator f
  refine ⟨D, hD, fun n => ?_⟩
  obtain ⟨a, ha⟩ := h ((-(QuadraticAlgebra.omega : GoldenOrder)^2)^n)
  rw [goldenX_order] at ha
  exact ⟨a.norm, ha ▸ golden_norm_of_order a⟩

end Thin
