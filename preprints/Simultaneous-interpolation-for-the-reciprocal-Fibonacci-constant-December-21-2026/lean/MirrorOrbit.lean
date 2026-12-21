module

public import TestSample

@[expose] public section

/- Derive the reciprocal conjugation identity from the rational frame on an
infinite orbit. This avoids a second certificate for the large coefficients. -/
set_option autoImplicit false
noncomputable section
open Thin Polynomial
namespace FibFrame.Packed
open Gates (τ τ_ne test_inj)

def conjugate : GoldenField →+* GoldenField := starRingEnd GoldenField
def conjugatePoly : GoldenField[X] →+* GoldenField[X] := mapRingHom conjugate
def reflectedConjugate := reverseT.map conjugatePoly

theorem conj_twice (z : GoldenField) : conjugate (conjugate z) = z := star_star z
theorem conj_alpha : conjugate goldenAlpha = 1-goldenAlpha := by
  change star (QuadraticAlgebra.omega : GoldenField) = _
  apply QuadraticAlgebra.ext <;> decide +kernel

theorem conj_τ : conjugate τ = τ⁻¹ := by
  change conjugate (-(goldenAlpha^2)) = (tau goldenAlpha)⁻¹
  rw [map_neg,map_pow,conj_alpha,← incl_q,q,map_neg,map_pow,incl_beta]

theorem conj_X (n : ℕ) : conjugate (goldenX n) = (goldenX n)⁻¹ := by
  change conjugate (τ^n) = (τ^n)⁻¹
  rw [map_pow,conj_τ,inv_pow]

theorem conj_V (n : ℕ) (u v : ℚ) : Prod.map conjugate conjugate (V n u v) = V n u v := by
  apply Prod.ext <;> simp [V,column]

theorem conj_eval_map (x : GoldenField) :
    (evalRingHom x).comp conjugatePoly = conjugate.comp (evalRingHom (conjugate x)) := by
  apply Polynomial.ringHom_ext
  · intro y
    simp [conjugatePoly]
  · simp [conjugatePoly,conj_twice]

theorem mirrored_at (n : ℕ) :
    (atX (goldenX n) reflectedConjugate).scale ((goldenX n)⁻¹^578) =
      (atX (goldenX n) T).map conjugate := by
  have hh := congrArg (Block.map conjugate) (reverse_eval _ (goldenX_nonzero n))
  rw [Block.map_scale,map_pow,conj_X] at hh
  rw [atX,reflectedConjugate,Block.map_map,conj_eval_map,conj_X,← Block.map_map]
  exact hh

section
variable {K : Type*} [Field K]

theorem act_pair_ext {M N : Block K} {a b : K × K} (hab : rowDet a b ≠ 0)
    (ha : M.act a = N.act a) (hb : M.act b = N.act b) : M = N := by
  have aux (x y u v : K) (h : x*a.1+y*a.2 = u*a.1+v*a.2)
      (h' : x*b.1+y*b.2 = u*b.1+v*b.2) : x=u ∧ y=v := by
    constructor <;> apply mul_right_cancel₀ hab <;> unfold rowDet
    · linear_combination b.2*h - a.2*h'
    · linear_combination a.1*h' - b.1*h
  obtain ⟨ha₁,ha₂⟩ := aux M.a M.b N.a N.b (congrArg Prod.fst ha) (congrArg Prod.fst hb)
  obtain ⟨hc,hd⟩ := aux M.c M.d N.c N.d (congrArg Prod.snd ha) (congrArg Prod.snd hb)
  exact Block.ext_parts ha₁ ha₂ hc hd

end

theorem mirrored_factor (n : ℕ) :
    ∃ r : GoldenField, r ≠ 0 ∧ atX (goldenX n) reflectedConjugate =
      (atX (goldenX n) T).scale r := by
  let y := (goldenX n)⁻¹^578
  have hy : y ≠ 0 := pow_ne_zero _ (inv_ne_zero (goldenX_nonzero _))
  let r := y⁻¹ * (conjugate (factorT n) / factorT n)
  have hr : r ≠ 0 := mul_ne_zero (inv_ne_zero hy)
    (div_ne_zero ((map_ne_zero_iff _ conjugate.injective).mpr (factor_ne n)) (factor_ne n))
  have he (u v : ℚ) : (atX (goldenX n) reflectedConjugate).act (V n u v) =
      ((atX (goldenX n) T).scale r).act (V n u v) := by
    have hh := congrArg (Prod.map conjugate conjugate) (transfer_T n u v)
    rw [Block.map_act,Block.map_smul,conj_V,conj_V,← mirrored_at,Block.act_scale] at hh
    rw [Block.act_scale,transfer_T,← mul_smul]
    have hre : r * factorT n = y⁻¹ * conjugate (factorT n) := by
      dsimp only [r]
      rw [mul_assoc,div_mul_cancel₀ _ (factor_ne _)]
    rw [hre,mul_smul,← hh,inv_smul_smul₀ hy]
  exact ⟨r,hr,act_pair_ext (a := V n 1 0) (b := V n 0 (-1)) (column_wr _) (he _ _) (he _ _)⟩

end FibFrame.Packed
