module

public import ThinRank
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open Module Polynomial

namespace Thin

noncomputable section

def rowDet {R : Type*} [CommRing R] (A B : R × R) : R :=
  A.1 * B.2 - A.2 * B.1

theorem rowDet_eq_zero_of_common {R : Type*} [CommRing R] [IsDomain R]
    {A B C : R × R} (hA : A ≠ 0)
    (hB : rowDet A B = 0) (hC : rowDet A C = 0) :
    rowDet B C = 0 := by
  by_cases h : A.1 = 0
  · have ha : A.2 ≠ 0 := fun hh => hA (Prod.ext h hh)
    apply (mul_eq_zero.mp (show A.2 * rowDet B C = 0 from ?_)).resolve_left ha
    unfold rowDet at *
    linear_combination -C.2 * hB + B.2 * hC
  · apply (mul_eq_zero.mp (show A.1 * rowDet B C = 0 from ?_)).resolve_left h
    unfold rowDet at *
    linear_combination B.1 * hC - C.1 * hB

theorem finrank_le_one_of_det_zero {K : Type*} [Field K]
    (S : Submodule K (K × K))
    (h : ∀ x y : S, rowDet x.val y.val = 0) :
    finrank K S ≤ 1 := by
  by_cases H : ∃ x : S, x.val.1 ≠ 0
  · obtain ⟨x, hx⟩ := H
    let p : S →ₗ[K] K := (LinearMap.fst K K K).comp S.subtype
    have hp : Function.Injective p := by
      apply LinearMap.ker_eq_bot.mp
      rw [Submodule.eq_bot_iff]
      intro y hy
      have h1 : y.val.1 = 0 := hy
      have h2 := h x y
      simp [rowDet, h1, hx] at h2
      exact Subtype.ext (Prod.ext h1 h2)
    simpa using LinearMap.finrank_le_finrank_of_injective hp
  · push Not at H
    let p : S →ₗ[K] K := (LinearMap.snd K K K).comp S.subtype
    have hp : Function.Injective p := by
      apply LinearMap.ker_eq_bot.mp
      rw [Submodule.eq_bot_iff]
      intro y hy
      exact Subtype.ext (Prod.ext (H y) (show y.val.2 = 0 from hy))
    simpa using LinearMap.finrank_le_finrank_of_injective hp

variable (K : Type*) [Field K]

/-- A pair of polynomials, each with strictly fewer than `k + 1` possible
coefficients, counting the constant term. -/
abbrev Rows (k : ℕ) := degreeLT K k × degreeLT K k

def forget {k : ℕ} (A : Rows K k) : K[X] × K[X] := (A.1.val, A.2.val)

theorem forget_injective {k : ℕ} : Function.Injective (forget K (k := k)) := by
  intro A B h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

instance (k : ℕ) : Module.Finite K (degreeLT K k) :=
  Module.Finite.of_surjective (degreeLTEquiv K k).symm.toLinearMap (degreeLTEquiv K k).symm.surjective

theorem finrank_rows (k : ℕ) : finrank K (Rows K k) = 2 * k := by
  rw [Module.finrank_prod]
  rw [(degreeLTEquiv K k).finrank_eq]
  simp [two_mul]

def evalRows (x : K) (k : ℕ) : Rows K k →ₗ[K] K × K :=
  LinearMap.prodMap ((leval x).comp (degreeLT K k).subtype)
    ((leval x).comp (degreeLT K k).subtype)

end

end Thin
