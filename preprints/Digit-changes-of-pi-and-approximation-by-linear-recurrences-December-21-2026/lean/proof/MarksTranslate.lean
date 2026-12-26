import MarksExpansion

namespace PiClose

open OAI OAI.PiExponent
open CurveValuationCenter CurveContactFamily CurveContactSum WeightedPolynomialPole PolynomialPoleBound

noncomputable section

namespace MarksCurve

variable {E : Type*} [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]
variable {m K : ℕ} (C : MarksCurve E m K)

local notation "Place" => NormalizedPlace ℂ E

def x (i : Fin m) : E := C.z i.succ
def translatedZ (t : Fin m → ℂ) : Fin (m + 1) → E :=
  Fin.cases (C.z 0) (fun i => C.x i - algebraMap ℂ E (t i))

omit [Algebra.EssFiniteType ℂ E] in
theorem translatedZ_centered (t : Fin m → ℂ) (p : Place) (j : Fin K) :
    CurveCenters.Centered (C.translatedZ t) (fullCenter (fun i => C.c j i - t i)) p ↔
      CurveCenters.Centered C.z (fullCenter (C.c j)) p := by
  have he (i : Fin (m + 1)) :
      C.translatedZ t i - algebraMap ℂ E (fullCenter (fun i => C.c j i - t i) i) =
        C.z i - algebraMap ℂ E (fullCenter (C.c j) i) := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      simp only [translatedZ, x, Fin.cases_succ, fullCenter_succ, map_sub]
      ring
  simp only [CurveCenters.Centered, he]

theorem translatedZ_divisor (t : Fin m → ℂ) (w : Fin (m + 1) → ℚ) (hw : ∀ i, 0 < w i) :
    weightedPoleDivisor C.finiteParameter (C.translatedZ t) w = C.divisor w := by
  ext p
  let f := C.translatedZ t
  change coordinatePole p.valuation f w = coordinatePole p.valuation C.z w
  apply le_antisymm
  · apply coordinatePole_le_of_bound p f w hw (C.divisor_nonneg w p)
    intro i
    cases i using Fin.cases with
    | zero => exact C.coordinate_poleBound w hw 0 p
    | succ i => exact C.translatedX_poleBound w hw t i p
  · have hD : 0 ≤ coordinatePole p.valuation f w :=
      WeightedCurveDegree.weightedPole_nonneg _ _
    apply coordinatePole_le_of_bound p C.z w hw hD
    intro i
    cases i using Fin.cases with
    | zero => exact coordinate_order_lower p.valuation f w hw 0
    | succ i =>
      have hx : C.z i.succ = f i.succ + algebraMap ℂ E (t i) := by
        simp only [f, translatedZ, Fin.cases_succ, x, sub_add_cancel]
      have hh := coordinate_order_lower p.valuation f w hw i.succ
      have hz : ((-(w i.succ : ℝ) * (coordinatePole p.valuation f w : ℝ) : ℝ) : WithTop ℝ) ≤ 0 := by
        rw [← WithTop.coe_zero]
        exact WithTop.coe_le_coe.mpr (mul_nonpos_of_nonpos_of_nonneg
          (by exact_mod_cast neg_nonpos.mpr (hw i.succ).le)
          (by exact_mod_cast hD))
      rw [hx]
      exact (le_min hh (hz.trans (constants_real_nonneg p (t i)))).trans
        ((realValuation p.valuation).map_add _ _)

omit [Algebra.EssFiniteType ℂ E] in
theorem z_eq_fibre (hy : C.z 0 = 1) : C.z = fibre C.x := by
  funext i
  cases i using Fin.cases with
  | zero => exact hy
  | succ i => rfl

theorem degree_eq_ordinary (hy : C.z 0 = 1) (w : Fin (m + 1) → ℚ) :
    (C.delta w : ℝ) = weightedDegree C.finiteParameter C.x (fun i => w i.succ) := by
  rw [C.delta_eq_weightedDegree]
  rw [C.z_eq_fibre hy]
  exact FibreContact.weightedDegree_one C.finiteParameter w C.x

theorem centres_eq_of_constant (hcinj : ∀ i, Function.Injective (fun j => C.c j i))
    (i : Fin m) (a : ℂ) (hi : C.x i = algebraMap ℂ E a) (p q : C.places) :
    C.centre p = C.centre q :=
  CurveCenters.center_index_unique_of_constant C.x C.c hcinj i a hi _ _ _ _
    (fun j => C.centered p j.succ) (fun j => C.centered q j.succ)

theorem jetCentres_injective (a : Fin m → ℂ) (ha : ∀ i, a i ≠ 0) (i : Fin m) :
    Function.Injective (fun j : Fin K => (j.val : ℂ) * a i) := by
  intro j l h
  apply Fin.ext
  exact_mod_cast mul_right_cancel₀ (ha i) h

end MarksCurve

end

end PiClose

