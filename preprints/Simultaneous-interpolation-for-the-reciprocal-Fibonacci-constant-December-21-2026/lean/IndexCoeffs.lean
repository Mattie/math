module

public import IndexGolden
public import IndexLaurentIdentity
public import PrimitiveIdentity
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public section

noncomputable section
open scoped goldenRatio
open FibonacciSpacing
namespace FibFrame

abbrev IndexCoeffs := Localization.Away (5 : Packed.O)

def indexDelta : Packed.O := 2*Packed.alpha - 1

theorem indexAlphaBeta : Packed.alpha * Packed.beta = (-1 : Packed.O) := by
  apply goldenPlus_injective
  have ha : goldenPlus Packed.alpha = φ := by
    change (0 : ℤ) • (1 : ℝ) + (1 : ℤ) • φ = φ
    simp
  simp [Packed.beta, ha, Real.one_sub_goldenConj, Real.goldenRatio_mul_goldenConj]

theorem indexDelta_sq : indexDelta^2 = (5 : Packed.O) := by
  apply goldenPlus_injective
  have ha : goldenPlus Packed.alpha = φ := by
    change (0 : ℤ) • (1 : ℝ) + (1 : ℤ) • φ = φ
    simp
  simp only [indexDelta,map_pow,map_sub,map_mul,map_ofNat,map_one,ha]
  exact delta_sq Real.goldenRatio_sq

def indexAlphaUnit : Packed.Oˣ := .mkOfMulEqOne Packed.alpha (-Packed.beta) (by
  rw [mul_neg,indexAlphaBeta,neg_neg])

def indexBetaUnit : Packed.Oˣ := .mkOfMulEqOne Packed.beta (-Packed.alpha) (by
  rw [mul_neg,mul_comm Packed.beta,indexAlphaBeta,neg_neg])

def indexAlphaCoeff : IndexCoeffsˣ := indexAlphaUnit.map (algebraMap Packed.O IndexCoeffs)
def indexBetaCoeff : IndexCoeffsˣ := indexBetaUnit.map (algebraMap Packed.O IndexCoeffs)

def indexDeltaCoeff : IndexCoeffsˣ :=
  (IsLocalization.Away.isUnit_of_dvd (S := IndexCoeffs) (5 : Packed.O)
    (show indexDelta ∣ (5 : Packed.O) from ⟨indexDelta, by rw [← pow_two,indexDelta_sq]⟩)).unit

theorem indexDeltaCoeff_val :
    (indexDeltaCoeff : IndexCoeffs) = algebraMap Packed.O IndexCoeffs indexDelta :=
  IsUnit.unit_spec _

def indexCoeffMap {S : Type*} [CommRing S] (f : Packed.O →+* S)
    (hf : IsUnit (f 5)) : IndexCoeffs →+* S :=
  IsLocalization.Away.lift (5 : Packed.O) hf

theorem indexCoeffMap_alpha {S : Type*} [CommRing S] (f : Packed.O →+* S)
    (hf : IsUnit (f 5)) :
    indexCoeffMap f hf indexAlphaCoeff = f Packed.alpha :=
  IsLocalization.Away.lift_eq (5 : Packed.O) hf _

theorem indexCoeffMap_beta {S : Type*} [CommRing S] (f : Packed.O →+* S)
    (hf : IsUnit (f 5)) :
    indexCoeffMap f hf indexBetaCoeff = f Packed.beta :=
  IsLocalization.Away.lift_eq (5 : Packed.O) hf _

theorem indexCoeffMap_delta {S : Type*} [CommRing S] (f : Packed.O →+* S)
    (hf : IsUnit (f 5)) :
    indexCoeffMap f hf indexDeltaCoeff = f indexDelta := by
  rw [indexDeltaCoeff_val, indexCoeffMap, IsLocalization.Away.lift_eq]

def indexCoeffReal : IndexCoeffs →+* ℝ :=
  indexCoeffMap goldenPlus (by exact isUnit_iff_ne_zero.mpr (show goldenPlus (5 : Packed.O) ≠ 0 by rw [map_ofNat]; norm_num))

theorem indexCoeffReal_injective : Function.Injective indexCoeffReal := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers (5 : Packed.O)) indexCoeffReal).mpr
  intro x y
  constructor
  · intro h
    exact congrArg indexCoeffReal h
  · intro h
    apply congrArg (algebraMap Packed.O IndexCoeffs)
    apply goldenPlus_injective
    simpa [indexCoeffReal,indexCoeffMap] using h

end FibFrame
