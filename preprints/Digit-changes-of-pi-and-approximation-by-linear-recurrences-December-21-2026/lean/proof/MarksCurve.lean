import JetsPullbackBudget
import OAI.NumberTheory.PiExponent.Geometry.CurveInequalityIntrinsic
import OAI.NumberTheory.PiExponent.Polynomials.WeightedMonomialPole

namespace PiClose

open scoped BigOperators
open OAI OAI.PiExponent
open CurveValuationCenter CurveContactFamily CurveContactSum WeightedPolynomialPole PolynomialPoleBound

noncomputable section

structure MarksCurve (E : Type*) [Field E] [Algebra ℂ E] (m K : ℕ) where
  trdeg : Algebra.trdeg ℂ E = 1
  z : Fin (m + 1) → E
  c : Fin K → Fin m → ℂ
  hz : ∃ i, Transcendental ℂ (z i)

namespace MarksCurve

variable {E : Type*} [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]
variable {m K : ℕ} (C : MarksCurve E m K)

local notation "Place" => NormalizedPlace ℂ E

def ofCoordinates (h : Algebra.trdeg ℂ E = 1) (z : Fin (m + 1) → E) (c : Fin K → Fin m → ℂ)
    (hgen : IntermediateField.adjoin ℂ (Set.range z) = ⊤) : MarksCurve E m K :=
  ⟨h, z, c, CurveInequality.nonconstant_coordinates z hgen h⟩

include C in
theorem finiteParameter (f : E) (hf : Transcendental ℂ f) :
    FiniteDimensional (IntermediateField.adjoin ℂ {f}) E :=
  CurveParameterFinite.finite_over_every_parameter ℂ E C.trdeg f hf

include C in
theorem residueIntegral (p : Place) :
    Algebra.IsIntegral ℂ (IsLocalRing.ResidueField (PlaceValuationRing.ring p)) :=
  PlaceLocalRing.residue_integral C.trdeg.le p

def places : Finset Place := CurveContactFamily.places C.finiteParameter C.z C.c C.hz

def centre (p : C.places) : Fin K :=
  CurveContactFamily.center C.finiteParameter C.z C.c C.hz p.1 p.2

theorem centered (p : C.places) :
    CurveCenters.Centered C.z (fullCenter (C.c (C.centre p))) p.1 :=
  CurveContactFamily.centered C.finiteParameter C.z C.c C.hz p.1 p.2

def mu (v : Fin (m + 1) → ℚ) (p : C.places) : ℚ :=
  CurveContactFamily.contact C.residueIntegral C.finiteParameter C.z C.c C.hz v p.1

def divisor (w : Fin (m + 1) → ℚ) : Place →₀ ℚ :=
  weightedPoleDivisor C.finiteParameter C.z w

def delta (w : Fin (m + 1) → ℚ) : ℚ := (C.divisor w).sum (fun _ q => q)
def contactMass (v : Fin (m + 1) → ℚ) : ℚ := ∑ p, C.mu v p

theorem mu_pos (v : Fin (m + 1) → ℚ) (hv : ∀ i, 0 < v i) (p : C.places) :
    0 < C.mu v p :=
  CurveContactFamily.contact_pos C.residueIntegral C.finiteParameter C.z C.c C.hz v hv p.1 p.2

theorem divisor_nonneg (w : Fin (m + 1) → ℚ) (p : Place) : 0 ≤ C.divisor w p :=
  WeightedCurveDegree.weightedPole_nonneg w _

theorem delta_eq_weightedDegree (w : Fin (m + 1) → ℚ) :
    (C.delta w : ℝ) = weightedDegree C.finiteParameter C.z w := by
  unfold delta weightedDegree divisor Finsupp.sum
  exact Rat.cast_sum _ _

theorem contactMass_eq_contact_sum (v : Fin (m + 1) → ℚ) :
    (C.contactMass v : ℝ) = ∑ p ∈ C.places,
      (CurveContactFamily.contact C.residueIntegral C.finiteParameter C.z C.c C.hz v p : ℝ) := by
  unfold contactMass mu
  rw [Rat.cast_sum, Finset.sum_coe_sort C.places
    (fun p => (CurveContactFamily.contact C.residueIntegral C.finiteParameter C.z C.c C.hz v p : ℝ))]

theorem gap_iff_OAI (w v : Fin (m + 1) → ℚ) (β : ℚ) :
    β * C.contactMass v ≤ C.delta w ↔
      (β : ℝ) * (∑ p ∈ C.places,
        (CurveContactFamily.contact C.residueIntegral C.finiteParameter C.z C.c C.hz v p : ℝ)) ≤
        weightedDegree C.finiteParameter C.z w := by
  rw [← C.delta_eq_weightedDegree, ← C.contactMass_eq_contact_sum, ← Rat.cast_mul]
  exact_mod_cast (Iff.rfl : (β * C.contactMass v ≤ C.delta w) ↔ _)

theorem nonempty_of_excess (w v : Fin (m + 1) → ℚ) (β : ℚ)
    (hex : C.delta w < β * C.contactMass v) : C.places.Nonempty := by
  by_contra hn
  have hzero : C.contactMass v = 0 := by
    unfold contactMass
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    have : IsEmpty C.places := ⟨fun p => by rw [he] at p; exact Finset.notMem_empty _ p.2⟩
    exact Finset.sum_of_isEmpty _
  rw [hzero, mul_zero] at hex
  have hd : 0 ≤ C.delta w := by
    unfold delta Finsupp.sum
    exact Finset.sum_nonneg fun p _ => C.divisor_nonneg w p
  exact (not_lt_of_ge hd) hex

theorem regular_iff (a : E) :
    a ∈ markedRegularRing C.places ↔ ∀ p : C.places, 0 ≤ p.1.valuation a := by
  unfold markedRegularRing
  rw [Algebra.mem_iInf]
  constructor
  · intro ha p
    obtain ⟨b, hb⟩ := ha p
    change (b : E) = a at hb
    exact hb ▸ b.2
  · intro ha p
    exact ⟨⟨a, ha p⟩, rfl⟩

def regularCoordinate (i : Fin (m + 1)) : markedRegularRing C.places :=
  ⟨C.z i, (C.regular_iff _).mpr (fun p => (C.centered p).coordinate_nonneg i)⟩

def translatedX (t : Fin m → ℂ) (i : Fin m) : markedRegularRing C.places :=
  C.regularCoordinate i.succ - algebraMap ℂ (markedRegularRing C.places) (t i)

theorem coordinate_poleBound (w : Fin (m + 1) → ℚ) (hw : ∀ i, 0 < w i) (i : Fin (m + 1)) :
    poleBound (C.divisor w) (w i) (C.z i) :=
  fun p => coordinate_order_lower p.valuation C.z w hw i

theorem translatedX_poleBound (w : Fin (m + 1) → ℚ) (hw : ∀ i, 0 < w i)
    (t : Fin m → ℂ) (i : Fin m) :
    poleBound (C.divisor w) (w i.succ) (C.translatedX t i : E) := by
  intro p
  change _ ≤ realValuation p.valuation (C.z i.succ - algebraMap ℂ E (t i))
  have h := C.coordinate_poleBound w hw i.succ p
  have hzero : ((-(w i.succ : ℝ) * (C.divisor w p : ℝ) : ℝ) : WithTop ℝ) ≤ 0 := by
    rw [← WithTop.coe_zero]
    exact WithTop.coe_le_coe.mpr (mul_nonpos_of_nonpos_of_nonneg
      (by exact_mod_cast neg_nonpos.mpr (hw i.succ).le)
      (by exact_mod_cast C.divisor_nonneg w p))
  exact (le_min h (hzero.trans (constants_real_nonneg p (t i)))).trans
    ((realValuation p.valuation).map_sub _ _)

omit [Algebra.EssFiniteType ℂ E] in
theorem coordinatePole_le_of_bound {ι : Type*} [Fintype ι] (p : Place)
    (z : ι → E) (w : ι → ℚ) (hw : ∀ i, 0 < w i) {D : ℚ} (hD : 0 ≤ D)
    (h : ∀ i, (((-(w i : ℝ) * (D : ℝ)) : ℝ) : WithTop ℝ) ≤ realValuation p.valuation (z i)) :
    coordinatePole p.valuation z w ≤ D := by
  unfold coordinatePole WeightedCurveDegree.weightedPole
  apply Finset.sup'_le
  intro i _
  cases i with
  | none => exact hD
  | some i =>
    change -(coordinateOrder p.valuation (z i) : ℚ) / w i ≤ D
    by_cases hz : z i = 0
    · simp [coordinateOrder, hz, hD]
    · apply (div_le_iff₀ (hw i)).mpr
      have hp := h i
      rw [realValuation_of_ne_zero _ _ hz] at hp
      have hr := WithTop.coe_le_coe.mp hp
      exact_mod_cast (show -(coordinateOrder p.valuation (z i) : ℝ) ≤
        (D : ℝ) * (w i : ℝ) by linarith)

theorem divisor_zero_at_mark (w : Fin (m + 1) → ℚ) (hw : ∀ i, 0 < w i) (p : C.places) :
    C.divisor w p.1 = 0 := by
  apply le_antisymm _ (C.divisor_nonneg w _)
  apply coordinatePole_le_of_bound p.1 C.z w hw le_rfl
  intro i
  have h := (C.centered p).coordinate_nonneg i
  simp only [Rat.cast_zero, mul_zero]
  simpa using (WeightedMonomialPole.realValuation_le_iff p.1.valuation 1 _).mpr (by simpa using h)

end MarksCurve

end

end PiClose



