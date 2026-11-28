import OAI.NumberTheory.PiExponent.Statement
import OAI.NumberTheory.PiExponent.Approximation.WeightedSliceDegree
import OAI.NumberTheory.PiExponent.Geometry.CurveContactFamily
import OAI.NumberTheory.PiExponent.Geometry.CurveContactSum
import OAI.NumberTheory.PiExponent.Geometry.CurveInequalityIntrinsic

/-! Trusted statements for the two-case pi paper. The challenge imports only
pinned upstream definitions. Its proofs are intentionally admitted. The local
definitions express the curve hypothesis and jet conclusion using the same
names and grouping as the public theorem, since Comparator checks the
statement and its definitions structurally. -/

open scoped BigOperators
open OAI OAI.PiExponent

namespace OAI.PiExponent

structure BridgeData where
  m : ℕ
  K : ℕ
  W : Fin (m + 1) → ℚ
  V : Fin (m + 1) → ℚ
  W_pos : ∀ i, 0 < W i
  V_pos : ∀ i, 0 < V i
  centers : Fin K → Fin m → ℂ
  centers_injective : Function.Injective centers

namespace BridgeGeometry

noncomputable section
variable (d : BridgeData)
variable {E : Type*} [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]

def contactSum (y : E) (x : Fin d.m → E)
    (hgen : IntermediateField.adjoin ℂ
      (Set.range (Fin.cases y x : Fin (d.m+1) → E)) = ⊤)
    (htrdeg : Algebra.trdeg ℂ E = 1) : ℝ :=
  let hres := PlaceLocalRing.residue_integral htrdeg.le
  let hfinite := CurveParameterFinite.finite_over_every_parameter ℂ E htrdeg
  let z : Fin (d.m+1) → E := Fin.cases y x
  let hz := CurveInequality.nonconstant_coordinates z hgen htrdeg
  ∑ q ∈ CurveContactFamily.places hfinite z d.centers hz,
    (CurveContactFamily.contact hres hfinite z d.centers hz d.V q : ℝ)

def poleDegree (y : E) (x : Fin d.m → E) (htrdeg : Algebra.trdeg ℂ E = 1) : ℝ :=
  CurveContactSum.weightedDegree
    (CurveParameterFinite.finite_over_every_parameter ℂ E htrdeg)
    (Fin.cases y x : Fin (d.m+1) → E) d.W

/-- The branch-contact inequality for every affine integral curve, expressed in
its function field with the generating affine coordinates. -/
def CurveBound (s : ℚ) : Prop :=
  ∀ (E : Type) [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]
    (y : E) (x : Fin d.m → E)
    (hgen : IntermediateField.adjoin ℂ
      (Set.range (Fin.cases y x : Fin (d.m+1) → E)) = ⊤)
    (htrdeg : Algebra.trdeg ℂ E = 1),
    (s : ℝ) * contactSum d y x hgen htrdeg ≤ poleDegree d y x htrdeg

end

end BridgeGeometry
end OAI.PiExponent

namespace PiTwoCaseBridge

open OAI.PiExponent.BridgeGeometry PiExponentApprox MvPolynomial

/-- All exponents in a logarithmic jet packet with real cutoff `T`. -/
def RealPacketExponent {m : ℕ} (V : Fin (m+1) → ℚ) (T : ℝ) :=
  {a : Fin (m+1) →₀ ℕ // Finsupp.weight (fun i => (V i : ℝ)) a < T}

/-- The conclusion of Theorem 5.1 up to the eventual equal-cutoff corollary. -/
def StrictInterpolation {m : ℕ} {J : Type*} (W V : Fin (m+1) → ℚ)
    (c : J → Fin m → ℂ) : Prop :=
  ∃ κ B : ℝ, 0 < κ ∧ κ < 1 ∧ 0 ≤ B ∧ ∀ T : ℝ, 0 < T →
    ∀ y : J → RealPacketExponent V T → ℂ,
      ∃ P : FramePolynomial m,
        WeightedSliceDegree.SupportBound (fun i => (W i : ℝ)) (κ * T + B) P ∧
        ∀ j a, MvPowerSeries.coeff a.1 (FormalLogJet.formalJet (c j) P) = y j a

/-- Theorem 5.1 with one strict affine degree budget for every positive real cutoff. -/
theorem theorem_5_1 (d : BridgeData) (s : ℚ) (hs : 1 < s) (hc : CurveBound d s) :
    StrictInterpolation d.W d.V d.centers := by
  sorry

theorem pi_irrationalityExponent_eq_two : irrationalityExponent Real.pi = 2 := by
  sorry

/-- The exposed replay root gives the eventual bound and the supremum directly. -/
theorem main :
    (∀ ν : ℝ, 2 < ν → ∃ Q : ℤ, 2 ≤ Q ∧
      ∀ p q : ℤ, Q ≤ q → (q : ℝ) ^ (-ν) ≤ |Real.pi - (p : ℝ) / (q : ℝ)|) ∧
    sSup {ν : ℝ | 0 < ν ∧
      Set.Infinite {r : ℚ | 2 ≤ r.den ∧
        0 < |Real.pi - (r : ℝ)| ∧
        |Real.pi - (r : ℝ)| < (r.den : ℝ) ^ (-ν)}} = 2 := by
  sorry

end PiTwoCaseBridge
