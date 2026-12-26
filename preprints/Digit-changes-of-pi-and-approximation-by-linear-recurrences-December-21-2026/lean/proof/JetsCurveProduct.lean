import JetsCurveBases
import MarksCurve

namespace PiClose

open scoped BigOperators
open OAI OAI.PiExponent CurveValuationCenter

noncomputable section

variable {E : Type*} [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]
variable {m K : ℕ} (C : MarksCurve E m K) (p₀ : C.places)

namespace MarksCurve

/-- The additive coordinates translated by the chosen marked centre. -/
def productX (i : Fin m) : E := C.translatedX (C.c (C.centre p₀)) i

def productBases := ProductCoordinateBases.choose (C.productX p₀)

variable (S : ProductCoordinateBases (C.productX p₀))

def smallX (i : Fin S.dim) : markedRegularRing C.places :=
  C.translatedX (C.c (C.centre p₀)) (S.lowIndex i)

def largeX (i : Fin S.dim) : markedRegularRing C.places :=
  C.translatedX (C.c (C.centre p₀)) (S.highIndex i)

def seriesB (p : C.places) (i : Fin S.dim) : PowerSeries ℂ :=
  markedExpansion C.places C.trdeg.le p (C.smallX p₀ S i)

def seriesE (p : C.places) (i : Fin S.dim) : PowerSeries ℂ :=
  markedExpansion C.places C.trdeg.le p (C.largeX p₀ S i)

def seriesY (p : C.places) : PowerSeries ℂ :=
  markedExpansion C.places C.trdeg.le p (C.regularCoordinate 0)

private theorem expansion_regularCoordinate (p : C.places) (i : Fin (m + 1)) :
    markedExpansion C.places C.trdeg.le p (C.regularCoordinate i) =
      PlaceLocalRing.expansion C.trdeg.le p.1
        (PlaceCenteredBranch.lift p.1 C.z _ (C.centered p) i) := rfl

theorem constantCoeff_regularCoordinate (p : C.places) (i : Fin (m + 1)) :
    PowerSeries.constantCoeff (markedExpansion C.places C.trdeg.le p (C.regularCoordinate i)) =
      CurveContactFamily.fullCenter (C.c (C.centre p)) i := by
  rw [C.expansion_regularCoordinate p i]
  let : Algebra.IsIntegral ℂ (IsLocalRing.ResidueField (PlaceValuationRing.ring p.1)) :=
    PlaceLocalRing.residue_integral C.trdeg.le p.1
  rw [show PlaceLocalRing.expansion C.trdeg.le p.1 =
    DVRBranch.expansion ℂ (PlaceValuationRing.ring p.1) by rfl, DVRBranch.expansion_constantCoeff]
  exact PlaceCenteredBranch.lift_residue p.1 C.z _ (C.centered p) i

theorem constantCoeff_translatedX (p : C.places) (i : Fin m) :
    PowerSeries.constantCoeff (markedExpansion C.places C.trdeg.le p
      (C.translatedX (C.c (C.centre p₀)) i)) = C.c (C.centre p) i - C.c (C.centre p₀) i := by
  rw [translatedX, map_sub, map_sub, AlgHom.commutes, C.constantCoeff_regularCoordinate]
  simp

theorem constantCoeff_seriesY (p : C.places) : PowerSeries.constantCoeff (C.seriesY p) = 1 :=
  C.constantCoeff_regularCoordinate p 0

theorem series_change_basis (p : C.places) (i : Fin S.dim) :
    ∑ j, S.transition i j • C.seriesE p₀ S p j = C.seriesB p₀ S p i := by
  have h : ∑ j, S.transition i j • C.largeX p₀ S j = C.smallX p₀ S i := by
    apply Subtype.ext
    change IsScalarTower.toAlgHom ℂ (markedRegularRing C.places) E
      (∑ j, S.transition i j • C.largeX p₀ S j) = _
    simp only [map_sum, map_smul]
    exact S.transition_eq i
  have he := congrArg (markedExpansion C.places C.trdeg.le p) h
  simpa only [map_sum, map_smul, seriesB, seriesE] using he

theorem constantCoeff_change_basis (p : C.places) (i : Fin S.dim) :
    ∑ j, S.transition i j * PowerSeries.constantCoeff (C.seriesE p₀ S p j) =
      PowerSeries.constantCoeff (C.seriesB p₀ S p i) := by
  have he := congrArg PowerSeries.constantCoeff (C.series_change_basis p₀ S p i)
  simpa only [map_sum, Algebra.smul_def, map_mul, PowerSeries.algebraMap_apply,
    PowerSeries.constantCoeff_C, Algebra.algebraMap_self_apply] using he

theorem smallX_independent_mod_constants (a : Fin S.dim → ℂ)
    (ha : ∃ c : ℂ, algebraMap ℂ E c = ∑ i, a i • (C.smallX p₀ S i : E)) :
    ∀ i, a i = 0 := by
  apply independent_mod_constants_of_zero_at_mark C.trdeg.le p₀ (C.smallX p₀ S)
    S.independent_low _ a ha
  intro i
  simp [smallX, C.constantCoeff_translatedX p₀]

/-- The torus coordinate lies in the unit group of each marked local ring. -/
def markedLocalY (p : C.places) : (PlaceValuationRing.ring p.1)ˣ := by
  let : Algebra.IsIntegral ℂ (IsLocalRing.ResidueField (PlaceValuationRing.ring p.1)) :=
    PlaceLocalRing.residue_integral C.trdeg.le p.1
  let y := atMarkedAlg C.places p (C.regularCoordinate 0)
  have h1 : IsUnit y := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hy
    have hres : CurveLocalOrder.residueAugmentation ℂ (PlaceValuationRing.ring p.1) y = 0 := by
      change (CurveLocalOrder.residueCoefficientEquiv ℂ (PlaceValuationRing.ring p.1)).symm
        (IsLocalRing.residue _ y) = 0
      rw [(IsLocalRing.residue_eq_zero_iff _).mpr hy, map_zero]
    have hc := C.constantCoeff_seriesY p
    unfold seriesY markedExpansion at hc
    change PowerSeries.constantCoeff (PlaceLocalRing.expansion C.trdeg.le p.1 y) = 1 at hc
    rw [show PlaceLocalRing.expansion C.trdeg.le p.1 =
      DVRBranch.expansion ℂ (PlaceValuationRing.ring p.1) by rfl,
      DVRBranch.expansion_constantCoeff, hres] at hc
    exact zero_ne_one hc
  exact h1.unit

@[simp] theorem markedLocalY_coe (p : C.places) :
    (C.markedLocalY p : PlaceValuationRing.ring p.1) =
      atMarkedAlg C.places p (C.regularCoordinate 0) := IsUnit.unit_spec _

def ordinaryProductCoordinate (j : Fin S.dim) : TupleSeries C.places (Fin S.dim) :=
  fun p => ∑ k, factorSeries C.places C.trdeg.le p k (C.smallX p₀ S j)

def fullProductCoordinate (j : Fin (S.dim + 1)) : TupleSeries C.places (Fin (S.dim + 1)) :=
  Fin.cases (motive := fun _ => TupleSeries C.places (Fin (S.dim + 1)))
    (fun p => ∏ k, factorSeries C.places C.trdeg.le p k (C.regularCoordinate 0))
    (fun j p => ∑ k, factorSeries C.places C.trdeg.le p k (C.smallX p₀ S j)) j

theorem ordinaryProductCoordinate_aeval_injective (p : C.places) :
    Function.Injective (MvPolynomial.aeval (R := ℂ)
      (fun j => C.ordinaryProductCoordinate p₀ S j (fun _ => p))) := by
  change Function.Injective (MvPolynomial.aeval (R := ℂ)
    (fun j => ∑ k : Fin S.dim, (PlaceLocalRing.expansion C.trdeg.le p.1
      (atMarkedAlg C.places p (C.smallX p₀ S j))).toMvPowerSeries k))
  exact additive_regular_aeval_injective C.trdeg.le p.1 _
    (C.smallX_independent_mod_constants p₀ S)

theorem fullProductCoordinate_aeval_injective (p : C.places)
    (hy : ∀ c : ℂ, algebraMap ℂ E c ≠ C.z 0) :
    Function.Injective (MvPolynomial.aeval (R := ℂ)
      (fun j => C.fullProductCoordinate p₀ S j (fun _ => p))) := by
  let y := C.markedLocalY p
  have hye : ((y : PlaceValuationRing.ring p.1) : E) = C.z 0 := by
    rw [show (y : PlaceValuationRing.ring p.1) = _ from C.markedLocalY_coe p]
    rfl
  have hI := mixed_fin_regular_aeval_injective C.trdeg p.1
    (fun j => atMarkedAlg C.places p (C.smallX p₀ S j)) y
    (C.smallX_independent_mod_constants p₀ S) (fun c => by simpa only [hye] using hy c)
  have heq : (fun j => C.fullProductCoordinate p₀ S j (fun _ => p)) =
      Fin.cons (∏ k : Fin (S.dim+1), (PlaceLocalRing.expansion C.trdeg.le p.1 y).toMvPowerSeries k)
        (fun j => ∑ k : Fin (S.dim+1), (PlaceLocalRing.expansion C.trdeg.le p.1
          (atMarkedAlg C.places p (C.smallX p₀ S j))).toMvPowerSeries k) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [fullProductCoordinate, factorSeries, markedExpansion, y]
    | succ j => rfl
  rw [heq]
  exact hI

theorem contact_of_product_auxiliary {ι σ : Type} [Fintype ι]
    (z : σ → TupleSeries C.places ι)
    (w v : Fin (m+1) → ℚ) (hv : ∀ i, 0 < v i) (W : σ → ℚ)
    (hz : ∀ i, HasSeparatedBudget C.places C.trdeg.le (C.divisor w) (W i) (z i))
    (hinj : Function.Injective (MvPolynomial.aeval (R := ℂ) (fun j => z j (fun _ => p₀))))
    (β N : ℚ) (hN : 0 < N)
    (P : MvPolynomial σ ℂ) (hP : P ≠ 0)
    (hdegree : ∀ b ∈ P.support, Finsupp.weight W b ≤ N)
    (hvan : ∀ (p : ι → C.places) α,
      Finsupp.weight (fun k => (C.mu v (p k))⁻¹) α < β*N →
        MvPowerSeries.coeff α (MvPolynomial.aeval (fun j => z j p) P) = 0) :
    β * C.contactMass v ≤ C.delta w := by
  let F := MvPolynomial.aeval z P
  have hF := aeval_separated_budget C.places C.trdeg.le (C.divisor w) W N hN.le P hdegree z hz
  have heq (p : ι → C.places) : F p = MvPolynomial.aeval (fun j => z j p) P :=
    MvPolynomial.comp_aeval_apply z (Pi.evalAlgHom ℂ _ p) P
  have hne : F (fun _ => p₀) ≠ 0 := by
    rw [heq]
    exact fun h => hP (hinj (h.trans (map_zero _).symm))
  exact hF.contact_bound ⟨p₀.1,p₀.2⟩ C.trdeg (C.divisor_nonneg w) (C.mu v) (C.mu_pos v hv)
    hN ⟨_, hne⟩ (fun p α ha => (congrArg (MvPowerSeries.coeff α) (heq p)).trans (hvan p α ha))

theorem ordinaryProductCoordinate_budget (w : Fin (m+1) → ℚ) (hw : ∀ i, 0 < w i)
    (j : Fin S.dim) :
    HasSeparatedBudget C.places C.trdeg.le (C.divisor w) (w (S.lowIndex j).1.succ)
      (C.ordinaryProductCoordinate p₀ S j) :=
  HasSeparatedBudget.atom_add _ _ (hw _).le
    (C.translatedX_poleBound w hw (C.c (C.centre p₀)) (S.lowIndex j))

theorem fullProductCoordinate_budget (w : Fin (m+1) → ℚ) (hw : ∀ i, 0 < w i)
    (j : Fin (S.dim+1)) :
    HasSeparatedBudget C.places C.trdeg.le (C.divisor w)
      ((Fin.cons (((S.dim+1 : ℕ) : ℚ) * w 0) (fun k => w (S.lowIndex k).1.succ) :
        Fin (S.dim+1) → ℚ) j)
      (C.fullProductCoordinate p₀ S j) := by
  cases j using Fin.cases with
  | zero =>
    simpa only [Fintype.card_fin, Fin.cons_zero, fullProductCoordinate, Fin.cases_zero] using
      (HasSeparatedBudget.atom_mul (ι := Fin (S.dim+1)) (C.regularCoordinate 0) (w 0)
        (hw 0).le (C.coordinate_poleBound w hw 0))
  | succ j =>
    exact HasSeparatedBudget.atom_add _ _ (hw _).le
      (C.translatedX_poleBound w hw (C.c (C.centre p₀)) (S.lowIndex j))

end MarksCurve

end

end PiClose
