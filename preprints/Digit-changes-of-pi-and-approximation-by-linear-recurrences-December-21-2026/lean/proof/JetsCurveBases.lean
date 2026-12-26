import BasesCentres
import JetsBranchDerivative
import JetsPullbackBudget

namespace PiClose

open scoped BigOperators
open Set Submodule
open OAI OAI.PiExponent CurveValuationCenter

noncomputable section

variable {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

def coordinateSupport (X : Fin m → V) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => X i ≠ 0)

omit [Module ℂ V] in
theorem mem_coordinateSupport {X : Fin m → V} {i : Fin m} :
    i ∈ coordinateSupport X ↔ X i ≠ 0 := by simp [coordinateSupport]

structure ProductCoordinateBases (X : Fin m → V) where
  low : Finset (Fin m)
  high : Finset (Fin m)
  low_greedy : IsGreedyBasis (K := ℂ) X (coordinateSupport X) low
  high_greedy : IsDescendingGreedyBasis (𝕜 := ℂ) X (coordinateSupport X) high

def ProductCoordinateBases.choose (X : Fin m → V) : ProductCoordinateBases X := by
  let B := (exists_greedyBasis (K := ℂ) X (coordinateSupport X)).choose
  let E := (exists_greedyBasis (K := ℂ) (ι := (Fin m)ᵒᵈ) X (coordinateSupport X)).choose
  exact ⟨B, E, (exists_greedyBasis _ _).choose_spec, (exists_greedyBasis _ _).choose_spec⟩

namespace ProductCoordinateBases

variable {X : Fin m → V} (S : ProductCoordinateBases X)

abbrev dim := S.low.card

def lowIndex : Fin S.dim ≃ ↥S.low := basesIndex S.low rfl

def highIndex : Fin S.dim ≃ ↥S.high :=
  basesIndex S.high (bases_card_eq S.low_greedy S.high_greedy).symm

theorem independent_low : LinearIndependent ℂ (fun i => X (S.lowIndex i)) :=
  S.low_greedy.indep.comp _ S.lowIndex.injective

theorem high_span :
    Submodule.span ℂ (Set.range (fun i => X (S.highIndex i))) =
      columnSpan (K := ℂ) X (coordinateSupport X) := by
  have hr : Set.range (fun i => X (S.highIndex i)) = X '' (S.high : Set (Fin m)) := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, (S.highIndex i).2, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨S.highIndex.symm ⟨j,hj⟩, by simp⟩
  rw [hr]
  exact S.high_greedy.span_eq

theorem expresses (i : Fin m) :
    ∃ c : Fin S.dim → ℂ, ∑ j, c j • X (S.highIndex j) = X i := by
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mp
  rw [S.high_span]
  by_cases hi : X i = 0
  · simp [hi]
  · exact column_mem_columnSpan _ (mem_coordinateSupport.mpr hi)

def transition (i : Fin S.dim) (j : Fin S.dim) : ℂ := (S.expresses (S.lowIndex i)).choose j

theorem transition_eq (i : Fin S.dim) :
    ∑ j, S.transition i j • X (S.highIndex j) = X (S.lowIndex i) :=
  (S.expresses (S.lowIndex i)).choose_spec

theorem dim_pos (hX : ∃ i, X i ≠ 0) : 0 < S.dim := by
  obtain ⟨i, hi⟩ := hX
  have h := column_mem_columnSpan (K := ℂ) X (mem_coordinateSupport.mpr hi)
  rw [← S.low_greedy.span_eq] at h
  by_contra hn
  have hempty : S.low = ∅ := Finset.card_eq_zero.mp (by
    have hcard : ¬0 < S.low.card := hn
    omega)
  exact hi (by simpa [hempty, columnSpan] using h)

end ProductCoordinateBases

variable {E : Type*} [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]

local notation "Place" => NormalizedPlace ℂ E

theorem independent_mod_constants_of_zero_at_mark
    {A : Finset Place} (h : Algebra.trdeg ℂ E ≤ 1) (p : A)
    {σ : Type*} [Fintype σ] (X : σ → markedRegularRing A)
    (hX : LinearIndependent ℂ (fun i => (X i : E)))
    (hz : ∀ i, PowerSeries.constantCoeff (markedExpansion A h p (X i)) = 0)
    (a : σ → ℂ) (ha : ∃ c : ℂ, algebraMap ℂ E c = ∑ i, a i • (X i : E)) :
    ∀ i, a i = 0 := by
  obtain ⟨c, hc⟩ := ha
  apply Fintype.linearIndependent_iff.mp hX a
  have heq : algebraMap ℂ (markedRegularRing A) c = ∑ i, a i • X i := by
    apply Subtype.ext
    calc
      _ = ∑ i, a i • (X i : E) := hc
      _ = _ := by
        change _ = (IsScalarTower.toAlgHom ℂ (markedRegularRing A) E) (∑ i, a i • X i)
        simp only [map_sum, map_smul]
        rfl
  let ρ : markedRegularRing A →ₐ[ℂ] ℂ :=
    { toRingHom := PowerSeries.constantCoeff.comp (markedExpansion A h p).toRingHom
      commutes' := fun r => by
        change PowerSeries.constantCoeff (markedExpansion A h p (algebraMap _ _ r)) = r
        simp }
  have hr := congrArg ρ heq
  rw [AlgHom.commutes, Algebra.algebraMap_self_apply, map_sum] at hr
  have hzero (i : σ) : ρ (a i • X i) = 0 := by
    rw [map_smul]
    change a i • PowerSeries.constantCoeff (markedExpansion A h p (X i)) = 0
    rw [hz, smul_zero]
  simp only [hzero, Finset.sum_const_zero] at hr
  rw [← hc, hr, map_zero]

/-- Reindex the mixed dominance theorem so that the torus coordinate is zero
and the additive coordinates use successor indices. -/
theorem mixed_fin_regular_aeval_injective {d : ℕ}
    (h : Algebra.trdeg ℂ E = 1) (p : Place)
    (x : Fin d → PlaceValuationRing.ring p) (y : (PlaceValuationRing.ring p)ˣ)
    (hx : ∀ a : Fin d → ℂ, (∃ c : ℂ, algebraMap ℂ E c = ∑ i, a i • (x i : E)) →
      ∀ i, a i = 0)
    (hy : ∀ c : ℂ, algebraMap ℂ E c ≠ ((y : PlaceValuationRing.ring p) : E)) :
    Function.Injective (MvPolynomial.aeval (R := ℂ) (Fin.cons
      (∏ i : Fin (d + 1), (PlaceLocalRing.expansion h.le p y).toMvPowerSeries i)
      (fun j => ∑ i : Fin (d + 1), (PlaceLocalRing.expansion h.le p (x j)).toMvPowerSeries i))) := by
  let e := finSuccEquiv d
  let z (j : Option (Fin d)) := j.elim
    (∏ i : Option (Fin d), (PlaceLocalRing.expansion h.le p y).toMvPowerSeries i)
    (fun j => ∑ i : Option (Fin d), (PlaceLocalRing.expansion h.le p (x j)).toMvPowerSeries i)
  let z' : Fin (d+1) → MvPowerSeries (Fin (d+1)) ℂ :=
    Fin.cons (∏ i : Fin (d + 1), (PlaceLocalRing.expansion h.le p y).toMvPowerSeries i)
      (fun j => ∑ i : Fin (d + 1), (PlaceLocalRing.expansion h.le p (x j)).toMvPowerSeries i)
  let T := (MvPowerSeries.renameEquiv ℂ e.symm).toAlgHom
  have hinj : Function.Injective (MvPolynomial.aeval (R := ℂ) z) :=
    mixed_regular_aeval_injective h p x y hx hy
  have heq : MvPolynomial.aeval z' =
      T.comp ((MvPolynomial.aeval z).comp (MvPolynomial.renameEquiv ℂ e).toAlgHom) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [MvPolynomial.aeval_X, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    change z' i = T (MvPolynomial.aeval z (MvPolynomial.rename e (MvPolynomial.X i)))
    rw [MvPolynomial.rename_X, MvPolynomial.aeval_X]
    have hT (f : PowerSeries ℂ) (j : Option (Fin d)) :
        T (f.toMvPowerSeries j) = f.toMvPowerSeries (e.symm j) :=
      MvPowerSeries.rename_toMvPowerSeries e.symm j f
    cases i using Fin.cases with
    | zero =>
      change (∏ i : Fin (d+1), _) = T (∏ i : Option (Fin d), _)
      rw [map_prod]
      simp_rw [hT]
      exact (Equiv.prod_comp e.symm _).symm
    | succ i =>
      change (∑ k : Fin (d+1), _) = T (∑ k : Option (Fin d), _)
      rw [map_sum]
      simp_rw [hT]
      exact (Equiv.sum_comp e.symm _).symm
  change Function.Injective (MvPolynomial.aeval z')
  rw [heq]
  exact (MvPowerSeries.renameEquiv ℂ e.symm).injective.comp
    (hinj.comp (MvPolynomial.renameEquiv ℂ e).injective)

end

end PiClose
