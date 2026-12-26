import JetsCurveZero
import JetsDifferentials
import JetsSeparatedSeries
import Mathlib.RingTheory.LaurentSeries

namespace PiClose

set_option maxHeartbeats 600000

open scoped TensorProduct LaurentSeries PowerSeries Polynomial nonZeroDivisors
open KaehlerDifferential OAI OAI.PiExponent CurveValuationCenter

noncomputable section

theorem derivation_ext_formallyEtale
    {𝕜 R S M : Type*} [CommRing 𝕜] [CommRing R] [CommRing S]
    [AddCommGroup M] [Module 𝕜 M] [Module R M] [Module S M]
    [Algebra 𝕜 R] [Algebra 𝕜 S] [Algebra R S] [IsScalarTower 𝕜 R S]
    [IsScalarTower 𝕜 S M] [IsScalarTower 𝕜 R M] [IsScalarTower R S M]
    [Algebra.FormallyEtale R S] (D₁ D₂ : Derivation 𝕜 S M)
    (h : ∀ x : R, D₁ (algebraMap R S x) = D₂ (algebraMap R S x)) : D₁ = D₂ := by
  let e := tensorKaehlerEquivOfFormallyEtale 𝕜 R S
  have hmap : D₁.liftKaehlerDifferential.comp e.toLinearMap =
      D₂.liftKaehlerDifferential.comp e.toLinearMap := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hω (ω : Ω[R⁄𝕜]) : ∀ s,
        D₁.liftKaehlerDifferential (e (s ⊗ₜ ω)) =
          D₂.liftKaehlerDifferential (e (s ⊗ₜ ω)) := by
      have hm : ω ∈ Submodule.span R (Set.range (D 𝕜 R)) := by
        rw [span_range_derivation]
        trivial
      induction hm using Submodule.span_induction with
      | mem ω hω =>
        obtain ⟨x, rfl⟩ := hω
        intro s
        simp [e, tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, h]
      | zero => simp
      | add x y _ _ hx hy =>
        intro s
        simp [TensorProduct.tmul_add, hx s, hy s]
      | smul r ω hω ih =>
        intro s
        rw [← TensorProduct.smul_tmul]
        exact ih _
    induction z using TensorProduct.inductionOn with
    | tmul s ω => exact hω ω s
    | add x y hx hy => simp [hx, hy]
  ext x
  have heq := LinearMap.congr_fun hmap (e.symm (D 𝕜 S x))
  simpa [e] using heq

variable {E : Type*} [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]

local notation "Place" => NormalizedPlace ℂ E

local instance : @IsScalarTower ℂ (PowerSeries ℂ) ℂ⸨X⸩
    (inferInstance : Algebra ℂ (PowerSeries ℂ)).toSMul
    (inferInstance : Algebra (PowerSeries ℂ) ℂ⸨X⸩).toSMul
    (inferInstance : Algebra ℂ ℂ⸨X⸩).toSMul :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

local instance (priority := 2000) : Module ℂ ℂ⸨X⸩ :=
  (inferInstance : Algebra ℂ ℂ⸨X⸩).toModule

def branchLaurent (h : Algebra.trdeg ℂ E ≤ 1) (p : Place) : E →ₐ[ℂ] ℂ⸨X⸩ :=
  IsFractionRing.liftAlgHom (A := PlaceValuationRing.ring p) (K := E)
    (g := (IsScalarTower.toAlgHom ℂ (PowerSeries ℂ) ℂ⸨X⸩).comp (PlaceLocalRing.expansion h p))
    ((HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)).comp
      (PlaceLocalRing.expansion_injective h p))

theorem branchLaurent_regular (h : Algebra.trdeg ℂ E ≤ 1) (p : Place)
    (x : PlaceValuationRing.ring p) :
    branchLaurent h p (x : E) =
      algebraMap (PowerSeries ℂ) ℂ⸨X⸩ (PlaceLocalRing.expansion h p x) := by
  change branchLaurent h p (algebraMap (PlaceValuationRing.ring p) E x) = _
  let g := (IsScalarTower.toAlgHom ℂ (PowerSeries ℂ) ℂ⸨X⸩).comp (PlaceLocalRing.expansion h p)
  have hg : Function.Injective g :=
    (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)).comp
      (PlaceLocalRing.expansion_injective h p)
  exact IsFractionRing.lift_algebraMap (g := g.toRingHom) hg x

def laurentDerivation : Derivation ℂ ℂ⸨X⸩ ℂ⸨X⸩ := by
  let : Algebra.FormallyEtale (PowerSeries ℂ) ℂ⸨X⸩ :=
    Algebra.FormallyEtale.of_isLocalization ((PowerSeries ℂ)⁰)
  exact extendDerivation (R := ℂ) (S := PowerSeries ℂ) (T := ℂ⸨X⸩) PowerSeries.derivative

theorem laurentDerivation_regular (x : PowerSeries ℂ) :
    laurentDerivation (algebraMap (PowerSeries ℂ) ℂ⸨X⸩ x) =
      algebraMap (PowerSeries ℂ) ℂ⸨X⸩ (PowerSeries.derivative x) := by
  let : Algebra.FormallyEtale (PowerSeries ℂ) ℂ⸨X⸩ :=
    Algebra.FormallyEtale.of_isLocalization ((PowerSeries ℂ)⁰)
  exact extendDerivation_algebraMap (R := ℂ) (T := ℂ⸨X⸩) PowerSeries.derivative x

theorem derivation_ext_curve_parameter
    {𝕜 F M : Type*} [Field 𝕜] [CharZero 𝕜] [Field F] [Algebra 𝕜 F]
    [AddCommGroup M] [Module F M] [Module 𝕜 M] [IsScalarTower 𝕜 F M]
    (t : F) (ht : Transcendental 𝕜 t)
    [FiniteDimensional (IntermediateField.adjoin 𝕜 {t}) F]
    (D₁ D₂ : Derivation 𝕜 F M) (h : D₁ t = D₂ t) : D₁ = D₂ := by
  let := CurveZeroPole.parameterAlgebra t ht
  let := CurveZeroPole.parameter_scalarTower t ht
  let := CurveZeroPole.parameter_finite t ht
  let : Algebra.FormallyEtale (RatFunc 𝕜) F :=
    Algebra.FormallyEtale.of_isSeparable (RatFunc 𝕜) F
  let : Module (RatFunc 𝕜) M := Module.compHom M (algebraMap (RatFunc 𝕜) F)
  let : IsScalarTower (RatFunc 𝕜) F M := IsScalarTower.of_compHom _ _ _
  let : IsScalarTower 𝕜 (RatFunc 𝕜) M := IsScalarTower.to₁₂₄ 𝕜 (RatFunc 𝕜) F M
  apply derivation_ext_formallyEtale (R := RatFunc 𝕜) D₁ D₂
  let : Algebra.FormallyEtale 𝕜[X] (RatFunc 𝕜) :=
    Algebra.FormallyEtale.of_isLocalization (𝕜[X]⁰)
  let : Module 𝕜[X] M := Module.compHom M (algebraMap 𝕜[X] (RatFunc 𝕜))
  let : IsScalarTower 𝕜[X] (RatFunc 𝕜) M := IsScalarTower.of_compHom _ _ _
  let : IsScalarTower 𝕜 𝕜[X] M := IsScalarTower.to₁₂₄ 𝕜 𝕜[X] (RatFunc 𝕜) M
  have heq : D₁.compAlgebraMap (RatFunc 𝕜) = D₂.compAlgebraMap (RatFunc 𝕜) := by
    apply derivation_ext_formallyEtale (R := 𝕜[X])
    intro p
    simp only [Derivation.compAlgebraMap_apply]
    have hp : algebraMap (RatFunc 𝕜) F (algebraMap 𝕜[X] (RatFunc 𝕜) p) =
        Polynomial.aeval t p := CurveZeroPole.parameterPolynomialAlgebra_map t ht p
    rw [hp, D₁.comp_aeval_eq, D₂.comp_aeval_eq, h]
  intro q
  exact DFunLike.congr_fun heq q

theorem const_of_zero_powerSeries_derivative {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (x : PowerSeries 𝕜) (hx : PowerSeries.derivative x = 0) :
    x = PowerSeries.C (PowerSeries.constantCoeff x) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp
  | succ n =>
    have hn := congrArg (PowerSeries.coeff n) hx
    rw [PowerSeries.coeff_derivative, map_zero] at hn
    have hzero := (mul_eq_zero.mp hn).resolve_right (Nat.cast_add_one_ne_zero n)
    simp [hzero]

theorem regular_expansion_derivative_eq_zero_constant
    (h : Algebra.trdeg ℂ E ≤ 1) (p : Place) (x : PlaceValuationRing.ring p)
    (hx : PowerSeries.derivative (PlaceLocalRing.expansion h p x) = 0) :
    ∃ c : ℂ, algebraMap ℂ E c = (x : E) := by
  let c := PowerSeries.constantCoeff (PlaceLocalRing.expansion h p x)
  have heq : PlaceLocalRing.expansion h p x = PowerSeries.C c :=
    const_of_zero_powerSeries_derivative _ hx
  have hc : x = algebraMap ℂ (PlaceValuationRing.ring p) c :=
    PlaceLocalRing.expansion_injective h p (heq.trans ((PlaceLocalRing.expansion h p).commutes c).symm)
  exact ⟨c, congrArg (fun f : PlaceValuationRing.ring p => (f : E)) hc.symm⟩

/-- The logarithmic differential of a nonconstant unit stays independent of
exact differentials after passage to a completed branch. -/
theorem branch_log_derivative_ne_exact
    (h : Algebra.trdeg ℂ E = 1) (p : Place)
    (x : PlaceValuationRing.ring p) (y : (PlaceValuationRing.ring p)ˣ)
    (hy : ∀ c : ℂ, algebraMap ℂ E c ≠ ((y : PlaceValuationRing.ring p) : E)) :
    PowerSeries.derivative (PlaceLocalRing.expansion h.le p x) ≠
      PowerSeries.derivative (PlaceLocalRing.expansion h.le p y) *
        PlaceLocalRing.expansion h.le p (↑y⁻¹ : PlaceValuationRing.ring p) := by
  intro hrel
  let L := LaurentSeries ℂ
  let ϕ := branchLaurent h.le p
  let t : E := ((y : PlaceValuationRing.ring p) : E)
  have ht : Transcendental ℂ t := by
    intro hta
    obtain ⟨c, hc⟩ := CurveContactSum.exists_constant_of_isAlgebraic t hta
    exact hy c hc
  have hfinite := CurveParameterFinite.finite_over_every_parameter ℂ E h t ht
  let : Algebra E L := ϕ.toRingHom.toAlgebra
  let : Module E L := (inferInstance : Algebra E L).toModule
  let : @IsScalarTower ℂ E L
      (inferInstance : Algebra ℂ E).toSMul
      (inferInstance : Algebra E L).toSMul
      (inferInstance : Algebra ℂ L).toSMul :=
    IsScalarTower.of_algebraMap_eq fun c => (ϕ.commutes c).symm
  let δ : Derivation ℂ E L := laurentDerivation.compAlgebraMap E
  have hδreg (z : PlaceValuationRing.ring p) :
      δ (z : E) = algebraMap (PowerSeries ℂ) L
        (PowerSeries.derivative (PlaceLocalRing.expansion h.le p z)) := by
    change laurentDerivation (ϕ (z : E)) = _
    rw [branchLaurent_regular, laurentDerivation_regular]
  have hδt : δ t ≠ 0 := by
    rw [hδreg (y : PlaceValuationRing.ring p)]
    intro hz
    have hz' := (map_eq_zero_iff _ (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ))).mp hz
    obtain ⟨c, hc⟩ := regular_expansion_derivative_eq_zero_constant h.le p _ hz'
    exact hy c hc
  let := CurveZeroPole.parameterAlgebra t ht
  let := CurveZeroPole.parameter_scalarTower t ht
  let := CurveZeroPole.parameter_finite t ht
  let : Algebra.FormallyEtale (RatFunc ℂ) E :=
    Algebra.FormallyEtale.of_isSeparable (RatFunc ℂ) E
  let δ₀ : Derivation ℂ E E := extendDerivation ratFuncDerivative
  have hδ₀ (q : RatFunc ℂ) : δ₀ (algebraMap (RatFunc ℂ) E q) =
      algebraMap (RatFunc ℂ) E (ratFuncDerivative q) :=
    extendDerivation_algebraMap ratFuncDerivative q
  have htX : algebraMap (RatFunc ℂ) E RatFunc.X = t :=
    CurveZeroPole.parameterEmbedding_X t ht
  have hd₀ : δ₀ t = 1 := by rw [← htX, hδ₀, ratFuncDerivative_X, map_one]
  let ell : E →ₗ[E] L :=
    { toFun := fun e => ϕ e * δ t
      map_add' := fun x y => by simp [add_mul]
      map_smul' := fun c x => by
        change ϕ (c * x) * δ t = ϕ c * (ϕ x * δ t)
        rw [map_mul, mul_assoc] }
  have hδ : δ = ell.compDer δ₀ := by
    apply derivation_ext_curve_parameter t ht
    change δ t = ϕ (δ₀ t) * δ t
    rw [hd₀, map_one, one_mul]
  have hinv : ϕ ((↑y⁻¹ : PlaceValuationRing.ring p) : E) = (ϕ t)⁻¹ := by
    have hunit : ((↑y⁻¹ : PlaceValuationRing.ring p) : E) = t⁻¹ := by
      have hx := congrArg (fun a : PlaceValuationRing.ring p => (a : E)) (Units.inv_mul y)
      exact eq_inv_of_mul_eq_one_left hx
    rw [hunit, map_inv₀]
  have hrel' : δ (x : E) = δ t * (ϕ t)⁻¹ := by
    rw [hδreg x, hδreg (y : PlaceValuationRing.ring p), hrel, map_mul, ← hinv,
      branchLaurent_regular]
  have hbase : δ₀ (x : E) = t⁻¹ := by
    apply ϕ.injective
    rw [map_inv₀]
    have happly : δ (x : E) = ϕ (δ₀ (x : E)) * δ t := DFunLike.congr_fun hδ _
    exact mul_right_cancel₀ hδt (happly.symm.trans (hrel'.trans (mul_comm _ _)))
  have hx := finite_extension_derivation_ne_simple_pole ratFuncDerivative δ₀
    ratFuncDerivative_X hδ₀ (x : E) (c := (1 : ℂ)) one_ne_zero
  apply hx
  simpa only [map_div₀, map_one, one_div, map_inv₀, htX] using hbase

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem derivative_expansion_sum
    (h : Algebra.trdeg ℂ E ≤ 1) (p : Place)
    (x : ι → PlaceValuationRing.ring p) (a : ι → ℂ) :
    PowerSeries.derivative (PlaceLocalRing.expansion h p (∑ i, a i • x i)) =
      ∑ i, a i • PowerSeries.derivative (PlaceLocalRing.expansion h p (x i)) := by
  let D := (PowerSeries.derivative : Derivation ℂ (PowerSeries ℂ) (PowerSeries ℂ)).toLinearMap
  change D (PlaceLocalRing.expansion h p (∑ i, a i • x i)) = _
  simp only [map_sum, map_smul]
  rfl

omit [DecidableEq ι] in
theorem additive_regular_differential_independence
    (h : Algebra.trdeg ℂ E ≤ 1) (p : Place)
    (x : ι → PlaceValuationRing.ring p)
    (hx : ∀ a : ι → ℂ, (∃ c : ℂ, algebraMap ℂ E c = ∑ i, a i • (x i : E)) →
      ∀ i, a i = 0) :
    LinearIndependent ℂ
      (fun j => PowerSeries.derivative (PlaceLocalRing.expansion h p (x j))) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  rw [← derivative_expansion_sum] at ha
  obtain ⟨c, hc⟩ := regular_expansion_derivative_eq_zero_constant h p _ ha
  refine hx a ⟨c, hc.trans ?_⟩
  change IsScalarTower.toAlgHom ℂ (PlaceValuationRing.ring p) E (∑ i, a i • x i) = _
  simp

omit [DecidableEq ι] in
theorem mixed_regular_differential_independence
    (h : Algebra.trdeg ℂ E = 1) (p : Place)
    (x : ι → PlaceValuationRing.ring p) (y : (PlaceValuationRing.ring p)ˣ)
    (hx : ∀ a : ι → ℂ, (∃ c : ℂ, algebraMap ℂ E c = ∑ i, a i • (x i : E)) →
      ∀ i, a i = 0)
    (hy : ∀ c : ℂ, algebraMap ℂ E c ≠ ((y : PlaceValuationRing.ring p) : E)) :
    LinearIndependent ℂ (fun j : Option ι => j.elim
      (PowerSeries.derivative (PlaceLocalRing.expansion h.le p y) *
        PlaceLocalRing.expansion h.le p (↑y⁻¹ : PlaceValuationRing.ring p))
      (fun j => PowerSeries.derivative (PlaceLocalRing.expansion h.le p (x j)))) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  let logY := PowerSeries.derivative (PlaceLocalRing.expansion h.le p y) *
    PlaceLocalRing.expansion h.le p (↑y⁻¹ : PlaceValuationRing.ring p)
  let u := ∑ i, a (some i) • x i
  rw [Fintype.sum_option] at ha
  change a none • logY + ∑ i, a (some i) • PowerSeries.derivative
    (PlaceLocalRing.expansion h.le p (x i)) = 0 at ha
  rw [← derivative_expansion_sum] at ha
  have ha0 : a none = 0 := by
    by_contra hn
    apply branch_log_derivative_ne_exact h p ((-(a none)⁻¹ : ℂ) • u) y hy
    let D := (PowerSeries.derivative : Derivation ℂ (PowerSeries ℂ) (PowerSeries ℂ)).toLinearMap
    change D ((PlaceLocalRing.expansion h.le p) ((-(a none)⁻¹ : ℂ) • u)) = logY
    rw [map_smul, map_smul]
    have hu : D (PlaceLocalRing.expansion h.le p u) = -(a none • logY) :=
      eq_neg_of_add_eq_zero_right ha
    rw [hu, smul_neg, smul_smul, neg_mul, inv_mul_cancel₀ hn, neg_smul, one_smul, neg_neg]
  rw [ha0, zero_smul, zero_add, derivative_expansion_sum] at ha
  have hrest := Fintype.linearIndependent_iff.mp
    (additive_regular_differential_independence h.le p x hx) _ ha
  intro i
  cases i with
  | none => exact ha0
  | some i => exact hrest i

theorem additive_regular_aeval_injective
    (h : Algebra.trdeg ℂ E ≤ 1) (p : Place)
    (x : ι → PlaceValuationRing.ring p)
    (hx : ∀ a : ι → ℂ, (∃ c : ℂ, algebraMap ℂ E c = ∑ i, a i • (x i : E)) →
      ∀ i, a i = 0) :
    Function.Injective (MvPolynomial.aeval (R := ℂ)
      (fun j => ∑ i : ι, (PlaceLocalRing.expansion h p (x j)).toMvPowerSeries i)) :=
  additive_branch_aeval_injective _ (additive_regular_differential_independence h p x hx)

theorem mixed_regular_aeval_injective
    (h : Algebra.trdeg ℂ E = 1) (p : Place)
    (x : ι → PlaceValuationRing.ring p) (y : (PlaceValuationRing.ring p)ˣ)
    (hx : ∀ a : ι → ℂ, (∃ c : ℂ, algebraMap ℂ E c = ∑ i, a i • (x i : E)) →
      ∀ i, a i = 0)
    (hy : ∀ c : ℂ, algebraMap ℂ E c ≠ ((y : PlaceValuationRing.ring p) : E)) :
    Function.Injective (MvPolynomial.aeval (R := ℂ) (fun j : Option ι =>
      j.elim (∏ i : Option ι, (PlaceLocalRing.expansion h.le p y).toMvPowerSeries i)
        (fun j => ∑ i : Option ι, (PlaceLocalRing.expansion h.le p (x j)).toMvPowerSeries i))) :=
  mixed_branch_aeval_injective _ (Units.map (PlaceLocalRing.expansion h.le p).toMonoidHom y)
    (mixed_regular_differential_independence h p x y hx hy)

end

end PiClose
