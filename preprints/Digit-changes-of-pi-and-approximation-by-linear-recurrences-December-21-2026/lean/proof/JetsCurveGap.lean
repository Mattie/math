import AssemblyCurve
import BlowupInterface
import MarksFibre

namespace PiClose

open scoped BigOperators
open OAI OAI.PiExponent

noncomputable section

variable {E : Type*} [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]
variable {m K : ℕ} {a : Fin m → ℂ} {x u : Fin m → ℚ} {w κ c β : ℚ}

theorem productDegreeWeight_pos (h : ProductGap m K x u c) (hw : 0 < w) :
    ∀ i, 0 < (Fin.cons w x : Fin (m+1) → ℚ) i := by
  intro i
  cases i using Fin.cases with
  | zero => exact hw
  | succ i => exact h.weight_pos i

namespace MarksCurve

variable (C : MarksCurve E m K) (p₀ : C.places)

theorem additive_gap_of_active (hj : C.c = jetCentres a)
    (h : ProductGap m K x u c) (hβ : BasesOrdinaryBeta m K u c β)
    (hy : C.z 0 = 1) (hm : 0 < m) (hX : ∀ i, C.productX p₀ i ≠ 0)
    (hw : 0 < w) (hκ : 0 < κ) :
    β * C.contactMass (productJetWeight κ x u) ≤ C.delta (Fin.cons w x) := by
  let S := C.productBases p₀
  obtain ⟨N, hN, P, hP, hdegree, hvan⟩ :=
    C.ordinary_auxiliary_contact p₀ S hj h hβ hy hm hX hκ
  exact C.contact_of_product_auxiliary p₀ (C.ordinaryProductCoordinate p₀ S)
    (Fin.cons w x) (productJetWeight κ x u) (productJetWeight_pos hκ h)
    (fun j => x (S.lowIndex j)) (C.ordinaryProductCoordinate_budget p₀ S _
      (productDegreeWeight_pos h hw))
    (C.ordinaryProductCoordinate_aeval_injective p₀ S p₀) β N hN P hP hdegree hvan

theorem mixed_gap_of_nonconstant (p₀ : C.places) (hj : C.c = jetCentres a)
    (h : ProductGap m K x u c) (hf : ProductFullVolume m K x u w κ c)
    (hβ : BasesFullBeta m K u w κ c β)
    (hy : ∀ b : ℂ, algebraMap ℂ E b ≠ C.z 0) :
    β * C.contactMass (productJetWeight κ x u) ≤ C.delta (Fin.cons w x) := by
  let S := C.productBases p₀
  obtain ⟨N, hN, P, hP, hdegree, hvan⟩ :=
    C.full_auxiliary_contact p₀ S hj h hf hβ
  exact C.contact_of_product_auxiliary p₀ (C.fullProductCoordinate p₀ S)
    (Fin.cons w x) (productJetWeight κ x u) (productJetWeight_pos hf.κ_pos h)
    (Fin.cons (((S.dim+1 : ℕ) : ℚ) * w) (fun j => x (S.lowIndex j)))
    (C.fullProductCoordinate_budget p₀ S _ (productDegreeWeight_pos h hf.w_pos))
    (C.fullProductCoordinate_aeval_injective p₀ S p₀ hy) β N hN P hP hdegree hvan

theorem ordinary_product_gap (hj : C.c = jetCentres a) (ha : ∀ i, a i ≠ 0)
    (h : ProductGap m K x u c) (hβ : BasesOrdinaryBeta m K u c β)
    (hy : C.z 0 = 1) (hm : 0 < m) (hw : 0 < w) (hκ : 0 < κ) :
    β * C.contactMass (productJetWeight κ x u) ≤ C.delta (Fin.cons w x) := by
  classical
  let W : Fin (m+1) → ℚ := Fin.cons w x
  let V := productJetWeight κ x u
  by_contra! hex
  obtain ⟨p, hp⟩ := C.nonempty_of_excess W V β hex
  let p₀ : C.places := ⟨p, hp⟩
  by_cases hX : ∀ i, C.productX p₀ i ≠ 0
  · exact (not_lt_of_ge (C.additive_gap_of_active p₀ hj h hβ hy hm hX hw hκ)) hex
  · push Not at hX
    obtain ⟨i, hi⟩ := hX
    have hcinj (i : Fin m) : Function.Injective (fun j => C.c j i) := by
      intro q j heq
      rw [hj] at heq
      exact Fin.ext (by exact_mod_cast mul_right_cancel₀ (ha i) heq)
    have hconst : C.x i = algebraMap ℂ E (C.c (C.centre p₀) i) := sub_eq_zero.mp hi
    have hweight (i : Fin m) : β * W i.succ ≤ V i.succ :=
      mul_le_mul_of_nonneg_right (hβ.le_u i) (h.weight_pos i).le
    exact (not_lt_of_ge
      (C.ordinary_gap_of_constant_coordinate hy W V (productDegreeWeight_pos h hw)
        (productJetWeight_pos hκ h) hcinj i _ hconst β hweight)) hex

theorem full_product_gap (hj : C.c = jetCentres a) (ha : ∀ i, a i ≠ 0)
    (h : ProductGap m K x u c) (hf : ProductFullVolume m K x u w κ c)
    (hβ : BasesFullBeta m K u w κ c β) (hm : 0 < m) :
    β * C.contactMass (productJetWeight κ x u) ≤ C.delta (Fin.cons w x) := by
  classical
  by_contra! hex
  obtain ⟨p, hp⟩ := C.nonempty_of_excess (Fin.cons w x) (productJetWeight κ x u) β hex
  by_cases hy : ∀ b : ℂ, algebraMap ℂ E b ≠ C.z 0
  · exact (not_lt_of_ge (C.mixed_gap_of_nonconstant ⟨p, hp⟩ hj h hf hβ hy)) hex
  · push Not at hy
    obtain ⟨b, hb⟩ := hy
    have hs := C.y_eq_one_of_constant ⟨p, hp⟩ b hb.symm
    exact (not_lt_of_ge (C.ordinary_product_gap hj ha h hβ.toBasesOrdinaryBeta hs hm hf.w_pos
      hf.κ_pos)) hex

end MarksCurve

theorem blowup_ordinary_product_gap (hm : 0 < m) (a : Fin m → ℂ) (ha : ∀ i, a i ≠ 0)
    (h : ProductGap m K x u c) (hβ : BasesOrdinaryBeta m K u c β) :
    BlowupFibreCurveGap x (fun i => u i * x i) (jetCentres (K := K) a) β := by
  apply blowupFibreCurveGap_of_weighted_fibre
  intro E _ _ _ y hy ht
  let C := MarksCurve.ofCoordinates ht (CurveContactFamily.fibre y) (jetCentres (K := K) a) hy
  exact (C.gap_iff_OAI (Fin.cons 1 x) (productJetWeight 1 x u) β).mp
    (C.ordinary_product_gap rfl ha h hβ rfl hm zero_lt_one zero_lt_one)

theorem blowup_full_product_gap (hm : 0 < m) (a : Fin m → ℂ) (ha : ∀ i, a i ≠ 0)
    (h : ProductGap m K x u c) (hf : ProductFullVolume m K x u w κ c)
    (hβ : BasesFullBeta m K u w κ c β) :
    BlowupCurveGap (Fin.cons w x) (productJetWeight κ x u) (jetCentres (K := K) a) β := by
  intro E _ _ _ z hgen ht
  let C := MarksCurve.ofCoordinates ht z (jetCentres (K := K) a) hgen
  exact (C.gap_iff_OAI (Fin.cons w x) (productJetWeight κ x u) β).mp
    (C.full_product_gap rfl ha h hf hβ hm)

end

end PiClose
