import MarksTranslate

namespace PiClose

open scoped BigOperators
open OAI OAI.PiExponent
open CurveValuationCenter CurveContactFamily CurveContactSum WeightedPolynomialPole PolynomialPoleBound

noncomputable section

namespace MarksCurve

variable {E : Type*} [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]
variable {m K : ℕ} (C : MarksCurve E m K)

local notation "Place" => NormalizedPlace ℂ E

theorem singleCentre_coordinate_contact (hy : C.z 0 = 1)
    (w v : Fin (m + 1) → ℚ) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (j : Fin K) (hj : ∀ p : C.places, C.centre p = j)
    (i : Fin m) (hi : C.x i ≠ algebraMap ℂ E (C.c j i)) :
    v i.succ * C.contactMass v ≤ w i.succ * C.delta w := by
  let f := C.translatedX (C.c j) i
  have hf : (f : E) ≠ 0 := sub_ne_zero.mpr hi
  let z := coordinateOrderDivisor C.finiteParameter (f : E)
  let μ (p : Place) := (CurveContactFamily.contact
    C.residueIntegral C.finiteParameter C.z C.c C.hz v p : ℝ)
  have hz : z.sum (fun _ n => n) = 0 :=
    coordinateOrderDivisor_degree_zero C.finiteParameter (f : E)
  have hlocal (p : Place) (hp : p ∈ C.places) : (v i.succ : ℝ) * μ p ≤ (z p : ℝ) := by
    let P : C.places := ⟨p, hp⟩
    let F := markedExpansion C.places C.trdeg.le P f
    have hF : F ≠ 0 := by
      intro he
      apply hf
      have he' := PlaceLocalRing.expansion_injective C.trdeg.le p
        (he.trans (map_zero (PlaceLocalRing.expansion C.trdeg.le p)).symm)
      exact congrArg (fun g : PlaceValuationRing.ring p => (g : E)) he'
    have hjp := hj P
    have hjet : C.jet P i.succ = F := by
      rw [C.jet_succ_of_y_eq_one hy (C.c j) P i, hjp, sub_self, map_zero, sub_zero]
      rfl
    have ho : (F.order.toNat : ℤ) = coordinateOrder p.valuation (f : E) :=
      expansion_order_toNat C.places C.trdeg.le P f hf
    have horder : (C.jet P i.succ).order = (F.order.toNat : ℕ∞) := by
      rw [hjet]
      exact (PowerSeries.coe_toNat_order hF).symm
    have hbound := C.jet_order v hv P i.succ F.order.toNat horder
    have hbq : v i.succ * C.mu v P ≤ (coordinateOrder p.valuation (f : E) : ℚ) := by
      have ho' := congrArg (fun k : ℤ => (k : ℚ)) ho
      push_cast at ho'
      rw [mul_comm, ← ho']
      exact hbound
    dsimp only [μ, z]
    rw [coordinateOrderDivisor_apply]
    exact_mod_cast hbq
  have hglobal (p : Place) : -(w i.succ : ℝ) * (C.divisor w p : ℝ) ≤ (z p : ℝ) := by
    have hh := C.translatedX_poleBound w hw (C.c j) i p
    change _ ≤ realValuation p.valuation (f : E) at hh
    rw [realValuation_of_ne_zero _ _ hf] at hh
    exact WithTop.coe_le_coe.mp (by simpa only [z, coordinateOrderDivisor_apply] using hh)
  have h' := contact_sum_le_of_principal_sum z (C.divisor w) hz (C.divisor_nonneg w)
    C.places μ (w i.succ : ℝ) (v i.succ : ℝ) (by exact_mod_cast (hw i.succ).le) hlocal hglobal
  have hc := C.contactMass_eq_contact_sum v
  change (C.contactMass v : ℝ) = ∑ p ∈ C.places, μ p at hc
  rw [← hc] at h'
  have hd : (C.delta w : ℝ) = (C.divisor w).sum (fun _ n => (n : ℝ)) := by
    unfold delta Finsupp.sum
    exact Rat.cast_sum _ _
  rw [← hd] at h'
  exact_mod_cast h'

theorem ordinary_gap_of_constant_coordinate (hy : C.z 0 = 1)
    (w v : Fin (m + 1) → ℚ) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (hcinj : ∀ i, Function.Injective (fun j => C.c j i))
    (i₀ : Fin m) (a : ℂ) (hconst : C.x i₀ = algebraMap ℂ E a)
    (β : ℚ) (hβ : ∀ i : Fin m, β * w i.succ ≤ v i.succ) :
    β * C.contactMass v ≤ C.delta w := by
  by_contra! h
  obtain ⟨p, hp⟩ := C.nonempty_of_excess w v β h
  let j := C.centre ⟨p, hp⟩
  have hcent (q : C.places) : C.centre q = j :=
    C.centres_eq_of_constant hcinj i₀ a hconst q ⟨p, hp⟩
  have hne := CurveContactFamily.nonconstant C.z (C.c j) C.hz
  obtain ⟨i, hi⟩ := hne
  cases i using Fin.cases with
  | zero => exact hi (by simp [hy])
  | succ i =>
    have hm : 0 ≤ C.contactMass v := Finset.sum_nonneg (fun q _ => (C.mu_pos v hv q).le)
    have hsum := C.singleCentre_coordinate_contact hy w v hw hv j hcent i hi
    apply (not_lt_of_ge ?_) h
    apply (mul_le_mul_iff_left₀ (hw i.succ)).mp
    calc
      (β * C.contactMass v) * w i.succ = (β * w i.succ) * C.contactMass v := by ring
      _ ≤ v i.succ * C.contactMass v := mul_le_mul_of_nonneg_right (hβ i) hm
      _ ≤ C.delta w * w i.succ := by simpa only [mul_comm] using hsum

#print axioms jet_order
#print axioms translatedZ_divisor
#print axioms gap_iff_OAI
#print axioms ordinary_gap_of_constant_coordinate

end MarksCurve

end

end PiClose

