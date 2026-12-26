import BlowupOrdinary
import OAI.NumberTheory.PiExponent.Approximation.ApproximationCenters

namespace PiClose

open OAI OAI.PiExponent

theorem blowup_jetCentres_injective {m K : ℕ} (hm : 0 < m) (a : Fin m → ℂ)
    (ha : ∀ i, a i ≠ 0) : Function.Injective (jetCentres (K := K) a) := by
  intro i j h
  let k : Fin m := ⟨0, hm⟩
  have he : (i.val : ℂ) * a k = (j.val : ℂ) * a k := congrFun h k
  exact Fin.ext (by exact_mod_cast mul_right_cancel₀ (ha k) he)

theorem blowupFibreCurveGap_of_weighted_fibre {m K : ℕ} {w v : Fin m → ℚ}
    {c : Fin K → Fin m → ℂ} {β : ℝ}
    (hgap : ∀ (E : Type) [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]
      (x : Fin m → E)
      (hgen : IntermediateField.adjoin ℂ (Set.range (CurveContactFamily.fibre x)) = ⊤)
      (ht : Algebra.trdeg ℂ E = 1),
      β * blowupContactSum (CurveContactFamily.fibre x) c (Fin.cons 1 v) ht
          (CurveInequality.nonconstant_coordinates (CurveContactFamily.fibre x) hgen ht) ≤
        CurveContactSum.weightedDegree (CurveParameterFinite.finite_over_every_parameter ℂ E ht)
          (CurveContactFamily.fibre x) (Fin.cons 1 w)) :
    BlowupFibreCurveGap w v c β := by
  intro E _ _ _ x hg ht
  have h := hgap E x hg ht
  have he := FibreContact.weightedDegree_one
    (CurveParameterFinite.finite_over_every_parameter ℂ E ht) (Fin.cons 1 w) x
  exact h.trans_eq he

#print axioms blowup_jetCentres_injective
#print axioms blowupFibreCurveGap_of_weighted_fibre

end PiClose
