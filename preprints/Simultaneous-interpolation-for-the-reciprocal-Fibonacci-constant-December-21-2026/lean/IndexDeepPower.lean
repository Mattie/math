module

public import IndexEndTriple
public import IndexMixedIndex

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame
variable {p e d : ℕ}

/-- Two powers are needed for the two eighth-slope factors preceding the
last crossing, in addition to a possible cubic and the final index. -/
abbrev IndexDeepRing (p e d : ℕ) := IndexRootRing p (2*(2*(2*e))) d
def indexDeepOne (p e d : ℕ) : IndexDeepRing p e d →+* IndexRootRing p e d :=
  indexMoreReduce p _ _ d (by omega)
def indexDeepFour (p e d : ℕ) : IndexDeepRing p e d →+* IndexMoreRing p e d :=
  indexLiftReduce p (2*(2*e)) d

theorem indexDeepOne_eq (p e d : ℕ) :
    indexDeepOne p e d = (indexMoreOne p e d).comp (indexDeepFour p e d) := by
  unfold indexDeepOne indexDeepFour indexMoreOne
  rw [← indexMoreReduce_double _ _ _ (by omega),indexMoreReduce_comp]

theorem indexDeepOne_unit {x : IndexDeepRing p e d}
    (hx : IsUnit (indexDeepOne p e d x)) : IsUnit x := by
  rw [indexDeepOne_eq,RingHom.comp_apply] at hx
  exact indexLiftReduce_unit (indexMoreOne_unit _ hx)

theorem indexDeep_lift (G : Packed.O[X]) (j : Gates.IndexLabel)
    (x : IndexMoreRing p e d)
    (hx : indexMoreOne p e d x = (indexRootPoint p e d j.1 j.2 : IndexRootRing p e d))
    (hg : G.eval₂ (indexRootReduce p (2*(2*e)) d) x = 0)
    (hd : IsUnit (G.derivative.eval₂ (indexRootReduce p e d)
      (indexRootPoint p e d j.1 j.2 : IndexRootRing p e d))) :
    ∃ y : IndexDeepRing p e d, indexDeepFour p e d y = x ∧
      indexDeepOne p e d y = (indexRootPoint p e d j.1 j.2 : IndexRootRing p e d) ∧
      G.eval₂ (indexRootReduce p (2*(2*(2*e))) d) y = 0 := by
  have hD : IsUnit (G.derivative.eval₂ (indexRootReduce p (2*(2*e)) d) x) := by
    apply indexMoreOne_unit
    unfold indexMoreOne at hx ⊢
    rwa [indexMoreReduce_eval,hx]
  obtain ⟨y,hy,hgy⟩ := indexLift_simple G x hg hD
  refine ⟨y,hy,?_,hgy⟩
  rw [indexDeepOne_eq,RingHom.comp_apply,indexDeepFour,hy,hx]

namespace Gates

theorem indexDeep_full_dvd {R : Type*} [CommRing R] (f : Packed.O →+* R) (x : R)
    {m : Mode} {r : ℕ} (hr : allowed m r) :
    (poly m r).eval₂ f x ∣ x^(2*m.slope) - (f (rootUnit m))^r := by
  let e := step m r
  let c := indexCutDegree m r
  let s := split m r
  let z := f (coeff m r)
  have hD : divisor m r = s*c := rfl
  have hE : e*(s*c) = 2*m.slope := by rw [← hD]; exact (steps m r).2.1
  have hR : (r/divisor m r)*(s*c) = r := by
    rw [← hD,Nat.div_mul_cancel (divisor_dvd hr)]
  have he := map_dvd (eval₂RingHom f x) (form_dvd (cut m r) e (coeff m r))
  change (poly m r).eval₂ f x ∣ _ at he
  rw [map_sub,map_pow] at he
  simp only [coe_eval₂RingHom,eval₂_X,eval₂_C,map_pow] at he
  change (poly m r).eval₂ f x ∣ x^(e*c)-z^c at he
  have hh := he.trans (sub_dvd_pow_sub_pow (x^(e*c)) (z^c) s)
  rw [← pow_mul,← pow_mul,show e*c*s = 2*m.slope by rw [mul_assoc,Nat.mul_comm c s,hE]] at hh
  rw [show c*s=s*c from Nat.mul_comm _ _,pow_mul _ s c] at hh
  have hZ : z^s = (f (rootUnit m))^((r/divisor m r)*s) := by
    unfold z coeff
    rw [show f (signed (minus m r) (rootUnit m ^ (r / divisor m r))) =
      signed (minus m r) (f (rootUnit m ^ (r / divisor m r))) by
        unfold signed; split <;> simp]
    rw [indexSign_pow_split,map_pow,← pow_mul]
  rw [hZ,← pow_mul,mul_assoc,hR] at hh
  exact hh

theorem indexDeep_power_cost (h : IndexRootParameters p e d) (hd : 400 < d)
    (he : e = (Nat.fib d).factorization p) (k : ℕ) (hk : k=2 ∨ k=4 ∨ k=6) :
    ((indexRootReduce p (2*(2*(2*e))) d Packed.q)^d)^k - 1 ∣ (p:IndexDeepRing p e d)^e := by
  let q := indexRootReduce p (2*(2*(2*e))) d Packed.q
  obtain ⟨u,hu⟩ := indexMore_qdiff (m:=2*(2*(2*e))) h he
  have hq : indexDeepOne p e d (q^d) = 1 := by
    apply sub_eq_zero.mp
    rw [← map_one (indexDeepOne p e d),← map_sub,hu,map_mul,map_pow,map_natCast,
      indexMoreRoot_pow_zero,zero_mul]
  let W := ∑ i ∈ Finset.range k, (q^d)^i
  have hW : IsUnit W := by
    apply indexDeepOne_unit
    simp only [W,map_sum,map_pow,hq,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    have h2 := indexRoot_map_unit h (RingHom.id _) h.prime_two
    have h3 := indexRoot_unit_three h (by omega)
    rcases hk with rfl|rfl|rfl
    · exact h2
    · norm_num
      rw [show (4:IndexRootRing p e d) = 2*2 by norm_num]
      exact h2.mul h2
    · norm_num
      rw [show (6:IndexRootRing p e d) = 2*3 by norm_num]
      exact h2.mul h3
  have hw : W*(q^d-1) = (q^d)^k-1 := geom_sum_mul _ _
  change (q^d)^k-1 ∣ _
  rw [← hw,hu,mul_comm W, mul_assoc]
  refine ⟨↑((u.isUnit.mul hW).unit⁻¹),?_⟩
  rw [mul_assoc]
  have hv := Units.val_mul ((u.isUnit.mul hW).unit) ((u.isUnit.mul hW).unit⁻¹)
  rw [mul_inv_cancel,Units.val_one,IsUnit.unit_spec] at hv
  rw [← hv,mul_one]

end Gates
end FibFrame
