module

public import IndexGateParent

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates
open Packed

variable {p e d : ℕ}

def indexZPower (p e d : ℕ) (k : ℤ) : IndexRootRing p e d :=
  (indexRootZ p e d ^ k).val

theorem indexZPower_eq (h : IndexRootParameters p e d) (u v : ℤ)
    (hdiv : (2*(d:ℤ)) ∣ v-u) : indexZPower p e d u = indexZPower p e d v := by
  let := h.nontrivial_base
  let : Nontrivial (IndexRootRing p e d) := by
    let E := (indexRadical_basis _ (indexRootCoeff p e d) (indexRootDegree_ne d)).equivFun.toEquiv
    let : Nonempty (Fin (indexRootDegree d)) :=
      ⟨⟨0,Nat.pos_of_ne_zero (indexRootDegree_ne d)⟩⟩
    exact E.nontrivial
  have hO : orderOf (indexRootZ p e d) = 2*d := by
    simpa using indexRoot_order_map h (RingHom.id (IndexRootRing p e d))
  unfold indexZPower
  apply congrArg Units.val
  rw [zpow_eq_zpow_iff_modEq,Int.modEq_iff_dvd,hO]
  exact_mod_cast hdiv

theorem indexZPower_sub_unit (h : IndexRootParameters p e d) (u v : ℤ)
    (hdiv : ¬ (2*(d:ℤ)) ∣ v-u) : IsUnit (indexZPower p e d u-indexZPower p e d v) := by
  apply indexUnit_of_fields
  intro K _ f hZ
  let z := (indexRootZ p e d).map f.toMonoidHom
  have hO : orderOf z = 2*d := indexRoot_order_map h f
  have hh : z^u = z^v := by
    rw [← map_zpow,← map_zpow]
    apply Units.ext
    change f (indexZPower p e d u) = f (indexZPower p e d v)
    exact sub_eq_zero.mp (by simpa only [map_sub] using hZ)
  exact hdiv (by
    rw [zpow_eq_zpow_iff_modEq,Int.modEq_iff_dvd,hO] at hh
    exact_mod_cast hh)

theorem indexZPower_signed (h : IndexRootParameters p e d) (s : Bool) (u : ℤ) :
    signed s (indexZPower p e d u) =
      indexZPower p e d (u+if s then (d:ℤ) else 0) := by
  cases s
  · simp [signed]
  · simp only [signed,ite_true,indexZPower,zpow_add,zpow_natCast,h.z_neg,Units.val_neg,mul_neg,mul_one]

theorem indexPoint_power (w : ℤ) (s : Bool) (n : ℕ) (j : ℤ)
    (hj : w*(n:ℤ) = 2*j) :
    (indexRootPoint p e d w s : IndexRootRing p e d)^n =
      signed (!s && decide (Odd n)) (indexZPower p e d (-j)) := by
  have h : (indexRootY p e d ^ (-w))^n = indexRootZ p e d ^ (-j) := by
    unfold indexRootZ
    rw [← zpow_natCast (indexRootY p e d ^ (-w)),← zpow_natCast (indexRootY p e d),← zpow_mul,← zpow_mul]
    congr 1
    linear_combination -hj
  have h₀ := congrArg Units.val h
  rw [Units.val_pow_eq_pow_val] at h₀
  cases s
  · cases he : decide (Odd n)
    · have hE := Nat.not_odd_iff_even.mp (of_decide_eq_false he)
      simp only [indexRootPoint,signed,Bool.false_eq_true,ite_false,Units.val_neg,hE.neg_pow,Bool.not_false,Bool.true_and]
      exact h₀
    · have hO := of_decide_eq_true he
      simp only [indexRootPoint,signed,Bool.false_eq_true,ite_false,Units.val_neg,hO.neg_pow,Bool.not_false,Bool.true_and,ite_true]
      exact congrArg Neg.neg h₀
  · simpa [indexRootPoint,signed,indexZPower] using h₀

theorem indexPoint_power_even (w : ℤ) (s : Bool) (k : ℕ) :
    (indexRootPoint p e d w s : IndexRootRing p e d)^(2*k) = indexZPower p e d (-w*k) := by
  have hv : ¬ Odd (2*k) := Nat.not_odd_iff_even.mpr ⟨k,by omega⟩
  simpa [hv,signed,neg_mul] using indexPoint_power (p:=p) (e:=e) (d:=d) w s (2*k) (w*k) (by push_cast; ring)

theorem indexRootCoeff_signed (h : IndexRootParameters p e d) (m : Mode) (s : Bool) (r : ℕ) :
    indexRootReduce p e d (signed s (rootUnit m ^ r)) =
      indexZPower p e d ((if m.positive then -(2*(r:ℤ)) else 2*r)+if s then (d:ℤ) else 0) := by
  rw [← indexZPower_signed h]
  have hRoot := indexUnit_coeff_rootUnit (indexRootReduce p e d) (indexRootZ p e d) h.z_coeff m r
  cases s <;> simp only [signed,ite_true,Bool.false_eq_true,ite_false,map_pow,map_neg] <;> rw [hRoot] <;> rfl

end FibFrame.Gates
