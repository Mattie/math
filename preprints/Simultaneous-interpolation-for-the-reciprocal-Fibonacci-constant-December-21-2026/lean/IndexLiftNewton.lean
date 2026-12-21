module

public import IndexLiftReduce
public import Mathlib.Algebra.Polynomial.Taylor

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass FibonacciSample
namespace FibFrame

variable {p e d : ℕ}

theorem indexLiftReduce_unit {x : IndexRootRing p (2*e) d}
    (h : IsUnit (indexLiftReduce p e d x)) : IsUnit x := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨y,hy⟩ := indexLiftReduce_surjective p e d (↑u⁻¹)
  have hxy : indexLiftReduce p e d (1-x*y) = 0 := by
    rw [map_sub,map_one,map_mul,← hu,hy,Units.mul_inv,sub_self]
  have hsq := indexLiftReduce_kernel_mul p e d hxy hxy
  refine isUnit_iff_exists_inv.mpr ⟨y*(2-x*y),?_⟩
  linear_combination -hsq

@[simp] theorem indexLiftReduce_comp (p e d : ℕ) :
    (indexLiftReduce p e d).comp (indexRootReduce p (2*e) d) = indexRootReduce p e d := by
  ext1 a
  exact indexLiftReduce_coeff p e d a

theorem indexLiftReduce_eval (P : Packed.O[X]) (x : IndexRootRing p (2*e) d) :
    indexLiftReduce p e d (P.eval₂ (indexRootReduce p (2*e) d) x) =
      P.eval₂ (indexRootReduce p e d) (indexLiftReduce p e d x) := by
  rw [hom_eval₂,indexLiftReduce_comp]

theorem indexLift_simple (G : Packed.O[X]) (x : IndexRootRing p e d)
    (hx : G.eval₂ (indexRootReduce p e d) x = 0)
    (hd : IsUnit (G.derivative.eval₂ (indexRootReduce p e d) x)) :
    ∃ y : IndexRootRing p (2*e) d, indexLiftReduce p e d y = x ∧
      G.eval₂ (indexRootReduce p (2*e) d) y = 0 := by
  obtain ⟨z,hz⟩ := indexLiftReduce_surjective p e d x
  let P := G.map (indexRootReduce p (2*e) d)
  have hP : indexLiftReduce p e d (P.eval z) = 0 := by
    rw [← eval₂_eq_eval_map,indexLiftReduce_eval,hz,hx]
  have hD : IsUnit (P.derivative.eval z) := by
    apply indexLiftReduce_unit
    rw [derivative_map,← eval₂_eq_eval_map,indexLiftReduce_eval,hz]
    exact hd
  let c := -(↑hD.unit⁻¹ : IndexRootRing p (2*e) d)*P.eval z
  have hc : indexLiftReduce p e d c = 0 := by simp [c,hP]
  have hsq : c^2 = 0 := by rw [pow_two]; exact indexLiftReduce_kernel_mul p e d hc hc
  refine ⟨z+c,by simp [hz,hc],?_⟩
  rw [eval₂_eq_eval_map,eval_add_of_sq_eq_zero _ _ _ hsq]
  change P.eval z + P.derivative.eval z * c = 0
  have hInv : P.derivative.eval z * (↑hD.unit⁻¹ : IndexRootRing p (2*e) d) = 1 := by
    exact (congrArg (fun v => v * (↑hD.unit⁻¹ : IndexRootRing p (2*e) d)) (IsUnit.unit_spec hD)).symm.trans (Units.mul_inv _)
  rw [show P.derivative.eval z * c = -(P.derivative.eval z * (↑hD.unit⁻¹ : IndexRootRing p (2*e) d))*P.eval z by dsimp [c]; ring]
  rw [hInv,neg_one_mul,add_neg_cancel]

namespace Gates

theorem indexLift_parent_derivative (h : IndexRootParameters p e d) {m : Mode} {r : ℕ}
    (hr : allowed m r) (hp : ¬ p ∣ indexParentDegree m r) (j : IndexLabel)
    (hj : indexEval p e d j (poly m r) = 0) :
    IsUnit (indexEval p e d j (poly m r).derivative) := by
  obtain ⟨Q,hQ⟩ := indexParent_dvd hr
  have hU : IsUnit (indexEval p e d j (indexParent m r).derivative) := by
    have he : (indexParent m r).derivative =
        C ((indexParentDegree m r : ℕ) : Packed.O) * X^(indexParentDegree m r-1) := by
      rw [indexParent,derivative_sub,derivative_X_pow,derivative_C,sub_zero]
    rw [he]
    simp only [map_mul,map_pow]
    apply IsUnit.mul
    · change IsUnit (eval₂RingHom (indexRootReduce p e d) _ (C ((indexParentDegree m r : ℕ) : Packed.O)))
      rw [coe_eval₂RingHom,eval₂_C,map_natCast]
      exact indexRoot_map_unit h (RingHom.id _) hp
    · have he : indexEval p e d j X = (indexRootPoint p e d j.1 j.2 : IndexRootRing p e d) := eval₂_X _ _
      rw [he]
      exact ((indexRootPoint p e d j.1 j.2).isUnit).pow _
  rw [hQ,derivative_mul,map_add,map_mul,map_mul,hj,zero_mul,add_zero] at hU
  exact isUnit_of_mul_isUnit_left hU

end Gates
end FibFrame
