module

public import Coordinates

@[expose] public section

set_option autoImplicit false
noncomputable section
open Thin Polynomial Function FibonacciPrimary FibonacciSpacing
namespace FibFrame.Gates
open Packed
variable {k n J : ℕ} {R : Type*} [CommRing R]

def input (x : Source k → R) : R[X] × R[X] :=
  ((pairCoords k x).1.val,(pairCoords k x).2.val)

theorem input_map {S : Type*} [CommRing S] (f : R →+* S) (x : Source k → R) :
    input (f ∘ x) = Prod.map (Polynomial.mapRingHom f) (Polynomial.mapRingHom f) (input x) := by
  have he (y : Fin k → R) :
      ((degreeLTEquiv S k).symm (f ∘ y)).val = ((degreeLTEquiv R k).symm y).val.map f := by
    change (∑ i : Fin k, monomial i.val (f (y i))) =
      Polynomial.mapRingHom f (∑ i : Fin k, monomial i.val (y i))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_monomial f).symm
  exact Prod.ext (he (fun i => x (.inl i))) (he (fun i => x (.inr i)))

theorem low_mod_coeff (p : R[X]) (i : Fin J) :
    (p %ₘ X^J).coeff i = p.coeff i := by
  have hd : X^J ∣ X^J * (p /ₘ X^J) := dvd_mul_right _ _
  rw [modByMonic_eq_sub_mul_div,coeff_sub,X_pow_dvd_iff.mp hd _ i.isLt,sub_zero]

theorem coordinate_gate (u v : ℤ) (x : Source k → GoldenField) (b : (cells n : Type))
    (i : Fin (poly b.val.1 b.val.2).natDegree) :
    (fieldMatrix n J u v k).mulVec x (.inl (.inl ⟨b,i⟩)) =
      (Thin.contract (input x) (column b.val.1 b.val.2).1
        (column b.val.1 b.val.2).2 %ₘ G b.val.1 b.val.2).coeff i := by
  rw [fieldMatrix,← Matrix.mulVecLin_apply,LinearMap.mulVecLin_toMatrix']
  rfl

theorem coordinate_sample (u v : ℤ) (x : Source k → GoldenField) (j : Fin (gridCount n)) :
    let i := gridStart n+j.val
    (fieldMatrix n J u v k).mulVec x (.inl (.inr j)) =
      (input x).1.eval (goldenX i) * (testZ i u v).1 +
      (input x).2.eval (goldenX i) * (testZ i u v).2 := by
  intro i
  rw [fieldMatrix,← Matrix.mulVecLin_apply,LinearMap.mulVecLin_toMatrix']
  change (Thin.contract (input x) (testColumn i u v).1
    (testColumn i u v).2 %ₘ (X-C (goldenX i))).coeff 0 = _
  rw [modByMonic_X_sub_C_eq_C_eval,coeff_C_zero]
  simp only [Thin.contract,testColumn,eval_add,eval_mul,eval_C]

def flipPair (N : ℕ) (x : R[X] × R[X]) := (x.1.reflect N,x.2.reflect N)

theorem coordinate_zero (u v : ℤ) (x : Source k → GoldenField) (i : Fin J) :
    (fieldMatrix n J u v k).mulVec x (.inr (.inl i)) =
      ((input x).1 + (input x).2 * minusJet.trunc J).coeff i := by
  rw [fieldMatrix,← Matrix.mulVecLin_apply,LinearMap.mulVecLin_toMatrix']
  change (Thin.contract (input x) 1 (minusJet.trunc J) %ₘ X^J).coeff i = _
  rw [low_mod_coeff,Thin.contract,mul_one]

theorem coordinate_infty (u v : ℤ) (x : Source k → GoldenField) (i : Fin J) :
    (fieldMatrix n J u v k).mulVec x (.inr (.inr i)) =
      ((flipPair (k-1) (input x)).1 + (flipPair (k-1) (input x)).2 * plusJet.trunc J).coeff i := by
  rw [fieldMatrix,← Matrix.mulVecLin_apply,LinearMap.mulVecLin_toMatrix']
  change (Thin.contract (flipPair (k-1) (input x)) 1 (plusJet.trunc J) %ₘ X^J).coeff i = _
  rw [low_mod_coeff,Thin.contract,mul_one]

end FibFrame.Gates
