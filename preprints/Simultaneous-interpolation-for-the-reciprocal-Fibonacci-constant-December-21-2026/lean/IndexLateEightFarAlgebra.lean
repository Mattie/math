module

public import IndexLateEightAlgebra
public import IndexLateEightFarTails

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Polynomial
namespace FibFrame.Gates

variable {p e d : ℕ}

private theorem indexLateEight_scaled_row_zero {R : Type*} [CommRing R]
    (z v u : R) (A B C : Block R) (hz : z^4=0) :
    indexRow (indexRow (indexRow (z*v,z*u) (A.scale z)) (B.scale z)) (C.scale z)=(0,0) := by
  have h (x : R) : z*z*z*z*x=0 := by rw [show z*z*z*z=z^4 by ring,hz,zero_mul]
  apply Prod.ext <;> simp only [indexRow,Block.scale] <;>
    first
    | linear_combination h (v*A.a*B.a*C.a+u*A.c*B.a*C.a+v*A.b*B.c*C.a+u*A.d*B.c*C.a+
        v*A.a*B.b*C.c+u*A.c*B.b*C.c+v*A.b*B.d*C.c+u*A.d*B.d*C.c)
    | linear_combination h (v*A.a*B.a*C.b+u*A.c*B.a*C.b+v*A.b*B.c*C.b+u*A.d*B.c*C.b+
        v*A.a*B.b*C.d+u*A.c*B.b*C.d+v*A.b*B.d*C.d+u*A.d*B.d*C.d)

theorem indexLateEight_far_high_zero (x : IndexMoreRing p e d) (j : IndexLabel)
    (hx : indexMoreOne p e d x = (indexRootPoint p e d j.1 j.2 : IndexRootRing p e d))
    (V : Packed.O[X] × Packed.O[X]) (k a b c : ℕ)
    (hV : Prod.map (indexEval p e d j) (indexEval p e d j) V=(0,0))
    (ha : (indexTail false k a).map (indexEval p e d j)=indexZeroBlock)
    (hb : (indexTail false (k+a) b).map (indexEval p e d j)=indexZeroBlock)
    (hc : (indexTail false (k+a+b) c).map (indexEval p e d j)=indexZeroBlock) :
    let f := eval₂RingHom (indexRootReduce p (2*(2*e)) d) x
    Prod.map f f (indexRow V (indexTail false k (a+b+c)))=(0,0) := by
  dsimp only
  let f := eval₂RingHom (indexRootReduce p (2*(2*e)) d) x
  let z : IndexMoreRing p e d := (p:IndexMoreRing p e d)^e
  have hv : z ∣ f V.1 := by
    apply indexMoreReduce_kernel_dvd _ _ _ _ _
    exact (indexLateEight_eval_reduce x j hx _).trans (congrArg Prod.fst hV)
  have hu : z ∣ f V.2 := by
    apply indexMoreReduce_kernel_dvd _ _ _ _ _
    exact (indexLateEight_eval_reduce x j hx _).trans (congrArg Prod.snd hV)
  obtain ⟨v,hv⟩ := hv
  obtain ⟨u,hu⟩ := hu
  have hvu : Prod.map f f V=(z*v,z*u) := Prod.ext hv hu
  obtain ⟨A,hA⟩ := indexEnd_scale_of_zero x j hx _ ha
  obtain ⟨B,hB⟩ := indexEnd_scale_of_zero x j hx _ hb
  obtain ⟨C,hC⟩ := indexEnd_scale_of_zero x j hx _ hc
  have hz : z^4=0 := by
    dsimp [z]
    rw [← pow_mul (p:IndexMoreRing p e d) e 4,show e*4=2*(2*e) by omega]
    exact indexMoreRoot_pow_zero p (2*(2*e)) d
  change Prod.map f f (indexRow V (indexTail false k (a+b+c)))=(0,0)
  simp only [Nat.add_assoc] at hC
  rw [indexRow_map,indexTail_add,indexTail_add,Block.map_mul,Block.map_mul,hvu,hA,hB,hC,
    indexRow_mul,indexRow_mul]
  exact indexLateEight_scaled_row_zero z v u A B C hz

end FibFrame.Gates
