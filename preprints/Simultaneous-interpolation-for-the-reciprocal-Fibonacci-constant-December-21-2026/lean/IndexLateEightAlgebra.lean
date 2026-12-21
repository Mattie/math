module

public import IndexEndCharge

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section
open Polynomial FibonacciMass
open scoped BigOperators
namespace FibFrame.Gates

variable {p e d n : ℕ}

theorem indexLateEight_eval_reduce (x : IndexMoreRing p e d) (j : IndexLabel)
    (hx : indexMoreOne p e d x = (indexRootPoint p e d j.1 j.2 : IndexRootRing p e d))
    (B : Packed.O[X]) :
    indexMoreOne p e d (eval₂RingHom (indexRootReduce p (2*(2*e)) d) x B) =
      indexEval p e d j B := by
  unfold indexMoreOne at hx ⊢
  change indexMoreReduce p (2*(2*e)) e d _ (B.eval₂ (indexRootReduce p (2*(2*e)) d) x) = _
  rw [indexMoreReduce_eval,hx]
  rfl

theorem indexLateEight_polynomial_quotient {i : IndexCellNumber n} (k N : ℕ)
    (hN : k+N=height (indexCells n i).1 (indexCells n i).2)
    (hs : (indexCells n i).1.positive=false)
    (A V : Packed.O[X] × Packed.O[X]) (P Q Y : Packed.O[X])
    (hP : P ≠ 0) (hPQ : P*Q=indexPrior (indexCells n) i)
    (hY : indexPrior (indexCells n) i*Y=indexOut (indexCells n i) A)
    (hV : indexRow A (U false k)=(P*V.1,P*V.2)) :
    Q*Y = (indexRow V (indexTail false k N)).1+
      (pick (indexCells n i).1 (indexCells n i).2:Packed.O[X])*(indexRow V (indexTail false k N)).2 := by
  apply mul_left_cancel₀ hP
  rw [← mul_assoc,hPQ,hY]
  unfold indexOut integralColumn
  rw [indexRow_choice,integralPath,hs,← hN,indexU_factor,indexRow_mul,hV]
  simp only [indexRow]
  ring

theorem indexLateEight_two_dvd (x : IndexMoreRing p e d) (j : IndexLabel)
    (hx : indexMoreOne p e d x = (indexRootPoint p e d j.1 j.2 : IndexRootRing p e d))
    (V : Packed.O[X] × Packed.O[X]) (T : Block Packed.O[X])
    (hV : Prod.map (indexEval p e d j) (indexEval p e d j) V = (0,0))
    (hT : T.map (indexEval p e d j) = indexZeroBlock) (k : ℕ) :
    ((p:IndexMoreRing p e d)^e)^2 ∣
      eval₂RingHom (indexRootReduce p (2*(2*e)) d) x
        ((indexRow V T).1+(k:Packed.O[X])*(indexRow V T).2) := by
  let f := eval₂RingHom (indexRootReduce p (2*(2*e)) d) x
  let z := (p:IndexMoreRing p e d)^e
  have hv : z ∣ f V.1 := by
    apply indexMoreReduce_kernel_dvd _ _ _ _ _
    exact (indexLateEight_eval_reduce x j hx _).trans (congrArg Prod.fst hV)
  have hu : z ∣ f V.2 := by
    apply indexMoreReduce_kernel_dvd _ _ _ _ _
    exact (indexLateEight_eval_reduce x j hx _).trans (congrArg Prod.snd hV)
  obtain ⟨v,hv⟩ := hv
  obtain ⟨u,hu⟩ := hu
  obtain ⟨M,hM⟩ := indexEnd_scale_of_zero x j hx T hT
  change T.map f=M.scale z at hM
  have hmap := indexRow_map f V T
  have h1 : f (indexRow V T).1=(indexRow (Prod.map f f V) (T.map f)).1 := congrArg Prod.fst hmap
  have h2 : f (indexRow V T).2=(indexRow (Prod.map f f V) (T.map f)).2 := congrArg Prod.snd hmap
  have hvu : Prod.map f f V=(z*v,z*u) := Prod.ext hv hu
  refine ⟨(indexRow (v,u) M).1+f (k:Packed.O[X])*(indexRow (v,u) M).2,?_⟩
  change f (_+_*_)=z^2*_
  rw [map_add,map_mul,h1,h2,hvu,hM]
  simp only [indexRow,Block.scale]
  ring

theorem indexLateEight_product_cofactor {R ι : Type*} [CommRing R] [DecidableEq ι]
    (E : Finset ι) (g : ι → R) (z : R) (a : ι → ℕ)
    (hE : ∀ j ∈ E, ∃ c U : R, IsUnit U ∧ g j*c=z^(a j)*U) :
    ∃ c U : R, IsUnit U ∧ (∏ j ∈ E,g j)*c=z^(∑ j ∈ E,a j)*U := by
  induction E using Finset.induction_on with
  | empty => exact ⟨1,1,isUnit_one,by simp⟩
  | insert j E hj ih =>
    obtain ⟨c,U,hU,hc⟩ := hE j (Finset.mem_insert_self _ _)
    obtain ⟨d,V,hV,hd⟩ := ih (fun l hl => hE l (Finset.mem_insert_of_mem hl))
    refine ⟨c*d,U*V,hU.mul hV,?_⟩
    rw [Finset.prod_insert hj,Finset.sum_insert hj,pow_add]
    linear_combination (g j*c)*hd + (z^(∑ l ∈ E,a l)*V)*hc

theorem indexLateEight_cancel_product {R ι : Type*} [CommRing R] [DecidableEq ι]
    (E : Finset ι) (g : ι → R) (z y : R) (a : ι → ℕ) (k B : ℕ)
    (hE : ∀ j ∈ E, ∃ c U : R, IsUnit U ∧ g j*c=z^(a j)*U)
    (hB : (∑ j ∈ E,a j) ≤ B)
    (h0 : z^k*((∏ j ∈ E,g j)*y)=0) : z^(k+B)*y=0 := by
  obtain ⟨c,U,hU,hc⟩ := indexLateEight_product_cofactor E g z a hE
  have hh : z^(k+(∑ j ∈ E,a j))*y=0 := by
    apply hU.mul_left_inj.mp
    rw [zero_mul,pow_add]
    linear_combination c*h0-z^k*y*hc
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hB
  rw [ht,← Nat.add_assoc,pow_add]
  calc
    z^(k+(∑ j ∈ E,a j))*z^t*y = z^t*(z^(k+(∑ j ∈ E,a j))*y) := by ring
    _ = 0 := by rw [hh,mul_zero]

end FibFrame.Gates
