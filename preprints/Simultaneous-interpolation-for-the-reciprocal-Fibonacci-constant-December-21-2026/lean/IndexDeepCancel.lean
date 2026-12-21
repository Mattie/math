module

public import IndexDeepPower

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

variable {p e d m : ℕ}

private theorem indexDeep_dvd_step {R : Type*} [CommRing R]
    (p Q Y : R) (m j k : ℕ) (h : j+k ≤ m) (hz : p^m=0)
    (hQ : Q ∣ p^j) (hY : p^(j+k) ∣ Q*Y) : p^(m-k)*Y=0 := by
  obtain ⟨U,hU⟩ := hQ
  obtain ⟨V,hV⟩ := hY
  calc
    p^(m-k)*Y = p^(m-(j+k)) * (p^j*Y) := by
      rw [← mul_assoc,← pow_add,show m-(j+k)+j=m-k by omega]
    _ = p^(m-(j+k)) * U * (Q*Y) := by rw [hU]; ring
    _ = (p^(m-(j+k))*p^(j+k)) * (U*V) := by rw [hV]; ring
    _ = 0 := by rw [← pow_add,Nat.sub_add_cancel h,hz,zero_mul]

theorem indexDeep_cancel (hp : p ≠ 0) (y : IndexDeepRing p e d) (Q : IndexDeepRing p e d)
    (j k l : ℕ) (hkl : k ≤ 2*(2*e)) (h : j+k=l) (hm : l ≤ 2*(2*(2*e)))
    (hQ : Q ∣ (p:IndexDeepRing p e d)^j) (hY : (p:IndexDeepRing p e d)^l ∣ Q*y) :
    indexMoreReduce p (2*(2*e)) k d hkl (indexDeepFour p e d y) = 0 := by
  subst l
  have hh := indexDeep_dvd_step _ Q y _ j k hm (indexMoreRoot_pow_zero p (2*(2*(2*e))) d) hQ hY
  unfold indexDeepFour
  rw [← indexMoreReduce_double _ _ _ (by omega),← RingHom.comp_apply,indexMoreReduce_comp]
  exact indexMore_cancel_scalar p (2*(2*(2*e))) (2*(2*(2*e))-k) k d (by omega) hp y hh

/-- Divisibility of the scalar output from one row and one block. -/
theorem indexDeep_dvd_row {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (V : R × R) (T : Block R) (w : R) (Q Y : R)
    (hY : Q*Y=(indexRow V T).1+w*(indexRow V T).2)
    (z : S) (i j : ℕ) (hV : z^i ∣ f V.1 ∧ z^i ∣ f V.2)
    (B : Block S) (hB : T.map f = B.scale (z^j)) :
    z^(i+j) ∣ f Q*f Y := by
  obtain ⟨⟨X,hX⟩,⟨W,hW⟩⟩ := hV
  have hRow : Prod.map f f (indexRow V T) = indexRow (z^i*X,z^i*W) (B.scale (z^j)) := by
    rw [indexRow_map,hB,show Prod.map f f V = (z^i*X,z^i*W) from Prod.ext hX hW]
  have ha := congrArg Prod.fst hRow
  have hb := congrArg Prod.snd hRow
  change f (indexRow V T).1 = _ at ha
  change f (indexRow V T).2 = _ at hb
  rw [← map_mul,hY,map_add,map_mul,ha,hb,pow_add]
  refine ⟨(X*B.a+W*B.c)+f w*(X*B.b+W*B.d),?_⟩
  simp only [indexRow,Block.scale]
  ring

theorem indexDeep_divide_before (b : Cell) (k t : ℕ)
    (h : k+t=height b.1 b.2) (hs : b.1.positive=false)
    (A V : Packed.O[X] × Packed.O[X]) (F Q Y : Packed.O[X]) (hF : F≠0)
    (hV : indexRow A (U false k) = (F*V.1,F*V.2))
    (hY : F*Q*Y=indexOut b A) :
    Q*Y=(indexRow V (indexTail false k t)).1+
      (pick b.1 b.2:Packed.O[X])*(indexRow V (indexTail false k t)).2 := by
  apply mul_left_cancel₀ hF
  rw [← mul_assoc,hY]
  unfold indexOut integralColumn
  rw [indexRow_choice,integralPath,← h,hs,indexU_factor,indexRow_mul,hV]
  simp only [indexRow]
  ring

end FibFrame.Gates
