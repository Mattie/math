module

public import IndexLongT
public import IndexDoubleLaurent
public import IndexRankTest

@[expose] public section

noncomputable section
open LaurentPolynomial
namespace FibFrame
variable {R S : Type*} [CommRing R] [CommRing S]

/-- At a zero of one Binet factor, all subsequent translated Binet
values acquire its common geometric multiplier. -/
theorem indexFibUnit_add_of_zero (α β δ x : Sˣ)
    (i j k l : ℤ) (h : indexFibUnit α β δ x i j = 0) :
    indexFibUnit α β δ x (i+k) (j+l) =
      ((↑(α^j) : S)*↑(x^i))*indexFibUnit α β δ x k l := by
  unfold indexFibUnit at *
  have hz := congrArg (fun z : S => (δ : S)*z) h
  rw [← mul_assoc, Units.mul_inv, one_mul, mul_zero, sub_eq_zero] at hz
  simp only [neg_add, zpow_add, Units.val_mul]
  rw [mul_mul_mul_comm (↑(β^j) : S), ← hz]
  ring

theorem indexStepTLaurent_as_line (f : R →+* S) (α β δ : Rˣ) (x : Sˣ)
    (a h t : ℤ) (hz : indexFibUnit (α.map f.toMonoidHom) (β.map f.toMonoidHom) (δ.map f.toMonoidHom) x 6 a = 0) :
    (indexStepTLaurent α β δ a h t).map (eval₂ f x) =
      indexTLineStep
        ((↑((α.map f.toMonoidHom)^a) : S)*↑(x^(6 : ℤ))) (f (↑((-1 : Rˣ)^(a+h)) : R))
        (indexFibUnit (α.map f.toMonoidHom) (β.map f.toMonoidHom) (δ.map f.toMonoidHom) x 8 (a+2*h+t+2))
        (indexFibUnit (α.map f.toMonoidHom) (β.map f.toMonoidHom) (δ.map f.toMonoidHom) x 1 (t+1)) := by
  have h₁ := indexFibUnit_add_of_zero _ _ _ x 6 a 8 (a+2*h+t+2) hz
  have h₂ := indexFibUnit_add_of_zero _ _ _ x 6 a 1 (t+1) hz
  rw [show (6:ℤ)+8=14 by norm_num, show a+(a+2*h+t+2)=a+(a+2*h+t)+2 by ring] at h₁
  rw [show (6:ℤ)+1=7 by norm_num, show a+(t+1)=a+t+1 by ring] at h₂
  simp only [indexStepTLaurent,indexTLineStep,Block.map, map_add,map_mul,map_neg,map_zero,
    eval₂_C,indexFibLaurent_eval]
  apply Block.ext_parts
  · rfl
  · rfl
  · exact (congrArg ((-f (↑((-1 : Rˣ)^(a+h)) : R)) * ·) h₂).trans (by ring)
  · exact congrArg₂ (· + ·) h₁ rfl

theorem indexManyTLaurent_as_line (f : R →+* S) (α β δ : Rˣ) (x : Sˣ)
    (a h t : ℤ) (hz : indexFibUnit (α.map f.toMonoidHom) (β.map f.toMonoidHom) (δ.map f.toMonoidHom) x 6 a = 0) (n : ℕ) :
    (indexManyTLaurent α β δ a h t n).map (eval₂ f x) =
      indexBlockProduct (fun k => indexTLineStep
        ((↑((α.map f.toMonoidHom)^a) : S)*↑(x^(6 : ℤ))) (f (↑((-1 : Rˣ)^(a+h)) : R))
        (indexFibUnit (α.map f.toMonoidHom) (β.map f.toMonoidHom) (δ.map f.toMonoidHom) x 8 (a+2*h+(t+k)+2))
        (indexFibUnit (α.map f.toMonoidHom) (β.map f.toMonoidHom) (δ.map f.toMonoidHom) x 1 ((t+k)+1))) n := by
  induction n with
  | zero => simp [indexManyTLaurent, indexBlockProduct]
  | succ n ih =>
    rw [indexManyTLaurent,Block.map_mul,indexBlockProduct]
    exact congrArg₂ Block.mul (indexStepTLaurent_as_line f α β δ x a h (t+n) hz) ih

/-- The long run of t-steps contributing the second independent zero. -/
theorem indexDoubleLong_zero (f : R →+* S) (α β δ : Rˣ) (x z : Sˣ)
    (r D J H d : ℕ) (w : ℤ) (hz : orderOf z = 2*d)
    (ht : (α.map f.toMonoidHom)/(β.map f.toMonoidHom)=z^(-2 : ℤ)) (hx : x^(2 : ℤ)=z^(-w))
    (hw : w = 2*d-2*D) (hH : 2*H+2 < D)
    (hD : 1 ≤ D ∧ D ≤ 2*r) (hJ : 2 ≤ J ∧ J ≤ 16*r+1) (hp : J ≤ 7*D+2*H) :
    (indexDoubleLaurentLong α β δ r D J H).map (eval₂ f x) = indexZeroBlock := by
  let p := 8*D-J-1
  let q := 7*D+2*H-J
  have hqp : q < p := by dsimp [p,q]; omega
  have hpn : p < 16*r+1-J := by dsimp [p]; omega
  have hF0 := indexFibUnit_rank_test (α.map f.toMonoidHom) (β.map f.toMonoidHom) (δ.map f.toMonoidHom) x z 6 (6*D) w d hz ht hx
  have hF : indexFibUnit (α.map f.toMonoidHom) (β.map f.toMonoidHom) (δ.map f.toMonoidHom) x 6 (6*D) = 0 :=
    hF0.mpr ⟨6,by omega⟩
  unfold indexDoubleLaurentLong
  rw [indexManyTLaurent_as_line f α β δ x _ _ _ hF]
  apply indexTLineProduct_zero_between _ _ _ _ _ p q hqp hpn
  · apply (indexFibUnit_rank_test _ _ _ x z 1 _ w d hz ht hx).mpr
    exact ⟨1,by dsimp [q]; omega⟩
  · apply (indexFibUnit_rank_test _ _ _ x z 8 _ w d hz ht hx).mpr
    exact ⟨8,by dsimp [p]; omega⟩

end FibFrame
