module

public import IndexRootPair

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass
namespace FibFrame

inductive IndexFamily
  | firstEven | firstOdd | third | fourth | fifth
  deriving DecidableEq

def IndexFamily.left (f : IndexFamily) : ℤ :=
  match f with
  | .firstEven | .firstOdd => 4
  | .third => 16
  | .fourth => 15
  | .fifth => 21

def IndexFamily.right (f : IndexFamily) : ℤ :=
  match f with
  | .firstEven | .firstOdd => 6
  | .third => 18
  | .fourth => 16
  | .fifth => 24

def IndexFamily.posMode (f : IndexFamily) : Mode :=
  match f with
  | .firstEven | .firstOdd | .third => .sixPos
  | .fourth | .fifth => .eightPos

def IndexFamily.negMode (f : IndexFamily) : Mode :=
  match f with
  | .firstEven | .firstOdd | .third => .eightNeg
  | .fourth => .sixNeg
  | .fifth => .oneNeg

def IndexFamily.parity (f : IndexFamily) (w : ℤ) : Prop :=
  match f with
  | .firstEven | .fifth => w%2=0
  | .firstOdd | .third => w%2=1
  | .fourth => w%4=0

private theorem pair_first (d H : ℕ) (w : ℤ) (hd : 100 ≤ d)
    (hl : 12*w+24 ≤ 4*(d:ℤ)) (hr : 6*(d:ℤ)+24 ≤ 12*(w+4*(H:ℤ))) :
    ∃ k r : ℕ, k+r ≤ H ∧ IndexPairWitness d (w+4*(k:ℤ)) r := by
  let K := ((d:ℤ)-3*w-1)/12
  have hK : 0 ≤ K := by dsimp [K]; omega
  let k := K.toNat
  have hk : (k:ℤ)=K := Int.toNat_of_nonneg hK
  let W := w+4*(k:ℤ)
  have hi : 1 ≤ (d:ℤ)-3*W ∧ (d:ℤ)-3*W ≤ 12 := by dsimp [W,K] at *; omega
  have hj : 2 ≤ (2*(d:ℤ)-4*W) := by omega
  let i := ((d:ℤ)-3*W).toNat
  let j := (2*(d:ℤ)-4*W).toNat
  have hia : (i:ℤ)=d-3*W := Int.toNat_of_nonneg (by omega)
  have hja : (j:ℤ)=2*d-4*W := Int.toNat_of_nonneg (by omega)
  let r := (j+14)/16
  have hlen : k+r ≤ H := by dsimp [W,r] at *; omega
  refine ⟨k,r,hlen,.first i j ⟨by omega,by omega,?_⟩ ⟨by omega,?_,?_⟩ hia hja⟩ <;>
    dsimp [r] at * <;> omega

private theorem pair_third (d H : ℕ) (w : ℤ) (hd : 100 ≤ d)
    (hl : 12*w+24 ≤ 16*(d:ℤ)) (hr : 18*(d:ℤ)+24 ≤ 12*(w+4*(H:ℤ))) (hw : w%2=1) :
    ∃ k r : ℕ, k+r ≤ H ∧ IndexPairWitness d (w+4*(k:ℤ)) r := by
  let K := (4*(d:ℤ)-3*w-1)/12
  have hK : 0 ≤ K := by dsimp [K]; omega
  let k := K.toNat
  have hk : (k:ℤ)=K := Int.toNat_of_nonneg hK
  let W := w+4*(k:ℤ)
  have hi : 1 ≤ 4*(d:ℤ)-3*W ∧ 4*(d:ℤ)-3*W ≤ 12 := by dsimp [W,K] at *; omega
  have hj : 2 ≤ (6*(d:ℤ)-4*W) := by omega
  let i := (4*(d:ℤ)-3*W).toNat
  let j := (6*(d:ℤ)-4*W).toNat
  have hia : (i:ℤ)=4*d-3*W := Int.toNat_of_nonneg (by omega)
  have hja : (j:ℤ)=6*d-4*W := Int.toNat_of_nonneg (by omega)
  let r := (j+14)/16
  have hlen : k+r ≤ H := by dsimp [W,r] at *; omega
  refine ⟨k,r,hlen,.third i j ⟨by omega,by omega,?_⟩ ⟨by omega,?_,?_⟩ hia hja
    (by omega)⟩ <;> dsimp [r] at * <;> omega

private theorem pair_fourth (d H : ℕ) (w : ℤ) (hd : 100 ≤ d)
    (hl : 12*w+24 ≤ 15*(d:ℤ)) (hr : 16*(d:ℤ)+24 ≤ 12*(w+4*(H:ℤ))) :
    ∃ k r : ℕ, k+r ≤ H ∧ IndexPairWitness d (w+4*(k:ℤ)) r := by
  let K := (5*(d:ℤ)-4*w-2)/16
  have hK : 0 ≤ K := by dsimp [K]; omega
  let k := K.toNat
  have hk : (k:ℤ)=K := Int.toNat_of_nonneg hK
  let W := w+4*(k:ℤ)
  have hj : 2 ≤ 5*(d:ℤ)-4*W ∧ 5*(d:ℤ)-4*W ≤ 17 := by dsimp [W,K] at *; omega
  have hi : 1 ≤ 4*(d:ℤ)-3*W := by omega
  let i := (4*(d:ℤ)-3*W).toNat
  let j := (5*(d:ℤ)-4*W).toNat
  have hia : (i:ℤ)=4*d-3*W := Int.toNat_of_nonneg (by omega)
  have hja : (j:ℤ)=5*d-4*W := Int.toNat_of_nonneg (by omega)
  let r := (i+11)/12
  have hlen : k+r ≤ H := by dsimp [W,r] at *; omega
  refine ⟨k,r,hlen,.fourth i j ⟨by omega,?_,?_⟩ ⟨by omega,by omega,?_⟩ hia hja⟩ <;>
    dsimp [r] at * <;> omega

private theorem pair_fifth (d H : ℕ) (w : ℤ) (hd : 200 ≤ d)
    (hl : 12*w+24 ≤ 21*(d:ℤ)) (hr : 24*(d:ℤ)+24 ≤ 12*(w+4*(H:ℤ))) (hw : w%2=0) :
    ∃ k r : ℕ, k+r ≤ H ∧ IndexPairWitness d (w+4*(k:ℤ)) r := by
  let K := (7*(d:ℤ)-4*w-2)/16
  have hK : 0 ≤ K := by dsimp [K]; omega
  let k := K.toNat
  have hk : (k:ℤ)=K := Int.toNat_of_nonneg hK
  let W := w+4*(k:ℤ)
  have hj : 2 ≤ 7*(d:ℤ)-4*W ∧ 7*(d:ℤ)-4*W ≤ 17 := by dsimp [W,K] at *; omega
  have hW : W%2=0 := by dsimp [W]; omega
  let J := (7*(d:ℤ)-4*W).toNat
  let D := ((d:ℤ)-W/2).toNat
  have hJa : (J:ℤ)=7*d-4*W := Int.toNat_of_nonneg (by omega)
  have hDa : (D:ℤ)=d-W/2 := Int.toNat_of_nonneg (by omega)
  have hD : 20 ≤ D := by omega
  let H₀ := (D-20)/2
  let r := (D+1)/2
  have hlen : k+r ≤ H := by dsimp [W,r] at *; omega
  refine ⟨k,r,hlen,.fifth D J H₀ ⟨?_,?_⟩ ⟨by omega,by omega,by omega⟩ ?_ (by omega)⟩ <;>
    dsimp [r,H₀] <;> omega

theorem IndexFamily.contains_pair (f : IndexFamily) (d H : ℕ) (w : ℤ) (hd : 200 ≤ d)
    (hl : 12*w+24 ≤ f.left*d) (hr : f.right*d+24 ≤ 12*(w+4*(H:ℤ))) (hw : f.parity w) :
    ∃ k r : ℕ, k+r ≤ H ∧ IndexPairWitness d (w+4*(k:ℤ)) r := by
  cases f
  · exact pair_first d H w (by omega) hl hr
  · exact pair_first d H w (by omega) hl hr
  · exact pair_third d H w (by omega) hl hr hw
  · exact pair_fourth d H w (by omega) hl hr
  · exact pair_fifth d H w hd hl hr hw

theorem IndexFamily.parity_shift (f : IndexFamily) (w k : ℤ) :
    f.parity (w+4*k) ↔ f.parity w := by
  cases f <;> simp only [IndexFamily.parity] <;> omega

end FibFrame
