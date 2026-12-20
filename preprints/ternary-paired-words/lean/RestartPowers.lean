module

public import RestartCarry
public import FirstZeroPowers

@[expose] public section

/-! The two adjacent differences for genuine cubing. No assumption on the
size of the square and no hypothesis about its incoming carry are needed. -/
set_option autoImplicit false

namespace Erdos406Runs.Restart
open Erdos406Runs.FirstZeroLow Erdos406Runs.FirstZeroPowers

variable {U : Rows} {a u x v p j J l : Nat} {S c : Int}

theorem twice (j : Nat) : 2 * A j + 1 = 3^j := by
  have odd : 3 ^ j % 2 = 1 := by
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ]; omega
  have pos : 0 < 3^j := Nat.pow_pos (by decide)
  unfold A
  omega

theorem up (j : Nat) : A (j+1) = A j + 3^j := by
  have h := twice (j+1)
  rw [Nat.pow_succ] at h
  have := twice j
  omega

theorem upB (j : Nat) : B (j+1) = B j + 3^j*(1+8*A j) := by
  have form (i : Nat) : B i + 2*A i = 3^i * A i := by
    cases i with
    | zero => decide
    | succ i =>
      have hi : 3 ≤ 3^(i+1) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ i+1)
      unfold B
      rw [Nat.mul_comm 2, ← Nat.mul_add, Nat.sub_add_cancel (by omega), Nat.mul_comm]
  have h := form (j+1)
  rw [up,Nat.pow_succ] at h
  have := form j
  have := twice j
  grind only

def height (a : Nat) := a+(a-1)

private theorem expansion (ha : 1 ≤ a) (u j : Nat) :
    ∃ r : Int, (normalized a u j : Int) =
      u + 3^a*A j*(u:Int)^2 + 3^height a*B j*(u:Int)^3 + 3^(height a+a)*r := by
  obtain ⟨r,h⟩ := normalizedExpansion ha u j
  refine ⟨r,?_⟩
  rw [h,Int.pow_add, height,Int.pow_add]
  simp

private theorem increment (ha : 1 ≤ a) (u j : Nat) :
    ∃ r : Int, delta (normalized a u) j =
      3^j * (3^a*(u:Int)^2 + 3^height a*(1+8*(A j:Int))*(u:Int)^3) + 3^(height a+a)*r := by
  obtain ⟨r,h⟩ := expansion ha u j
  obtain ⟨t,g⟩ := expansion ha u (j+1)
  refine ⟨t-r,?_⟩
  rw [delta,g,h,up,upB]
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
  grind only

/-- The second difference deletes every term of degree at most one in A. -/
theorem cubic (ha : 1 ≤ a) (hx : x = u % 3^a) (j : Nat) :
    ∃ k : Int, delta (normalized a u) (j+1) - 3*delta (normalized a u) j =
      drift (3^height a * (8*(x:Int)^3)) j + 3^(height a+a)*k := by
  obtain ⟨r,h⟩ := increment ha u j
  obtain ⟨t,g⟩ := increment ha u (j+1)
  have low : (u:Int) - x = 3^a * ((u/3^a:Nat):Int) := by
    have hh := congrArg Int.ofNat (Nat.mod_add_div u (3^a))
    simp at hh
    rw [hx]
    simp
    omega
  let w : Int := ((u/3^a:Nat):Int) * ((u:Int)^2+u*(x:Int)+(x:Int)^2)
  have cube : (u:Int)^3 = (x:Int)^3 + 3^a*w := by
    unfold w
    rw [← Int.mul_assoc,←low]
    grind only
  refine ⟨t-3*r+3^(2*j+1)*8*w,?_⟩
  rw [g,h,up,drift,show 2*j+1=j+1+j by omega,Int.pow_add _ (j+1) j,
    Int.pow_succ _ j,Int.pow_add _ (height a) a,cube]
  simp only [Int.natCast_add,Int.natCast_pow]
  grind only

/-- At scale 3^v the coefficient of the cube is c, up to the stated
precision above the cut and a small, possibly negative, error below. -/
def Cut (x J v l : Nat) (c : Int) : Prop :=
  ∃ S q : Int, 8*(x:Int)^3 = 3^v*c + S + 3^(v+l)*q ∧
    -(3:Int)^v ≤ 3^J*S ∧ 3^J*S ≤ 3^v

theorem powerForm (ha : 1 ≤ a) (hx : x = u % 3^a) (range : v+l ≤ a)
    (cut : Cut x J v l c) :
    ∃ S : Int, (-(3:Int)^(height a+v) ≤ 3^J*S ∧ 3^J*S ≤ 3^(height a+v)) ∧
      Form (normalized a u) J (height a+v) l c S := by
  obtain ⟨S,q,eq,lo,hi⟩ := cut
  refine ⟨3^height a*S,?_,?_⟩
  · have nn : (0:Int) ≤ 3^height a := Int.le_of_lt (Int.pow_pos (by decide))
    have ll := Int.mul_le_mul_of_nonneg_left lo nn
    have hh := Int.mul_le_mul_of_nonneg_left hi nn
    rw [Int.mul_neg] at ll
    rw [Int.pow_add,←Int.mul_assoc ((3:Int)^J),Int.mul_comm ((3:Int)^J),Int.mul_assoc]
    exact ⟨ll,hh⟩
  · intro j _
    obtain ⟨k,h⟩ := cubic ha hx j
    refine ⟨3^(2*j+1)*q + 3^(a-(v+l))*k,?_⟩
    have h1 : (3:Int)^(height a+a) = 3^(height a+v+l)*3^(a-(v+l)) := by
      rw [←Int.pow_add,show height a+v+l+(a-(v+l))=height a+a by omega]
    have h2 : (3:Int)^(height a+v+l) = 3^height a * 3^(v+l) := by
      rw [Nat.add_assoc,Int.pow_add]
    rw [h,eq,h1,h2,Int.pow_add _ (height a) v,drift,drift]
    grind only

theorem summed (hj : 3 ≤ J) (jl : J ≤ l) (cl : ∀ i ≤ J, Clean (p+l) (U i))
    (sm : -(3:Int)^p ≤ 3^J*S ∧ 3^J*S ≤ 3^p) (f : Form U J p l c S)
    (j : Nat) (h : j < J) :
    ∃ z : Int, quo U p j = quo U p 0 + A j*c + 3^(l-j)*z := by
  induction j with
  | zero => exact ⟨0,by simp [A]⟩
  | succ j ih =>
    obtain ⟨w,g⟩ := ih (by omega)
    obtain ⟨z,t⟩ := restart hj jl cl sm f j h
    refine ⟨3*w+z,?_⟩
    rw [t,g,up,show l-j=l-(j+1)+1 by omega,Int.pow_succ]
    simp only [Int.natCast_add,Int.natCast_pow]
    grind only

theorem powerQuotients (ha : 1 ≤ a) (hx : x = u % 3^a) (range : v+l ≤ a)
    (cut : Cut x J v l c) (hj : 3 ≤ J) (jl : J ≤ l)
    (cl : ∀ i ≤ J, Clean (height a+v+l) (normalized a u i))
    (j : Nat) (h : j < J) :
    ∃ z : Int, quo (normalized a u) (height a+v) j =
      quo (normalized a u) (height a+v) 0 + A j*c + 3^(l-j)*z := by
  obtain ⟨S,sm,f⟩ := powerForm ha hx range cut
  exact summed hj jl cl sm f j h

end Erdos406Runs.Restart
