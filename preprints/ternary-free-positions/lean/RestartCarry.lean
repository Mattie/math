module

public import FirstZeroLow

@[expose] public section

/-! Adjacent differences of clean rows. At each step the two remainders
are taken at different powers of three. Their sum is also a difference
of two clean words. -/
set_option autoImplicit false
namespace Erdos406Runs.Restart
open Erdos406Runs.FirstZeroLow

abbrev Rows := Nat → Nat

def delta (U : Rows) (j : Nat) : Int := (U (j+1):Int) - U j
def rem (U : Rows) (p j : Nat) : Int :=
  (U (j+1) % 3^(p+j) : Nat) - ((U j % 3^(p+j) : Nat) : Int)
def quo (U : Rows) (p j : Nat) : Int :=
  (U (j+1) / 3^(p+j) : Nat) - ((U j / 3^(p+j) : Nat) : Int)
def Half (P x : Int) := -P < 2*x ∧ 2*x < P
def scale (p j : Nat) : Int := 3^(p+j)
def drift (S : Int) (j : Nat) := (3:Int)^(2*j+1)*S

variable {U : Rows} {p j J l : Nat} {S P : Int}

theorem split (U : Rows) (p j : Nat) :
    delta U j = scale p j*quo U p j + rem U p j := by
  have eq (n : Nat) : ((n%3^(p+j):Nat):Int)+scale p j*((n/3^(p+j):Nat):Int)=n := by
    simpa [scale] using congrArg Int.ofNat (Nat.mod_add_div n (3^(p+j)))
  have a := eq (U (j+1))
  have b := eq (U j)
  unfold delta quo rem
  rw [Int.mul_sub]
  omega

theorem base_pos (p j : Nat) : 0 < scale p j := Int.pow_pos (by decide)
theorem step_scale (p j : Nat) : scale p (j+1) = 3*scale p j := by
  simp only [scale,← Nat.add_assoc, Int.pow_succ']
theorem step_drift (S : Int) (j : Nat) : drift S (j+1) = 9*drift S j := by
  unfold drift
  rw [show 2*(j+1)+1=2+(2*j+1) by omega, Int.pow_add, Int.mul_assoc]
  rfl

theorem small_rem (cl : ∀ i ≤ J, Clean (p+l) (U i)) (jl : J ≤ l) (hj : j<J) :
    Half (scale p j) (rem U p j) := by
  have a := (cl j (by omega)).half (p+j) (by omega)
  have b := (cl (j+1) hj).half (p+j) (by omega)
  unfold Half scale rem
  rw [show (3:Int)^(p+j) = ((3^(p+j):Nat):Int) by simp]
  omega

theorem small_sum (cl : ∀ i ≤ J, Clean (p+l) (U i)) (jl : J ≤ l) (hj : j+1<J) :
    Half (scale p (j+1)) (rem U p (j+1) + rem U p j) := by
  let t := p+j
  have a := (cl j (by omega)).half t (by omega)
  have b := cl (j+1) (by omega) t (by unfold t; omega)
  have c := (cl (j+1+1) hj).half (t+1) (by unfold t; omega)
  have h := Nat.mul_le_mul_left (3^t) b
  rw [Nat.mul_one] at h
  have top : U (j+1)%3^(p+(j+1)) = U (j+1)%3^t + 3^t*(U (j+1)/3^t%3) := by
    rw [←Nat.add_assoc,Nat.pow_succ,Nat.mod_mul]
  unfold Half rem scale
  rw [top,← Nat.add_assoc p j 1,show (3:Int)^(p+j+1) = ((3^(t+1):Nat):Int) by simp [t]]
  have e : (3:Nat)^(t+1) = 3^t*3 := Nat.pow_succ ..
  clear top
  unfold t at *
  omega

def Jump (P r t z : Int) := ∃ k : Int, t - 3*r - z = P*k

private theorem choices {r t z : Int} (hp : 0<P)
    (a : Half P (3*r)) (b : Half P t) (small : -P ≤ 9*z ∧ 9*z ≤ P)
    (jump : Jump P r t z) :
    t = 3*r+z ∨ t = 3*r+z-P ∨ t = 3*r+z+P := by
  obtain ⟨k,h⟩ := jump
  unfold Half at a b
  have lt : k < 2 := by
    apply Int.lt_of_not_ge
    intro hh
    have := Int.mul_le_mul_of_nonneg_left hh (Int.le_of_lt hp)
    omega
  have gt : -2 < k := by
    apply Int.lt_of_not_ge
    intro hh
    have := Int.mul_le_mul_of_nonneg_left hh (Int.le_of_lt hp)
    omega
  rcases (show k=0 ∨ k= -1 ∨ k=1 by omega) with e|e|e <;> rw [e] at h <;> omega

/-- Two neighboring scales rule out a jump. We use the first two steps
together even to decide the first step. -/
theorem pair {r t v z : Int} (hp : 0<P)
    (a : Half P (3*r)) (b : Half P t) (c : Half (3*P) v)
    (ab : Half P (t+r)) (bc : Half (3*P) (v+t))
    (small : -P ≤ 27*z ∧ 27*z ≤ P)
    (j1 : Jump P r t z) (j2 : Jump (3*P) t v (9*z)) :
    t = 3*r+z ∧ v = 3*t+9*z := by
  have d := choices hp a b (by omega) j1
  have ht : Half (3*P) (3*t) := by unfold Half at *; omega
  have e := choices (by omega) ht c (by omega) j2
  unfold Half at *
  omega

/-- The second difference of rows below the required precision. -/
def Form (U : Rows) (J p l : Nat) (c S : Int) : Prop :=
  ∀ j, j+1 < J → ∃ k : Int,
    delta U (j+1) - 3*delta U j = drift (3^p*c+S) j + (3:Int)^(p+l)*k

theorem step_small (sm : -(3:Int)^p ≤ 3^J*S ∧ 3^J*S ≤ 3^p)
    (jj : j+2<J) :
    -scale p (j+1) ≤ 27*drift S j ∧ 27*drift S j ≤ scale p (j+1) := by
  have le : (3:Int)^(j+3) ≤ 3^J := by
    simpa using Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide : 0<3) (show j+3 ≤ J by omega))
  have a : -(3:Int)^p ≤ 3^(j+3)*S ∧ 3^(j+3)*S ≤ 3^p := by
    have h : (0:Int) ≤ 3^(j+3) := Int.le_of_lt (Int.pow_pos (by decide))
    have t : (0:Int) < 3^p := Int.pow_pos (by decide)
    rcases Int.le_total 0 S with u|u
    · have := Int.mul_nonneg h u
      have := Int.mul_le_mul_of_nonneg_right le u
      omega
    · have z := Int.mul_nonneg h (show 0 ≤ -S by omega)
      have f := Int.mul_le_mul_of_nonneg_right le (show 0 ≤ -S by omega)
      rw [Int.mul_neg] at z
      rw [Int.mul_neg,Int.mul_neg] at f
      omega
  have e : 27 * drift S j = 3^(j+1) * ((3:Int)^(j+3)*S) := by
    rw [drift,←Int.mul_assoc,←Int.mul_assoc,←Int.pow_add,
      show j+1+(j+3)=3+(2*j+1) by omega,Int.pow_add (3:Int) 3 (2*j+1)]
    rfl
  have nn : (0:Int) ≤ 3^(j+1) := Int.le_of_lt (Int.pow_pos (by decide))
  rw [e,scale,Int.pow_add,Int.mul_comm ((3:Int)^p)]
  have low := Int.mul_le_mul_of_nonneg_left a.1 nn
  rw [Int.mul_neg] at low
  exact ⟨low,Int.mul_le_mul_of_nonneg_left a.2 nn⟩

variable {c : Int}

theorem jump_eq (f : Form U J p l c S) (jl : J ≤ l) (hj : j+1<J) :
    ∃ z : Int, rem U p (j+1)-3*rem U p j-drift S j =
      scale p (j+1)*(3^j*c+3^(l-(j+1))*z-(quo U p (j+1)-quo U p j)) := by
  obtain ⟨z,h⟩ := f j hj
  have fac : (3:Int)^(p+l) = scale p (j+1)*3^(l-(j+1)) := by
    rw [scale,←Int.pow_add,show p+(j+1)+(l-(j+1))=p+l by omega]
  have g : drift (3^p*c+S) j = scale p (j+1)*(3^j*c)+drift S j := by
    rw [drift,drift,Int.mul_add,←Int.mul_assoc,←Int.mul_assoc,scale,←Int.pow_add,←Int.pow_add,
        show 2*j+1+p=p+(j+1)+j by omega]
  rw [split U p (j+1),split U p j,fac,g,step_scale] at h
  refine ⟨z,?_⟩
  rw [step_scale]
  grind only

theorem aligned (hj : 3 ≤ J) (jl : J ≤ l) (cl : ∀ i ≤ J, Clean (p+l) (U i))
    (sm : -(3:Int)^p ≤ 3^J*S ∧ 3^J*S ≤ 3^p) (f : Form U J p l c S) :
    ∀ j, j+1 < J → rem U p (j+1)=3*rem U p j+drift S j := by
  have jump (i : Nat) (hi : i+1<J) :
      Jump (scale p (i+1)) (rem U p i) (rem U p (i+1)) (drift S i) := by
    obtain ⟨z,t⟩ := jump_eq f jl hi
    exact ⟨_,t⟩
  have adj (i : Nat) (h : i+2<J) :
      rem U p (i+1)=3*rem U p i+drift S i ∧
      rem U p (i+2)=3*rem U p (i+1)+drift S (i+1) := by
    rw [step_drift]
    apply pair (base_pos p (i+1)) _ (small_rem cl jl (by omega)) _
      (small_sum cl jl (by omega)) _ (step_small sm h) (jump i (by omega)) _
    · rw [step_scale]
      have := small_rem (j:=i) cl jl (by omega)
      unfold Half at *
      omega
    · rw [← step_scale]
      exact small_rem cl jl h
    · rw [← step_scale]
      exact small_sum cl jl h
    · rw [← step_scale,←step_drift]
      exact jump (i+1) h
  rintro (_|i) h
  · exact (adj 0 hj).1
  · exact (adj i h).2

/-- Reading the differences starting one place later in each successive
row removes the earlier digits completely. -/
theorem restart (hj : 3 ≤ J) (jl : J ≤ l) (cl : ∀ i ≤ J, Clean (p+l) (U i))
    (sm : -(3:Int)^p ≤ 3^J*S ∧ 3^J*S ≤ 3^p) (f : Form U J p l c S)
    (j : Nat) (h : j+1 < J) :
    ∃ z : Int, quo U p (j+1)=quo U p j+3^j*c+3^(l-(j+1))*z := by
  obtain ⟨z,t⟩ := jump_eq f jl h
  rw [show rem U p (j+1)-3*rem U p j-drift S j=0 by have := aligned hj jl cl sm f j h; omega] at t
  have z0 := (Int.mul_eq_zero.mp t.symm).resolve_left (Int.ne_of_gt (base_pos _ _))
  exact ⟨z,by omega⟩

end Erdos406Runs.Restart
