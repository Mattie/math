module

public import Normalize
public import CarryWords

@[expose] public section

/-! Reading the first two rows supplies the same signed slope digit for
all the remaining rows. Each step drops exactly the column just read. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Paired

def tidy : Nat → Int → Prop
  | 0, _ => True
  | n+1, z => z % 3 ≤ 1 ∧ tidy n (z/3)

def rows (n : Nat) (c w v : Int) : Coeff → State → Prop
  | [], [] => True
  | (a,b)::cs, t::ts =>
    tidy n ((t:Int)-a + w + a*(v-w) + b*c) ∧ rows n c w v cs ts
  | _, _ => n = 0

def survives (cs : Coeff) (ss : Bundle) (n : Nat) (c : Int) : Prop :=
  ∃ s ∈ ss, ∃ w v : Int, tidy n w ∧ tidy n v ∧ rows n c w v cs s

theorem tidy_zero (z : Int) : tidy 0 z := by trivial

theorem rows_zero (cs : Coeff) (s : State) (c w v : Int) : rows 0 c w v cs s := by
  induction cs generalizing s with
  | nil => cases s <;> simp [rows]
  | cons ab cs ih => cases s <;> simp [rows, tidy, ih]

theorem atEnd (cs : Coeff) (ss : Bundle) (c : Int) :
    survives cs ss 0 c ↔ ss.isEmpty = false := by
  cases ss with
  | nil => simp [survives]
  | cons s ss =>
    exact ⟨fun _ => rfl, fun _ => ⟨s,by simp,0,0,tidy_zero _,tidy_zero _,rows_zero ..⟩⟩

theorem tidy_step (n : Nat) (x y : Int) :
    tidy (n+1) (x+3*y) ↔ x % 3 ≤ 1 ∧ tidy n (x/3 + y) := by
  rw [tidy, Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ (by decide)]

theorem division (n a b t c u v : Nat) (z w r : Int) (hu : u ≤ 1) :
    let x := t + (2-u+v)*a + u + b*c
    tidy (n+1) ((t:Int)-a + (u+3*w) + a*((v+3*r)-(u+3*w)) + b*(c+3*z)) ↔
    (x % 3 == 2) = false ∧ tidy n (((x/3:Nat):Int)-a + w + a*(r-w) + b*z) := by
  intro x
  have e : (t:Int)-a + (u+3*w) + a*((v+3*r)-(u+3*w)) + b*(c+3*z) =
      (x:Int) + 3*(-(a:Int) + w + a*(r-w) + b*z) := by
    unfold x
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_sub (show u ≤ 2 by omega)]
    grind
  rw [e, tidy_step]
  have h : (x:Int) % 3 ≤ 1 ↔ (x % 3 == 2) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  rw [h, show (x:Int)/3 + (-(a:Int) + w + a*(r-w) + b*z) =
      ((x/3:Nat):Int)-a + w + a*(r-w) + b*z by omega]

theorem tick_iff (n c u v : Nat) (z w r : Int) (hu : u ≤ 1) (cs : Coeff) (s : State) :
    rows (n+1) (c+3*z) (u+3*w) (v+3*r) cs s ↔
    ∃ s', tick c u v cs s = some s' ∧ rows n z w r cs s' := by
  induction cs generalizing s with
  | nil => cases s <;> simp [rows, tick]
  | cons ab cs ih =>
    obtain ⟨a,b⟩ := ab
    cases s with
    | nil => simp [rows, tick]
    | cons t ts =>
      have q := division n a b t c u v z w r hu
      dsimp only at q
      rw [rows, q, ih, tick]
      dsimp only
      split
      · rename_i h
        simp [h]
      · rename_i h
        simp only [Bool.not_eq_true] at h
        cases e : tick c u v cs ts <;> simp [h, rows]

theorem mem_branch (cs : Coeff) (c : Nat) (s t : State) :
    t ∈ branch cs c s ↔ ∃ u v : Nat, u ≤ 1 ∧ v ≤ 1 ∧ tick c u v cs s = some t := by
  rw [branch, List.mem_filterMap]
  constructor
  · rintro ⟨⟨u,v⟩,h,e⟩
    refine ⟨u,v,?_,?_,e⟩ <;> simp at h <;> grind
  · rintro ⟨u,v,hu,hv,e⟩
    refine ⟨(u,v),?_,e⟩
    simp
    omega

theorem split_digit {x : Int} {n : Nat} (h : tidy (n+1) x) :
    ∃ (u : Nat) (w : Int), u ≤ 1 ∧ x = u+3*w ∧ tidy n w := by
  rw [tidy] at h
  exact ⟨(x%3).toNat,x/3,by omega,by omega,h.2⟩

theorem nextColumn (cs : Coeff) (ss : Bundle) (n c : Nat) (z : Int) :
    survives cs ss (n+1) (c + 3*z) ↔ survives cs (columnStep cs c ss) n z := by
  constructor
  · rintro ⟨s,hs,w,r,hw,hr,h⟩
    obtain ⟨u,w',hu,rfl,h1⟩ := split_digit hw
    obtain ⟨v,r',hv,rfl,h2⟩ := split_digit hr
    obtain ⟨s',e,h'⟩ := (tick_iff _ _ _ _ _ _ _ hu _ _).mp h
    exact ⟨s',List.mem_flatMap.mpr ⟨s,hs,(mem_branch ..).mpr ⟨u,v,hu,hv,e⟩⟩,w',r',h1,h2,h'⟩
  · rintro ⟨s',hs',w,r,hw,hr,h⟩
    obtain ⟨s,hs,ht⟩ := List.mem_flatMap.mp hs'
    obtain ⟨u,v,hu,hv,e⟩ := (mem_branch ..).mp ht
    exact ⟨s,hs,u+3*w,v+3*r,(tidy_step ..).mpr ⟨by omega,by simpa [show (u:Int)/3 = 0 by omega]⟩,
      (tidy_step ..).mpr ⟨by omega,by simpa [show (v:Int)/3 = 0 by omega]⟩,
      (tick_iff _ _ _ _ _ _ _ hu _ _).mpr ⟨s',e,h⟩⟩

theorem nextLetter (J : Nat) (ss : Bundle) (n : Nat) (b : Bool) (w : List Bool) :
    survives (constants (J-1)) ss (n+2) (coefficient (b::w)) ↔
    survives (constants (J-1)) (letter J ss b) n (coefficient w) := by
  rw [show coefficient (b::w) = ((2*b.toNat:Nat):Int) +
    3*(((2*b.toNat:Nat):Int) + 3*coefficient w) by rw [coefficient]; omega,
    nextColumn, nextColumn]
  simp only [survives, mem_letter]

end Erdos406Runs.Intervals.Paired

