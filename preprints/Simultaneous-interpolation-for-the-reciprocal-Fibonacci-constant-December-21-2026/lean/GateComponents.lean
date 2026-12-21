module

public import GateData

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
open Polynomial FibonacciMass
noncomputable section
namespace FibFrame.Gates
open Packed Packed.Code

instance : LawfulBEq Mode where
  eq_of_beq := by intro a b h; cases a <;> cases b <;> first | rfl | contradiction
  rfl := by intro a; cases a <;> rfl

def seedCoeff (b : Cell) := signed (minus b.1 b.2) (q ^ (b.2 / divisor b.1 b.2))
def seed (b : Cell) : O[X] := form (cut b.1 b.2) (step b.1 b.2) (seedCoeff b)

def seedCode (b : Cell) : Code :=
  let e := step b.1 b.2
  let z := seedCoeff b
  if cut b.1 b.2 then term (2*e)+const z*term e+const (z^2)
    else term e-const z

def product : List Cell → Code
  | [] => 1
  | b::bs => seedCode b * product bs

def group (j : ℕ) := catalogue.filter fun b => depth b == j

theorem seedCode_poly (b : Cell) : (seedCode b).poly = seed b := by
  simp only [seedCode,seed,form]
  split <;> rfl

theorem product_poly (bs : List Cell) : (product bs).poly = (bs.map seed).prod := by
  induction bs with
  | nil => simp [product]
  | cons a l ih => simp [product,ih,seedCode_poly]

theorem catalogue_nodup : catalogue.Nodup := by decide +kernel

theorem catalogue_in_window (b : Cell) (hb : b ∈ catalogue) : Window b := by
  have h : catalogue.all (fun c => decide (Window c)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h b hb)

theorem mem_catalogue (b : Cell) (hb : Window b) : b ∈ catalogue := by
  have h : ∀ m : Mode, ∀ i : Fin 18, Window (m,i.val) → (m,i.val) ∈ catalogue := by
    intro m
    cases m <;> decide +kernel
  rcases b with ⟨m,i⟩
  have hi : i < 18 := by
    cases m <;> simp [Window,start,Mode.slope] at hb <;> omega
  exact h m ⟨i,hi⟩ hb

theorem mem_group {j : ℕ} {b : Cell} :
    b ∈ group j ↔ b ∈ catalogue ∧ depth b = j := by simp [group]

theorem group_divides {j : ℕ} (hj : 4 ≤ j) (hj' : j ≤ 51) :
    ((group j).map seed).prod ∣ X^48-C (q^j) := by
  have h : ∀ i : Fin 48, Code.agrees (term 48 - const (q^(i.val+4)))
      (product (group (i.val+4)) * cofactor (i.val+4)) = true := by decide +kernel
  let i : Fin 48 := ⟨j-4,by omega⟩
  have he := Code.eq (h i)
  rw [show i.val+4=j by dsimp [i];omega,Code.poly_sub,Code.poly_term,
    Code.poly_const,Code.poly_mul,product_poly] at he
  exact ⟨_,he⟩

end FibFrame.Gates
