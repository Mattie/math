module

public import GateMatrix
public import GatePresent
public import NoBase

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass
namespace FibFrame.Gates
open Packed

section Ring
variable {R : Type*} [CommRing R] [IsDomain R]
theorem factor_present (pos : Bool) (j : ℕ) (f : GoldenField[X] →+* R) :
    present ((factor pos j).map f) := by
  have he : ∀ M : Block GoldenField[X], f M.a ≠ 0 ∨ f M.d ≠ 0 →
      present (M.map f) ∧ present (M.adj.map f) := by
    intro M h
    simp only [present,Block.map,Block.adj]
    tauto
  have hd : f (T.map (rotate (place pos j))).a ≠ 0 ∨
      f (T.map (rotate (place pos j))).d ≠ 0 := diagonal_ne (along f (place pos j))
  rw [factor_eq]
  split
  · exact (he _ hd).1
  · exact (he _ hd).2

theorem walk_present {m : Mode} {r : ℕ} (hr : allowed m r)
    {f : GoldenField[X] →+* R} (hf : f (G m r) = 0) (n : ℕ) :
    present ((walk m.positive n).map f) := by
  refine (present_sequence (fun i => (walk m.positive i).map f)
    (fun i => (factor m.positive i).map f) (slot m r) ?_ ?_
    (fun i => factor_present _ i f) ?_ n).1
  · rw [walk_zero,Block.map_eye]
  · intro j
    rw [walk_step,Block.map_mul]
  · intro j
    rw [← Block.map_det,factor_det]
    exact (determinant_at_gate hr hf (place m.positive j)).trans ((slot_loc hr).2 j)
end Ring

def path (m : Mode) (r : ℕ) := walk m.positive (height m r)
def integralPath (m : Mode) (r : ℕ) := U m.positive (height m r)

theorem path_det {m : Mode} {r : ℕ} (hr : allowed m r) : G m r ∣ (path m r).det :=
  gate_divides_walk hr le_rfl

theorem path_pick {m : Mode} {r : ℕ} (hr : allowed m r) :
    ∃ j : ℕ, j ≤ 16 ∧ PrimitiveMod (G m r)
      (chooseColumn (path m r) j).1 (chooseColumn (path m r) j).2 := by
  obtain ⟨j,hj,hp⟩ :=
    choose_exists (G m r) (G_monic m r).ne_zero (path m r)
      (fun x hx => walk_present hr (f := (aeval x).toRingHom) hx _)
  rw [degree_G] at hj
  exact ⟨j,hj.trans (steps m r).2.2.2.1,hp⟩

def pick (m : Mode) (r : ℕ) := if h : allowed m r then (path_pick h).choose else 0
def column (m : Mode) (r : ℕ) := chooseColumn (path m r) (pick m r)
def integralColumn (m : Mode) (r : ℕ) := chooseColumn (integralPath m r) (pick m r)

theorem pick_le (m : Mode) (r : ℕ) : pick m r ≤ 16 := by
  unfold pick
  split
  · rename_i h
    exact (path_pick h).choose_spec.1
  · decide

theorem primitive_column {m : Mode} {r : ℕ} (hr : allowed m r) :
    PrimitiveMod (G m r) (column m r).1 (column m r).2 := by
  rw [column,pick,dite_eq_left hr]
  exact (path_pick hr).choose_spec.2

theorem column_eq (m : Mode) (r : ℕ) :
    column m r = (inclPoly (integralColumn m r).1,inclPoly (integralColumn m r).2) := by
  have eqn (M : Block O[X]) (j : ℕ) :
      chooseColumn (M.map inclPoly) j =
        (inclPoly (chooseColumn M j).1,inclPoly (chooseColumn M j).2) := by
    simp [chooseColumn,Block.map]
  exact eqn (integralPath m r) (pick m r)

end FibFrame.Gates
