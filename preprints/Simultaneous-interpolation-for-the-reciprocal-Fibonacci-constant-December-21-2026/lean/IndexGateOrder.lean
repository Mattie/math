module

public import GateRange
public import IndexGateResultant
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass
open scoped BigOperators
namespace FibFrame.Gates
open Packed FibonacciSpacing

def indexRadius (b : Cell) : ℚ := (b.2:ℚ) / (2*b.1.slope:ℕ)

def indexSign (m : Mode) : ℕ := if m.positive then 0 else 1

def indexKey (n : ℕ) (b : (cells n : Type)) :
    ℕ ×ₗ (ℚ ×ₗ Fin (Fintype.card (cells n : Type))) :=
  toLex (indexSign b.val.1, toLex (indexRadius b.val,Fintype.equivFin _ b))

theorem indexKey_inj (n : ℕ) : Function.Injective (indexKey n) := by
  intro b c h
  exact (Fintype.equivFin _).injective (congrArg (fun x => (ofLex (ofLex x).2).2) h)

local instance indexCellOrder (n : ℕ) : LinearOrder (cells n : Type) :=
  LinearOrder.lift' (indexKey n) (indexKey_inj n)

def indexOrder (n : ℕ) : Fin (Fintype.card (cells n : Type)) ≃ (cells n : Type) :=
  (Finset.univ.orderIsoOfFin (Finset.card_univ (α := (cells n : Type)))).toEquiv.trans
    (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _))

def indexCells (n : ℕ) (i : Fin (Fintype.card (cells n : Type))) : Cell :=
  (indexOrder n i).val

theorem indexCells_inj (n : ℕ) : Function.Injective (indexCells n) :=
  Subtype.val_injective.comp (indexOrder n).injective

theorem indexCells_allowed (n : ℕ) (i : Fin (Fintype.card (cells n : Type))) :
    allowed (indexCells n i).1 (indexCells n i).2 :=
  (mem_cells.mp (indexOrder n i).property).1

theorem indexOrder_mono (n : ℕ) : Monotone (indexOrder n) := by
  intro i j hij
  change ((Finset.univ.orderIsoOfFin (Finset.card_univ (α := (cells n : Type)))) i).val ≤
    ((Finset.univ.orderIsoOfFin (Finset.card_univ (α := (cells n : Type)))) j).val
  exact (Finset.univ.orderIsoOfFin (Finset.card_univ (α := (cells n : Type)))).monotone hij

theorem indexCells_radius (n : ℕ) {i j : Fin (Fintype.card (cells n : Type))}
    (h : i ≤ j) (hs : (indexCells n i).1.positive = (indexCells n j).1.positive) :
    indexRadius (indexCells n i) ≤ indexRadius (indexCells n j) := by
  have hkey : indexKey n (indexOrder n i) ≤ indexKey n (indexOrder n j) := indexOrder_mono n h
  change (ofLex (ofLex (indexKey n (indexOrder n i))).2).1 ≤
    (ofLex (ofLex (indexKey n (indexOrder n j))).2).1
  apply Prod.Lex.monotone_fst
  apply (Prod.Lex.le_iff'.mp hkey).2
  change indexSign (indexCells n i).1 = indexSign (indexCells n j).1
  simp only [indexSign,hs]

theorem indexCells_height (n : ℕ) (i j : Fin (Fintype.card (cells n : Type)))
    (h : i ≤ j) (hs : (indexCells n i).1.positive = (indexCells n j).1.positive) :
    height (indexCells n i).1 (indexCells n i).2 ≤ height (indexCells n j).1 (indexCells n j).2 := by
  have hv := Nat.floor_mono (indexCells_radius n h hs)
  simp only [indexRadius,Rat.natFloor_natCast_div_natCast] at hv
  exact Nat.add_le_add_right hv 2

theorem indexCells_positive_first (n : ℕ) {i j : Fin (Fintype.card (cells n : Type))}
    (hi : (indexCells n i).1.positive = true) (hj : (indexCells n j).1.positive = false) :
    i < j := by
  by_contra! hh
  have hkey : indexKey n (indexOrder n j) ≤ indexKey n (indexOrder n i) := indexOrder_mono n hh
  have hv := Prod.Lex.monotone_fst _ _ hkey
  change indexSign (indexCells n j).1 ≤ indexSign (indexCells n i).1 at hv
  simp [indexSign,hi,hj] at hv

end FibFrame.Gates
