module

public import Expansion

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass Finset
open scoped goldenRatio
namespace FibFrame.Gates
open Packed
open FibonacciSpacing FibonacciPrimary
variable {n J N k : ℕ}

open Matrix
def corrections (e : Expansion n) : Matrix (FiniteCoord n) (AnalyticCoord (jetLength n)) ℂ :=
  Matrix.of fun i a => Sum.elim (fun _ => 0) (fun t : Taylor n => -unspent e i t.val) a

def rowOperation (e : Expansion n) : Matrix (Row n) (Row n) ℂ :=
  fromBlocks 1 (corrections e) 0 (fromBlocks 1 0 0 (lowerMix e.mix))

theorem rowOperation_det {e : Expansion n} {u v : ℤ} (h : Realizes u v e) :
    (rowOperation e).det = 1 := by
  rw [rowOperation,det_fromBlocks_zero₂₁,det_one,det_fromBlocks_zero₂₁,det_one,lowerMix_det _ h.diag,
    one_mul,one_mul]

theorem paid_matrix {e : Expansion n} {u v : ℤ} (h : Realizes u v e) (p : Pick n) :
    rowOperation e * Matrix.of (fun i j => cleanEntry n u v i (p j)) =
      Matrix.of (fun i j => paidRow e i (p j)) := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  rcases i with i|(t|t)
  · simp only [rowOperation,fromBlocks_apply₁₁,fromBlocks_apply₁₂,Matrix.one_apply,ite_mul,
      one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,Matrix.of_apply,Fintype.sum_sum_type,
      corrections,Sum.elim_inl,Sum.elim_inr,sum_const_zero,zero_add,neg_mul,sum_neg_distrib]
    rw [realizes_finite h i (p j),freeRow,← Fin.sum_univ_eq_sum_range]
    change _ + _ + - (∑ t : Taylor n,
      unspent e i t.val * cEntry t.val (side (p j)) (topDeg n-exponent (p j))) = _
    abel
  · simp only [rowOperation,fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply,
      Matrix.of_apply,zero_mul,sum_const_zero,Fintype.sum_sum_type,fromBlocks_apply₁₁,
      fromBlocks_apply₁₂,Matrix.one_apply,ite_mul,one_mul,sum_ite_eq,mem_univ,ite_true,
      zero_add,add_zero,paid_minus]
    rfl
  · simp only [rowOperation,fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply,
      Matrix.of_apply,zero_mul,sum_const_zero,Fintype.sum_sum_type,zero_add,paid_plus]
    rfl

theorem expand_rows {α β : Type} [Fintype α] [DecidableEq α]
    (f : α → β → α → ℂ) (s : α → Finset β) :
    (Matrix.of fun i j => ∑ b ∈ s i, f i b j).det =
      ∑ t ∈ Fintype.piFinset s, (Matrix.of fun i j => f i (t i) j).det := by
  have h : (Matrix.of fun i j => ∑ b ∈ s i, f i b j) = Matrix.of (fun i => ∑ b ∈ s i, f i b) := by
    ext i j
    simp [Finset.sum_apply]
  rw [h]
  exact (Matrix.detRowAlternating (R:=ℂ) (n:=α)).toMultilinearMap.map_sum_finset f s

def choiceMatrix (e : Expansion n) (p : Pick n) (t : Row n → Choice) : Matrix (Row n) (Row n) ℂ :=
  Matrix.of fun i j => pieceEntry e i (t i) (p j)

theorem expanded_det {e : Expansion n} {u v : ℤ} (h : Realizes u v e) (p : Pick n) :
    baseDet n u v p = ∑ t ∈ Fintype.piFinset (options n), (choiceMatrix e p t).det := by
  rw [baseDet,← one_mul (Matrix.det _),← rowOperation_det h,← Matrix.det_mul,paid_matrix h]
  exact expand_rows (fun i a j => pieceEntry e i a (p j)) (options n)

end FibFrame.Gates
