module

public import IndexGateRankUnit

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass FibonacciSpacing
namespace FibFrame
open Packed

variable {R : Type*} [CommRing R]

theorem indexGateProduct_add (f : O →+* R) (x : R) (r s : ℕ) :
    indexGateProduct f x (r+s) =
      (indexGateProduct f (f Gates.t ^ r*x) s).mul (indexGateProduct f x r) := by
  induction s with
  | zero => simp [indexGateProduct,indexBlockProduct]
  | succ s ih =>
    rw [Nat.add_succ]
    unfold indexGateProduct at ih ⊢
    rw [indexBlockProduct,indexBlockProduct,ih,Block.mul_assoc,pow_add]
    have hg : f Gates.t ^ r * f Gates.t ^ s * x =
      f Gates.t ^ s * (f Gates.t ^ r*x) := by ring
    rw [hg]

theorem indexRootProduct_add {p e d : ℕ} (h : IndexRootParameters p e d)
    (w : ℤ) (a : Bool) (r s : ℕ) :
    indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w a) (r+s) =
      (indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d (w+4*(r:ℤ)) a) s).mul
        (indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w a) r) := by
  rw [indexGateProduct_add,Gates.indexRootPoint_advanceNat h]

theorem indexRootProduct_slice {p e d : ℕ} (h : IndexRootParameters p e d) (hd : 100 ≤ d)
    (w : ℤ) (a : Bool) (k r H : ℕ) (hle : k+r ≤ H)
    (hPair : IndexPairWitness d (w+4*(k:ℤ)) r) :
    indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w a) H = indexZeroBlock := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [indexRootProduct_add h,indexRootProduct_add h w a k r,
    indexRootPair_zero h _ a r hd hPair,indexBlock_zero_mul,indexBlock_mul_zero]

namespace Gates

theorem indexTail_at_reverse {p e d : ℕ} (h : IndexRootParameters p e d) (a : IndexLabel)
    (k n : ℕ) :
    (indexTail false k n).map (indexEval p e d a) =
      (indexGateProduct (indexRootReduce p e d)
        (indexRootPoint p e d (a.1+4*(k:ℤ)) a.2) n).adj := by
  unfold indexEval indexGateProduct
  rw [indexTail_reverse,indexRootPoint_advanceNat h]

theorem indexTail_at_forward {p e d : ℕ} (h : IndexRootParameters p e d) (a : IndexLabel)
    (k n : ℕ) :
    (indexTail true k n).map (indexEval p e d a) =
      indexGateProduct (indexRootReduce p e d)
        (indexRootPoint p e d (a.1-4*((k+n:ℕ):ℤ)) a.2) n := by
  unfold indexEval indexGateProduct
  have hh := indexTail_forward (indexRootReduce p e d)
    (indexRootPoint p e d (a.1-4*((k+n:ℕ):ℤ)) a.2) k n
  rw [indexRootPoint_advanceNat h,
    show a.1-4*((k+n:ℕ):ℤ)+4*((k+n:ℕ):ℤ)=a.1 by ring] at hh
  exact hh

def indexTail_start (pos : Bool) (w : ℤ) (k n : ℕ) : ℤ :=
  if pos then w-4*((k+n:ℕ):ℤ) else w+4*(k:ℤ)

theorem indexTail_root_zero {p e d : ℕ} (h : IndexRootParameters p e d) (hd : 100 ≤ d)
    (a : IndexLabel) (pos : Bool) (k n l r : ℕ) (hle : l+r ≤ n)
    (hPair : IndexPairWitness d (indexTail_start pos a.1 k n+4*(l:ℤ)) r) :
    (indexTail pos k n).map (indexEval p e d a) = indexZeroBlock := by
  have hh := indexRootProduct_slice h hd (indexTail_start pos a.1 k n) a.2 l r n hle hPair
  cases pos
  · rw [indexTail_at_reverse h]
    simp only [indexTail_start,Bool.false_eq_true,ite_false] at hh
    rw [hh]
    simp [indexZeroBlock,Block.adj]
  · rw [indexTail_at_forward h]
    exact hh

theorem indexForward_at {p e d : ℕ} (h : IndexRootParameters p e d) (a : IndexLabel) (n : ℕ) :
    (U true n).map (indexEval p e d a) =
      indexGateProduct (indexRootReduce p e d)
        (indexRootPoint p e d (a.1-4*(n:ℤ)) a.2) n := by
  have hh : indexTail true 0 n = U true n := by
    simpa only [Nat.zero_add,U_zero,Block.eye_mul] using (indexU_factor true 0 n).symm
  simpa [hh] using indexTail_at_forward h a 0 n

theorem indexReverse_at {p e d : ℕ} (h : IndexRootParameters p e d) (a : IndexLabel) (n : ℕ) :
    (U false n).map (indexEval p e d a) =
      (indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d a.1 a.2) n).adj := by
  have hh : indexTail false 0 n = U false n := by
    simpa only [Nat.zero_add,U_zero,Block.eye_mul] using (indexU_factor false 0 n).symm
  simpa [hh] using indexTail_at_reverse h a 0 n

end Gates
end FibFrame
