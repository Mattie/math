module

public import CleanEntries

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
section
variable {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq β]

def extendFirst (A : Matrix α α ℂ) : Matrix (α ⊕ β) (α ⊕ β) ℂ :=
  fromBlocks A 0 0 1

theorem extend_inl (A : Matrix α α ℂ) (M : Matrix (α ⊕ β) γ ℂ) (i : α) (j : γ) :
    (extendFirst (β:=β) A * M) (.inl i) j = (A * M.submatrix Sum.inl id) i j := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.mul_apply]
  simp [extendFirst]

theorem extend_inr (A : Matrix α α ℂ) (M : Matrix (α ⊕ β) γ ℂ) (i : β) (j : γ) :
    (extendFirst (β:=β) A * M) (.inr i) j = M (.inr i) j := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  simp [extendFirst,Matrix.one_apply]

theorem extend_det [DecidableEq α] (A : Matrix α α ℂ) :
    (extendFirst (β:=β) A).det = A.det := by
  rw [extendFirst,det_fromBlocks_zero₂₁,det_one,mul_one]

end

def evaluationOp (n : ℕ) (dual : Bool) : Matrix (Row n) (Row n) ℂ :=
  extendFirst (extendFirst (evaluationMatrix n dual) (β:=Grid n))

theorem evaluationOp_det (n : ℕ) (dual : Bool) :
    (evaluationOp n dual).det = (evaluationMatrix n dual).det := by
  rw [evaluationOp,extend_det,extend_det]

def original (n : ℕ) (dual : Bool) (u v : ℤ) : Matrix (Row n) (Col n) ℂ :=
  placeEntries n (jetLength n) (topDeg n) u v dual

theorem adjusted_entry (n : ℕ) (dual : Bool) (u v : ℤ) (i : Row n) (q : Col n) :
    rowAdj dual i * (evaluationOp n dual * original n dual u v) i q =
    rowShift dual i * cleanEntry n u v (rowPerm n dual i) (colPerm n dual q) := by
  rcases i with (i|i)|a
  · rw [evaluationOp,extend_inl,extend_inl]
    cases dual <;> exact (evaluated_gate _ _ u v _ i.1 i.2 q).trans (gate_shifted _ i q)
  · rw [evaluationOp,extend_inl,extend_inr,rowAdj,one_mul,Matrix.submatrix_apply,id_eq,
      original,placeEntries,Matrix.map_apply,basis_sample]
    · cases dual <;> exact sample_shifted _ i q u v
    · simp
  · rw [evaluationOp,extend_inr,rowAdj,rowShift,one_mul,one_mul]
    · exact jet_shifted n dual u v a q
    · simp

theorem det_original (dual : Bool) (u v : ℤ) (p : Pick n) :
    (selected (original n dual u v) p).det = placeMap dual (minors n u v p) := by
  rw [minors,minorValue,RingHom.map_det]
  rfl

theorem selected_apply_op {α β : Type} [Fintype α] (A : Matrix α α ℂ) (M : Matrix α β ℂ)
    (p : α ↪ β) : selected (A*M) p = A * selected M p := by
  ext i j
  rfl

theorem abs_permute {α : Type} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (M : Matrix α α ℂ) : ‖(M.submatrix σ id).det‖ = ‖M.det‖ := by
  rw [det_permute,norm_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

theorem place_identity (dual : Bool) (u v : ℤ) (p : Pick n) :
    ‖∏ i : Row n, rowAdj dual i‖ * (‖(evaluationMatrix n dual).det‖ * ‖placeMap dual (minors n u v p)‖) =
      ‖∏ i : Row n, rowShift dual i‖ * ‖baseDet n u v (pickPlace dual p)‖ := by
  let M := selected (evaluationOp n dual * original n dual u v) p
  let A := Matrix.of (fun i j => cleanEntry n u v i (pickPlace dual p j))
  have he : Matrix.of (fun i j => rowAdj dual i * M i j) =
      Matrix.of (fun i j => rowShift dual i * (A.submatrix (rowPerm n dual) id) i j) :=
    Matrix.ext (fun i j => adjusted_entry n dual u v i (p j))
  have hd := congrArg (fun B => ‖Matrix.det B‖) he
  rw [det_mul_column,det_mul_column,norm_mul,norm_mul,abs_permute] at hd
  have hm : M.det = (evaluationMatrix n dual).det * placeMap dual (minors n u v p) := by
    dsimp only [M]
    rw [selected_apply_op,det_mul,evaluationOp_det,det_original]
  rw [hm,norm_mul] at hd
  exact hd

end FibFrame.Gates
