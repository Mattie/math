module

public import PointGap
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass Finset
open scoped goldenRatio
namespace FibFrame.Gates
open Packed

open Matrix
section
variable {α : Type} [Fintype α] [DecidableEq α] {β : α → Type}
  [∀ a, DecidableEq (β a)] [∀ a, Fintype (β a)]

def sliceEquiv (a : α) : β a ≃ {i : Σ a, β a // i.fst = a} where
  toFun i := ⟨⟨a,i⟩,rfl⟩
  invFun i := cast (congrArg β i.property) i.val.2
  left_inv i := rfl
  right_inv := by rintro ⟨⟨b,j⟩,h⟩; change b = a at h; subst b; rfl

theorem det_fibers (M : ∀ a : α, Matrix (β a) (β a) ℂ) :
    (blockDiagonal' M).det = ∏ a, (M a).det := by
  let _ : LinearOrder α := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have ha : BlockTriangular (blockDiagonal' M) Sigma.fst := by
    intro i j h
    exact blockDiagonal'_apply_ne M i.2 j.2 h.ne'
  rw [ha.det_fintype]
  refine prod_congr rfl fun a _ => ?_
  rw [← det_submatrix_equiv_self (sliceEquiv a)]
  congr 1
  ext i j
  exact blockDiagonal'_apply_eq M a i j

omit [∀ a, DecidableEq (β a)] in
theorem apply_fiber {ι : Type} (M : ∀ a : α, Matrix (β a) (β a) ℂ)
    (A : Matrix (Σ a, β a) ι ℂ) (a : α) (i : β a) (j : ι) :
    (blockDiagonal' M * A) ⟨a,i⟩ j = ∑ k, M a i k * A ⟨a,k⟩ j := by
  rw [Matrix.mul_apply,Fintype.sum_sigma,sum_eq_single a]
  · simp only [blockDiagonal'_apply_eq]
  · intro c _ h
    exact sum_eq_zero fun k _ => by rw [blockDiagonal'_apply_ne M _ _ h.symm,zero_mul]
  · simp
end

def evaluationMatrix (n : ℕ) (dual : Bool) : Matrix (RootIndex n) (RootIndex n) ℂ :=
  blockDiagonal' (fun b : (cells n : Type) => vandermonde (site dual b.val))

theorem evaluation_det (n : ℕ) (dual : Bool) :
    (evaluationMatrix n dual).det =
      ∏ b : (cells n : Type), ∏ i : Fiber b.val, ∏ j ∈ Ioi i,
        (site dual b.val j - site dual b.val i) := by
  rw [evaluationMatrix,det_fibers]
  simp only [det_vandermonde]

theorem evaluation_apply {n : ℕ} {ι : Type} (A : Matrix (RootIndex n) ι ℂ) (dual : Bool)
    (b : (cells n : Type)) (i : Fiber b.val) (j : ι) :
    (evaluationMatrix n dual * A) ⟨b,i⟩ j =
      ∑ k : Fiber b.val, (site dual b.val i)^k.val * A ⟨b,k⟩ j := by
  rw [evaluationMatrix,apply_fiber]
  rfl

theorem evaluation_pair {K : ℝ} (hK : 0 ≤ K) (hs : Separated K) (n : ℕ) :
    Real.exp (-(16*K) * Fintype.card (RootIndex n)) ≤
      ‖(evaluationMatrix n false).det‖ * ‖(evaluationMatrix n true).det‖ := by
  rw [evaluation_det,evaluation_det]
  simp only [site,Bool.false_eq_true,ite_false,ite_true,norm_prod]
  rw [← prod_mul_distrib]
  have he : (Fintype.card (RootIndex n):ℝ) =
      ∑ b : (cells n : Type), ∑ _i : Fiber b.val, (1:ℝ) := by
    simp [RootIndex,Fiber,Fintype.card_sigma]
  rw [he,mul_sum,Real.exp_sum]
  refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun b _ => ?_
  rw [← prod_mul_distrib,mul_sum,Real.exp_sum]
  refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => ?_
  rw [← prod_mul_distrib,mul_one]
  have hh : ((Ioi i).card : ℝ) ≤ 16 := by
    have ha := card_le_univ (Ioi i)
    have hh' : Fintype.card (Fiber b.val) ≤ 16 := by
      rw [Fintype.card_fin,natDegree_poly]
      exact (steps _ _).2.2.2.1
    exact_mod_cast ha.trans hh'
  calc
    _ ≤ Real.exp (∑ _j ∈ Ioi i, -K) := by
      rw [Real.exp_le_exp,sum_const,nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_right hh hK]
    _ ≤ _ := by
      rw [Real.exp_sum]
      refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun j hj => ?_
      have hb := (mem_cells_real.mp b.property).1
      simpa using hs hb hb j i ((point_inj _).ne (mem_Ioi.mp hj).ne')

end FibFrame.Gates
