module

public import FlagRange
public import TestSample
public import JetFibonacciArithmetic

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciPrimary Finset Polynomial Thin Function
namespace FibFrame.Gates
open Packed
variable {n : ℕ}

def finiteG : Label n → GoldenField[X]
  | .inl b => G b.val.1 b.val.2
  | .inr j => testG (gridStart n + j.val)

def finiteB (u v : ℤ) : Label n → GoldenField[X] × GoldenField[X]
  | .inl b => column b.val.1 b.val.2
  | .inr j => testColumn (gridStart n + j.val) u v

def moduli (J : ℕ) : Flag n → GoldenField[X]
  | none => X^J
  | some i => finiteG i

def directions (J : ℕ) (u v : ℤ) : Flag n → GoldenField[X] × GoldenField[X]
  | none => (1,minusJet.trunc J)
  | some i => finiteB u v i

theorem finite_monic (i : Label n) : (finiteG i).Monic := by
  cases i with
  | inl b => exact G_monic _ _
  | inr j => exact monic_X_sub_C _

theorem moduli_monic (J : ℕ) (i : Flag n) : (moduli J i).Monic := by
  cases i with
  | none => exact monic_X_pow _
  | some i => exact finite_monic i

theorem finite_deg (i : Label n) : (finiteG i).natDegree = weight i := by
  cases i with
  | inl b => exact degree_G _ _
  | inr j => exact natDegree_X_sub_C _

theorem finite_primitive (u : ℤ) {v : ℤ} (hv : v ≠ 0) (i : Label n) :
    PrimitiveMod (finiteG i) (finiteB u v i).1 (finiteB u v i).2 := by
  cases i with
  | inl b => exact primitive_column (mem_cells.mp b.property).1
  | inr j => exact test_primitive _ _ hv

theorem directions_primitive (J : ℕ) (u : ℤ) {v : ℤ} (hv : v ≠ 0) (i : Flag n) :
    PrimitiveMod (moduli J i) (directions J u v i).1 (directions J u v i).2 := by
  cases i with
  | none => exact ⟨1,0,by simp [directions]⟩
  | some i => exact finite_primitive _ hv i

theorem finite_X (i : Label n) : IsCoprime (finiteG i) X := by
  cases i with
  | inl b => exact G_coprime_X _ _
  | inr j =>
    have h : (X : GoldenField[X]).eval (goldenX (gridStart n+j.val)) ≠ 0 :=
      by rw [eval_X]; exact goldenX_nonzero _
    exact isCoprime_X_sub_C_of_eval_ne_zero h

theorem cross_coprime (b : (cells n : Type)) (j : Fin (gridCount n)) :
    IsCoprime (finiteG (Sum.inl b : Label n)) (finiteG (Sum.inr j : Label n)) :=
  (isCoprime_X_sub_C_of_eval_ne_zero (sample_separated (mem_cells.mp b.property).1 _
    (below_sample b.property j.val))).symm

theorem finite_coprime (n : ℕ) : Pairwise (IsCoprime on (finiteG (n := n))) := by
  rintro (a|i) (b|j) h
  · refine gate_coprime (mem_cells.mp a.property).1 (mem_cells.mp b.property).1 ?_
    by_contra! he
    exact h (congrArg Sum.inl (Subtype.ext (Prod.ext he.1 he.2)))
  · exact cross_coprime _ _
  · exact (cross_coprime _ _).symm
  · have hn : goldenX (gridStart n+i.val) ≠ goldenX (gridStart n+j.val) := by
      intro he
      exact h (congrArg Sum.inr (Fin.ext (Nat.add_left_cancel (test_inj he))))
    have he : (testG (gridStart n+j.val)).eval (goldenX (gridStart n+i.val)) ≠ 0 := by
      rw [testG,eval_sub,eval_X,eval_C]
      exact sub_ne_zero.mpr hn
    exact isCoprime_X_sub_C_of_eval_ne_zero he

theorem moduli_coprime (n J : ℕ) : Pairwise (IsCoprime on (moduli (n:=n) J)) := by
  rintro (_|i) (_|j) h
  · exact False.elim (h rfl)
  · exact (finite_X j).symm.pow_left
  · exact (finite_X i).pow_right
  · exact finite_coprime n (fun he => h (congrArg some he))

def equations (n J : ℕ) := (∑ i : Flag n, (moduli J i).natDegree) + J

theorem eqns_weight (n J : ℕ) :
    equations n J = 2*J + ∑ i : Label n, weight i := by
  rw [equations,Fintype.sum_option]
  simp only [moduli,natDegree_X_pow,finite_deg]
  omega

theorem eqns_total (n J : ℕ) :
    equations n J = 2*J + (∑ b ∈ cells n, degree b.1 b.2) + gridCount n := by
  rw [eqns_weight, Fintype.sum_sum_type, ← add_assoc]
  simp only [weight,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  rw [← sum_attach (cells n) (fun b => degree b.1 b.2)]
  rfl

end FibFrame.Gates
