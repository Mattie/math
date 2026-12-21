module

public import Projective
public import SampleFrame
public import GateTransport

@[expose] public section

/- Samples use half the even index as the coordinate of the geometric
progression. The column includes precisely the common integral multiplier. -/
set_option autoImplicit false
noncomputable section
open Polynomial Thin
namespace FibFrame.Gates
open Packed

def testG (i : ℕ) := X - C (goldenX i)
def testZ (i : ℕ) (u v : ℤ) : GoldenField × GoldenField :=
  (multiplier (2*i):GoldenField) • V i u v
def testColumn (i : ℕ) (u v : ℤ) :=
  (C (testZ i u v).1,C (testZ i u v).2)
def orderZ (i : ℕ) (u v : ℤ) := FibonacciSample.Z (2*i) (dvd_mul_right 2 i) u v

theorem orderZ_incl (i : ℕ) (u v : ℤ) :
    Prod.map goldenOrderIncl goldenOrderIncl (orderZ i u v) = testZ i u v :=
  FibonacciSample.Z_incl (2*i) _ u v

theorem testZ_ne (i : ℕ) (u : ℤ) {v : ℤ} (hv : v ≠ 0) :
    (testZ i u v).1 ≠ 0 ∨ (testZ i u v).2 ≠ 0 := by
  have hm : (multiplier (2*i):GoldenField) ≠ 0 := by exact_mod_cast (multiplier_pos _).ne'
  have h := test_pair_nonzero (6*(2*i)) (2*i/2) (2*i) u v (by exact_mod_cast hv)
  simp only [testZ,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,V,FibFrame.column,
    Prod.map_fst,Prod.map_snd,stage,add_zero]
  rcases h with h|h
  · exact .inl (mul_ne_zero hm ((map_ne_zero_iff _ (Rat.castHom GoldenField).injective).mpr h))
  · exact .inr (mul_ne_zero hm ((map_ne_zero_iff _ (Rat.castHom GoldenField).injective).mpr h))

theorem test_primitive (i : ℕ) (u : ℤ) {v : ℤ} (hv : v ≠ 0) :
    PrimitiveMod (testG i) (testColumn i u v).1 (testColumn i u v).2 :=
  primitive_sample_column _ _ _ (testZ_ne i u hv)

theorem test_vanish_iff (i : ℕ) (u v : ℤ) (A : GoldenField[X] × GoldenField[X]) :
    testG i ∣ Thin.contract A (testColumn i u v).1 (testColumn i u v).2 ↔
    A.1.eval (goldenX i)*(V i u v).1 + A.2.eval (goldenX i)*(V i u v).2 = 0 := by
  rw [testG,dvd_iff_isRoot,IsRoot.def]
  simp only [Thin.contract,eval_add,eval_mul,testColumn,testZ,eval_C,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul]
  have hm : (multiplier (2*i):GoldenField) ≠ 0 := by exact_mod_cast (multiplier_pos _).ne'
  rw [mul_left_comm _ (multiplier (2*i):GoldenField),mul_left_comm _ (multiplier (2*i):GoldenField)
    ((V i u v).2),← mul_add,mul_eq_zero,or_iff_right hm]

theorem test_next (i : ℕ) : τ*goldenX i = goldenX (i+1) := (pow_succ' τ i).symm

theorem eval_transfer {K : Type*} [Field K] (A : K[X] × K[X]) (M : Block K[X])
    (x c : K) (z : K × K) :
    let B := transferRow c M.a M.b M.c M.d A
    B.1.eval x*z.1 + B.2.eval x*z.2 =
    A.1.eval (c*x)*((M.map (evalRingHom x)).act z).1 +
    A.2.eval (c*x)*((M.map (evalRingHom x)).act z).2 := by
  simp only [transferRow,eval_add,eval_mul,eval_comp,eval_C,eval_X,Block.act,
    Block.map,coe_evalRingHom]
  ring

theorem test_step {i : ℕ} {u v : ℤ} {A : GoldenField[X] × GoldenField[X]}
    (hv : v ≠ 0)
    (ha : testG i ∣ Thin.contract A (testColumn i u v).1 (testColumn i u v).2)
    (hb : testG (i+1) ∣ Thin.contract A (testColumn (i+1) u v).1 (testColumn (i+1) u v).2) :
    testG i ∣ rowDet A (transferRow τ T.a T.b T.c T.d A) := by
  apply dvd_rowDet_of_primitive (test_primitive i u hv) ha
  rw [test_vanish_iff,eval_transfer A T]
  have hx := transfer_T i u v
  rw [atX] at hx
  rw [test_next,hx,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_eq_mul,
    mul_left_comm _ (factorT i),mul_left_comm _ (factorT i) ((V (i+1) u v).2),
    ← mul_add,(test_vanish_iff _ _ _ _).mp hb,mul_zero]

theorem test_inj : Function.Injective goldenX := by
  intro a b he
  have h : τ^(a:ℤ) = τ^(b:ℤ) := by rw [zpow_natCast,zpow_natCast];exact he
  exact_mod_cast τ_inj h

end FibFrame.Gates
