module

public import IndexChargeCubic
public import SamplePathIdeal

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass FibonacciPrimary
open FibonacciSample (ModGolden ratioU q_order)
namespace FibFrame.Gates
open Packed Packed.Code

variable {p e d : ℕ}

theorem index_q_mul_alpha : q * alpha = beta := by
  apply QuadraticAlgebra.ext <;> decide +kernel

theorem index_root_alpha_unit (p e d : ℕ) :
    IsUnit (indexRootReduce p e d alpha) := by
  have h : alpha = (FibonacciSample.alphaU ℤ).val := rfl
  rw [h]
  exact (FibonacciSample.alphaU ℤ).isUnit.map _

theorem index_root_ratio_pow (h : IndexRootParameters p e d) (j : ℕ) :
    (indexRootReduce p e d q)^j = indexZPower p e d (2*(j:ℤ)) := by
  unfold indexZPower
  rw [h.z_coeff,← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val,← pow_mul,
    show (2:ℤ)*(j:ℤ) = ((2*j:ℕ):ℤ) by push_cast; rfl,zpow_natCast]

theorem index_root_F_unit (h : IndexRootParameters p e d) (w : ℤ) (s : Bool) (i j : ℕ)
    (hn : ¬ (2*(d:ℤ)) ∣ (i:ℤ)*w+2*j) :
    IsUnit ((F i j i).run (indexRootReduce p e d) (indexRootPoint p e d w s)) := by
  let f := indexRootReduce p e d
  let x := (indexRootPoint p e d w s : IndexRootRing p e d)
  have hF : (F i j i).run f x = (f alpha)^j * (x^(2*i) - (f q)^j) := by
    simp only [F,run_sub,run_mul,run_const,run_term,map_pow,Nat.sub_self,pow_zero,mul_one,← two_mul]
    rw [← show f q * f alpha = f beta by rw [← map_mul,index_q_mul_alpha],mul_pow]
    ring
  rw [hF]
  apply ((index_root_alpha_unit p e d).pow j).mul
  change IsUnit ((indexRootPoint p e d w s : IndexRootRing p e d)^(2*i) - (indexRootReduce p e d q)^j)
  rw [indexPoint_power_even,index_root_ratio_pow h]
  apply indexZPower_sub_unit h
  convert hn using 1; ring

theorem index_root_L_unit (h : IndexRootParameters p e d) (w : ℤ) (s : Bool)
    (hn : ¬ (2*(d:ℤ)) ∣ w+d+2) :
    IsUnit ((L 1 1 1).run (indexRootReduce p e d) (indexRootPoint p e d w s)) := by
  let f := indexRootReduce p e d
  let x := (indexRootPoint p e d w s : IndexRootRing p e d)
  have hF : (L 1 1 1).run f x = f alpha * (x^(2*1) + (f q)^1) := by
    simp only [L,run_add,run_mul,run_const,run_term,Nat.sub_self,pow_zero,
      one_add_one_eq_two,pow_one,Nat.reduceMul,mul_add]
    rw [← show f q * f alpha = f beta by rw [← map_mul,index_q_mul_alpha]]
    ring
  rw [hF]
  apply (index_root_alpha_unit p e d).mul
  change IsUnit ((indexRootPoint p e d w s : IndexRootRing p e d)^(2*1) + (indexRootReduce p e d q)^1)
  rw [indexPoint_power_even,index_root_ratio_pow h,← sub_neg_eq_add,
    show -indexZPower p e d (2*((1:ℕ):ℤ)) = _ from indexZPower_signed h true (2*((1:ℕ):ℤ))]
  simp only [ite_true]
  apply indexZPower_sub_unit h
  convert hn using 1; ring

theorem index_root_interval_unit (h : IndexRootParameters p e d) (w : ℤ) (s : Bool) (i j n : ℕ)
    (hn : ∀ k < n, ¬ (2*(d:ℤ)) ∣ (i:ℤ)*w+2*(j+k)) :
    IsUnit ((interval i j n).run (indexRootReduce p e d) (indexRootPoint p e d w s)) := by
  induction n with
  | zero => simp [interval,Code.run]
  | succ n ih =>
    rw [interval,run_mul]
    exact (ih fun k hk => hn k (Nat.lt_succ_of_lt hk)).mul
      (index_root_F_unit h w s i _ (by simpa only [Nat.cast_add] using hn n (Nat.lt_succ_self _)))

def indexRawRankFree (d : ℕ) (w : ℤ) : Prop :=
  (¬ (2*(d:ℤ)) ∣ w+d+2) ∧
  (∀ k : ℕ, k < 12 → ¬ (2*(d:ℤ)) ∣ 6*w+2*(1+k)) ∧
  (∀ k : ℕ, k < 16 → ¬ (2*(d:ℤ)) ∣ 8*w+2*(2+k))

theorem index_root_Det_unit (h : IndexRootParameters p e d) (w : ℤ) (s : Bool)
    (hr : indexRawRankFree d w) :
    IsUnit ((primitiveMatrix.map (indexEval p e d (w,s))).det) := by
  let f := indexRootReduce p e d
  let x := (indexRootPoint p e d w s : IndexRootRing p e d)
  have hh := congrArg (eval₂RingHom f x) primitive_det
  simp only [map_mul,map_pow,Block.map_det,coe_eval₂RingHom,eval₂_X] at hh
  have hh' : IsUnit (x^389 * (L 1 1 1).run f x *
      (interval 6 1 12).run f x * (interval 8 2 16).run f x) :=
    ((((indexRootPoint p e d w s).isUnit.pow 389).mul (index_root_L_unit h w s hr.1)).mul
      (index_root_interval_unit h w s 6 1 12 hr.2.1)).mul
      (index_root_interval_unit h w s 8 2 16 hr.2.2)
  have hs : IsUnit (((eval₂RingHom f x) common.poly)^2 * (primitiveMatrix.map (eval₂RingHom f x)).det) := by
    rw [show ((eval₂RingHom f x) common.poly)^2 * (primitiveMatrix.map (eval₂RingHom f x)).det =
      x^389 * (L 1 1 1).run f x * (interval 6 1 12).run f x * (interval 8 2 16).run f x from hh]
    exact hh'
  exact isUnit_of_mul_isUnit_right hs

theorem indexRoot_rank_le_square (h : IndexRootParameters p e d) : d ≤ p^2 := by
  let x := ratioU (ZMod (p^1))
  have he1 : 1 ≤ (Nat.fib d).factorization p := Nat.one_le_of_lt (Nat.lt_of_lt_of_le h.e_pos h.e_le)
  have hx : orderOf x = d := q_order h.d_pos h.prime h.prime_five (by decide) he1
  let : NeZero (p^1) := ⟨pow_ne_zero _ h.prime_nat.ne_zero⟩
  let : Finite (ZMod (p^1)) := inferInstance
  let : Finite (ModGolden p 1) :=
    Finite.of_injective (QuadraticAlgebra.equivProd 1 1) (QuadraticAlgebra.equivProd 1 1).injective
  rw [← hx]
  exact (orderOf_le_card (x:=x)).trans ((Nat.card_le_card_of_injective Units.val Units.val_injective).trans
    (by rw [indexModGolden_card,pow_one]))

theorem indexRoot_large_prime (h : IndexRootParameters p e d) (c : ℕ) (hd : c^2 < d) : c < p := by
  by_contra! hp
  exact hd.not_ge ((indexRoot_rank_le_square h).trans (Nat.pow_le_pow_left hp 2))

end FibFrame.Gates
