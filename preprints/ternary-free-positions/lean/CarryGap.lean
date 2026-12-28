module

public import CarrySmall
public import CarryLate

@[expose] public section

/-! A short gap requires a large outgoing carry, hence a large low block. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap
open Erdos406Runs.Witness Erdos406Runs.Restart

variable {a J n e d : ℕ} {u : ℤ}

def middle (a e : ℕ) : ℤ := actual a e 0 / 3^a % 3^(a-1)

def firstCarry (a e : ℕ) : ℤ := (middle a e + (lowBlock a e)^2)/3^(a-1)

lemma at_low (he : Layer a e) : AtPower a e (lowBlock a e) :=
  ⟨Nat.pos_of_ne_zero (fun h => he.2 (h.symm ▸ dvd_zero _)),he,rfl⟩

lemma word_middle (ha : 1 ≤ a) (he : Layer a e)
    (cl : ∀ j ≤ J, CleanTo (height a+n) (actual a e j)) : Word (a-1) (middle a e) := by
  have cl' (j : ℕ) (hj : j ≤ J) : CleanTo (height a+0) (actual a e j) :=
    shorten (cl j hj) (by omega)
  have hs := (power_blocks_with_carry ha (at_low he) cl' (by omega) (Z:=middle a e) rfl).1
  have z : CleanTo (a-1) (middle a e) := by
    simpa only [show aa 0=0 by rfl,zero_mul,add_zero] using hs 0 (by omega)
  simpa only [CleanTo,middle,Int.emod_emod] using z

lemma low_unit (ha : 1 ≤ a) (he : Layer a e)
    (cl : ∀ j ≤ J, CleanTo (height a+n) (actual a e j)) : lowBlock a e%3 = 1 := by
  have cx : Word a (lowBlock a e) := shorten (cl 0 (by omega)) (by unfold height; omega)
  have hi := cx.clean 0 (by omega)
  rw [bit,pow_zero,Int.ediv_one] at hi
  have heq : lowBlock a e ≡ actual a e 0 [ZMOD (3:ℤ)^a] := Int.emod_emod ..
  have hu := heq.of_dvd (pow_dvd_pow _ ha)
  change lowBlock a e%3 = actual a e 0%3 at hu
  have := layer_unit ha he
  omega

lemma second_split (h : Second a e d) : ∃ u : ℤ, lowBlock a e = 1+3^d*u ∧ u%3=1 := by
  let t := lowBlock a e/3^(d+1)
  refine ⟨1+3*t,?_,by omega⟩
  have he := Int.emod_add_mul_ediv (lowBlock a e) (3^(d+1))
  rw [show lowBlock a e%3^(d+1)=1+3^d from h,pow_succ] at he
  unfold t
  rw [pow_succ (3:ℤ) d]
  linear_combination -he

lemma exists_second (ha : 1 ≤ a) (he : Layer a e)
    (cl : ∀ j ≤ J, CleanTo (height a+n) (actual a e j))
    (h : ¬ lowBlock a e ≡ 1 [ZMOD (3:ℤ)^(J+1)]) :
    ∃ d, 1 ≤ d ∧ d ≤ J ∧ Second a e d := by
  have cx : Word a (lowBlock a e) := shorten (cl 0 (by omega)) (by unfold height; omega)
  have hx := low_unit ha he cl
  rcases split_power (lowBlock a e-1) (J+1) with ⟨v,hv⟩|⟨k,hk,v,hv,hunit⟩
  · exact False.elim (h (Int.modEq_of_dvd ⟨-v,by rw [mul_neg,←hv]; ring⟩))
  have hpos : 1 ≤ k := by
    by_contra! h'
    rw [show k=0 by omega,pow_zero,one_mul] at hv
    omega
  have ht : 1 < (3:ℤ)^k := one_lt_pow₀ (by decide) (by omega)
  have hv' : lowBlock a e = 1+3^k*v := by omega
  have ht1 := (of_word cx (k+1)).bit_le k (by omega)
  rw [hv'] at ht1
  have top := high_bit (by decide : (0:ℤ) ≤ 1) ht v 0
  rw [Nat.add_zero,show bit v 0 = v%3 by simp [bit]] at top
  have eq : v ≡ 1 [ZMOD (3:ℤ)^1] := by change v%3 = 1; omega
  have e' : lowBlock a e ≡ 1+3^k [ZMOD (3:ℤ)^(k+1)] := by
    rw [hv',pow_add]
    simpa only [mul_one] using (eq.mul_left' (c:=(3:ℤ)^k)).add_left 1
  refine ⟨k,hpos,by omega,?_⟩
  rw [Second,show lowBlock a e%3^(k+1)=(1+3^k)%3^(k+1) from e',
    Int.emod_eq_of_lt (by positivity) (by rw [pow_succ]; omega)]

theorem carry_barrier (hj : 6 ≤ J) (ha : 2*J+5 ≤ a) (hn : 2*J+4 ≤ n)
    (he : Layer a e) (cl : ∀ j ≤ J, CleanTo (height a+n) (actual a e j))
    (hd : 1 ≤ d) (hdj : d ≤ J) (h : Second a e d) :
    2*3^d ≤ firstCarry a e ∧ (4*3^d-1)*3^(a-1) < 2*(lowBlock a e)^2 := by
  have cl' (j : ℕ) (h : j ≤ J) : CleanTo (height a+(2*J+4)) (actual a e j) :=
    shorten (cl j h) (by omega)
  obtain ⟨z,sq,rows⟩ := Carry.select (by omega : 1 ≤ a) (at_low he) cl'
    (by omega) (by omega) (by omega) (Z:=middle a e) rfl
  have cx : Word a (lowBlock a e) := shorten (cl 0 (by omega)) (by unfold height; omega)
  have hz := word_middle (by omega : 1 ≤ a) he cl
  obtain ⟨u,hx,hu⟩ := second_split h
  have bound : 2*3^d ≤ firstCarry a e := by
    have lo : 0 ≤ firstCarry a e :=
      Int.ediv_nonneg (add_nonneg (Int.emod_nonneg _ (pos3i _).ne') (sq_nonneg _)) (pos3i _).le
    by_contra! hi
    by_cases hs : d ≤ 7
    · exact Carry.small_forces hd hs hj hdj lo hi hx hu (of_word cx _)
        (fun j hj => shorten (sq j hj) (by omega)) rows
    exact Carry.large_forces (by omega) lo hi hx hu (of_word cx _)
      (fun j hj => shorten (sq j (by omega)) (by omega))
      (fun j hj => shorten (rows j (by omega)) (by omega))
  refine ⟨bound,?_⟩
  have aux := (Int.le_ediv_iff_mul_le (pos3i (a-1))).mp bound
  linarith only [aux,hz.half]

/-- Even a block whose square crosses the middle block boundary is allowed. -/
theorem small_square_gap (hj : 6 ≤ J) (ha : 2*J+5 ≤ a) (hn : 2*J+4 ≤ n)
    (he : Layer a e) (cl : ∀ j ≤ J, CleanTo (height a+n) (actual a e j))
    (bound : (lowBlock a e)^2 < (3:ℤ)^a) :
    lowBlock a e ≡ 1 [ZMOD (3:ℤ)^(J+1)] := by
  by_contra h
  obtain ⟨d,hd,hdj,hs⟩ := exists_second (by omega) he cl h
  have u := (carry_barrier hj ha hn he cl hd hdj hs).2
  have t := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) hd) (pos3i (a-1)).le
  rw [show (3:ℤ)^a = 3^(a-1)*3 by rw [←pow_succ,Nat.sub_add_cancel (by omega)]] at bound
  linarith only [t,u,bound,pos3i (a-1)]

end Erdos406Runs.Intervals.Long.Gap
