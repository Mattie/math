module
public import ThreeExclusion
public import ThreeExclusionKernelPart0
public import ThreeExclusionKernelPart1
public import ThreeExclusionKernelPart2
@[expose] public section

set_option autoImplicit false
set_option Elab.async false
namespace Erdos406Runs.Intervals.Long.Gap
open Erdos406Runs.Witness Erdos406Runs.Restart Erdos406Runs.FirstZeroLow Paired Paired.Balanced

private lemma cast_round (k : ℕ) :
    (((3^k*3/2 : ℕ) : ℤ)) = aa (k+1) := by
  push_cast
  have h := two (k+1)
  rw [pow_succ] at h
  omega

private lemma low_residue (v : ℕ) :
    (0 ≤ low v → v%3 ≠ 2) ∧ (low v ≤ 0 → v%3 ≠ 1) := by
  unfold low
  rw [Int.add_emod]
  have hc : (v:ℤ)%3 = (↑(v%3):ℤ) := rfl
  rw [hc]
  constructor <;> intro h e <;> rw [e] at h <;> norm_num at h

private lemma digitTests_of_checked {x w k : ℕ}
    (hs : checkSquare x w k = true) (hu : checkUpper x w k = true) :
    digitTests (prepare x) (3^k) w = true := by
  let v (j : ℕ) : ℕ :=
    (6*A j*x*w+B j*x*x*x+3^k*3/2)/(3^k*3)
  have hv (j : ℕ) : (v j : ℤ) = (upperRow j x w 0 + aa (k+1))/3^(k+1) := by
    have hh : (↑(6*A j*x*w+B j*x*x*x) : ℤ) = upperRow j x w 0 := by
      push_cast
      unfold upperRow aa
      ring
    unfold v
    rw [Int.natCast_ediv,Int.natCast_add,hh,cast_round,pow_succ]
    push_cast
    rfl
  unfold digitTests
  rw [Bool.and_eq_true]
  constructor
  · simp only [prepare,List.all_map,Function.comp_apply,List.all_eq_true,List.mem_range]
    simp only [checkSquare,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hs
    intro j hj
    apply bne_iff_ne.mpr
    intro e
    have hc : (↑((w+A j*x*x)/3^k%3) : ℤ) = bit ((w:ℤ)+aa j*(x:ℤ)^2) k := by
      push_cast
      unfold bit aa
      rw [pow_two,mul_assoc]
    rw [e] at hc
    have h := hs j hj
    change (2:ℤ) = bit ((w:ℤ)+aa j*(x:ℤ)^2) k at hc
    rw [← hc] at h
    omega
  · simp only [prepare,List.map_map,List.all_map,Function.comp_apply,List.all_eq_true,
      List.mem_range,Bool.or_eq_true]
    simp only [checkUpper,List.all_map,Function.comp_apply,List.all_eq_true,List.mem_range,
      Bool.or_eq_true,decide_eq_true_eq] at hu
    rcases hu with hu | hu
    · right
      intro j hj
      change (v j%3 != 2) = true
      apply bne_iff_ne.mpr
      apply (low_residue (v j)).1
      rw [hv]
      exact hu j hj
    · left
      intro j hj
      change (v j%3 != 1) = true
      apply bne_iff_ne.mpr
      apply (low_residue (v j)).2
      rw [hv]
      exact hu j hj

private lemma path_search {a x : ℕ} {Z z : ℤ}
    (sq : ∀ j ≤ 6, CleanTo (a-1) (Z+aa j*(x:ℤ)^2))
    (rows : ∀ j ≤ 6, CleanTo a (upperRow j x Z z))
    (n k : ℕ) (hk : k+n ≤ a-1) :
    canExtend (prepare x) (3^k) (Z%3^k).toNat n = true := by
  have cZ : CleanTo (a-1) Z := by
    simpa only [show aa 0 = 0 by rfl,zero_mul,add_zero] using sq 0 (by decide)
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    let w := (Z%3^k).toNat
    let w' := (Z%3^(k+1)).toNat
    have hw : (w:ℤ) = Z%3^k := Int.toNat_of_nonneg (Int.emod_nonneg _ (pos3i _).ne')
    have hw' : (w':ℤ) = Z%3^(k+1) := Int.toNat_of_nonneg (Int.emod_nonneg _ (pos3i _).ne')
    have digits : digitTests (prepare x) (3^k) w' = true := by
      apply digitTests_of_checked <;> rw [hw']
      · exact square_prefix (a := a) (k := k) (by omega) sq
      · exact upper_prefix (a := a) (k := k) (by omega) rows
    have tail : canExtend (prepare x) (3^(k+1)) w' n = true := ih (k+1) (by omega)
    have upper := cZ.bit_le k (by omega)
    have lower : 0 ≤ bit Z k := Int.emod_nonneg _ (by decide)
    have split : bit Z k = 0 ∨ bit Z k = 1 := by omega
    change canExtend (prepare x) (3^k) w (n+1) = true
    rw [canExtend, ← pow_succ]
    rcases split with h | h
    · have e : w' = w := by
        have e : (w':ℤ) = w := by rw [hw',hw,prefix_succ_three,h,mul_zero,add_zero]
        exact_mod_cast e
      rw [e] at digits tail
      simp [digits,tail]
    · have e : w' = w+3^k := by
        have e : (w':ℤ) = ((w+3^k : ℕ):ℤ) := by
          push_cast
          rw [hw',hw,prefix_succ_three,h,mul_one]
        exact_mod_cast e
      rw [e] at digits tail
      simp [digits,tail]

private lemma nat_exhausted {d r : ℕ} (hd : 7 ≤ d) (hr : 7 ≤ r) (ht : d+r ≤ 23) :
    natCase d r = false := by
  have hrow : natRow d = true := by
    have hd' : d ≤ 16 := by omega
    interval_cases d
    · exact natRow7
    · exact natRow8
    · exact natRow9
    · exact natRow10
    · exact natRow11
    · exact natRow12
    · exact natRow13
    · exact natRow14
    · exact natRow15
    · exact natRow16
  simp only [natRow,List.all_eq_true,List.mem_range] at hrow
  have h := hrow (r-7) (by omega)
  rw [show 7+(r-7)=r by omega] at h
  cases he : natCase d r <;> simp [he] at h ⊢
/-- Seven clean rows exclude the specified finite range of three-letter supports. -/
theorem three_exclusion {a d r : ℕ} {Z z : ℤ}
    (hd : 7 ≤ d) (hr : 7 ≤ r) (ht : d+r ≤ 23) (ha : 2*(d+r)+7 ≤ a)
    (sq : ∀ j ≤ 6, CleanTo (a-1) (Z+aa j*(1+3^d+3^(d+r))^2))
    (rows : ∀ j ≤ 6, CleanTo a (upperRow j (1+3^d+3^(d+r)) Z z)) : False := by
  let x := coeffNat d r
  have hx : (x:ℤ) = 1+3^d+3^(d+r) := by simp [x,coeffNat]
  have hs : ∀ j ≤ 6, CleanTo (a-1) (Z+aa j*(x:ℤ)^2) := by simpa [hx] using sq
  have hr' : ∀ j ≤ 6, CleanTo a (upperRow j x Z z) := by simpa [hx] using rows
  have good := path_search hs hr' (2*(d+r)+6) 0 (by omega)
  have hgood : natCase d r = true := by
    simpa [natCase,x] using good
  rw [nat_exhausted hd hr ht] at hgood
  contradiction

#print axioms three_exclusion
end Erdos406Runs.Intervals.Long.Gap



