module

public import FreeUpper

@[expose] public section

/-! A concrete three-one support for seven powers. The recurrence for
the bounded exclusion is separate from this positive example. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap
open Erdos406Runs.Witness Erdos406Runs.Restart

namespace Three

def X : ℤ := 1+3^16+3^24
def Y : ℤ := 26600972642466572262564
def z₀ : ℤ := 65568064841704341953786268

set_option maxRecDepth 16384 in
lemma square (j : ℕ) (hj : j ≤ 6) : Word 54 (Y+aa j*X^2) := by
  apply smallWord
  interval_cases j <;> decide +kernel

set_option maxRecDepth 16384 in
lemma cube (j : ℕ) (hj : j ≤ 6) : CleanTo 55 (upperRow j X Y z₀) := by
  unfold CleanTo
  apply smallWord
  interval_cases j <;> decide +kernel

theorem weight_three_55 (limit : ℕ) :
    ∃ e > limit, HalfChain 55 6 55 e ∧ lowBlock 55 e=1+3^16+3^24 := by
  have hx : Word 55 X := smallWord _ _ (by decide +kernel)
  have hz : Word 55 z₀ := smallWord _ _ (by decide +kernel)
  have vis (j : ℕ) (_ : j ≤ 6) : Visible 0 55 (upperRow j X Y z₀) (upperRow j X Y z₀) := by
    refine ⟨clean_at (by intro i hi; omega),?_⟩
    rw [pow_zero,Int.ediv_one]
  obtain ⟨e,hl,hp,_,h⟩ := lift (J:=6) (w:=0) (p:=0) (n:=55) (by decide : 1 ≤ 55)
    (by decide) hx (by decide) hz.nonneg (fun _ => hz) square vis limit 0
  have hxe : lowBlock 55 e = X := hp.2.2
  refine ⟨e,hl,⟨hp.2.1,?_,?_⟩,hxe⟩
  · intro j hj
    exact (h j hj).clean (cube j hj)
  · rw [hxe]
    decide

/-- Every possible earlier support must pass the finite square and column tests. -/
theorem seven_reduce {a e d r : ℕ} (ha : 6 ≤ a) (ha' : a < 55)
    (hd : 1 ≤ d) (hr : 1 ≤ r) (ch : HalfChain a 6 a e)
    (hx : lowBlock a e=1+3^d+3^(d+r)) :
    7 ≤ d ∧ 7 ≤ r ∧ d+r ≤ 23 ∧ 2*(d+r)+7 ≤ a ∧
    ∃ Z z : ℤ, (∀ j ≤ 6, CleanTo (a-1) (Z+aa j*(1+3^d+3^(d+r))^2)) ∧
      ∀ j ≤ 6, CleanTo a (upperRow j (1+3^d+3^(d+r)) Z z) := by
  have h := three_ones (by omega) (by decide : 6 ≤ 6) (min_le_left ..) le_rfl ch hd hr hx
  have room : (lowBlock a e)^2 < (3:ℤ)^(a-1) := by
    have pos := pos3i (d+r)
    have hh : (3:ℤ)^d ≤ 3^(d+r) :=
      pow_le_pow_right₀ (by decide) (by omega)
    have hv : (lowBlock a e)^2 ≤ (3^(d+r)*3:ℤ)^2 :=
      pow_le_pow_left₀ (by rw [hx]; positivity) (by omega) _
    rw [←pow_succ,←pow_mul] at hv
    exact hv.trans_lt (pow_lt_pow_right₀ (by decide) (by omega))
  have hc := (chain_iff_square (by omega) (by decide : 2 ≤ 6) (by omega) le_rfl
    ch.1 ch.2.1).mpr room
  have nc := (chain_iff_no_carry (by omega) le_rfl ch.1 ch.2.1).mp hc
  obtain ⟨z,sq,rows⟩ := power_blocks_no_carry (by omega : 1 ≤ a) (at_low ch.1)
    ch.2.1 le_rfl (Z:=middle a e) rfl nc
  rw [hx] at sq rows
  exact ⟨by omega,by omega,by omega,by omega,middle a e,z,sq,rows⟩

end Three
end Erdos406Runs.Intervals.Long.Gap
