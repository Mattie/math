module

public import GapSpectrum
public import SlopePowers

@[expose] public section

/-! From all outgoing carries to the first outgoing carry.
The selected rows need only share a translation. Lower digits in the
selected rows may differ from those of the original power windows. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap.Carry
open Erdos406Runs.Witness Erdos406Runs.Restart
open Erdos406Runs.FirstZeroLow Erdos406Runs.FirstZeroPowers

variable {a e J n : ℕ} {x Z : ℤ}

def row (Q : ℤ) (j : ℕ) (x Z z : ℤ) : ℤ := upperRow j x Z z + aa j*Q

/-- The actual difference of the first two upper blocks. -/
theorem first_increment (ha : 1 ≤ a) (hp : AtPower a e x)
    (hZ : Z = actual a e 0 / 3^a % 3^(a-1)) :
    actual a e 1 / 3^height a - actual a e 0 / 3^height a ≡
      6*x*Z+x^3+(Z+x^2)/3^(a-1) [ZMOD (3:ℤ)^a] := by
  obtain ⟨U,_,hrow⟩ := rowsOfPower ha hp
  let X := U % 3^a
  let Y := U / 3^a % 3^(a-1)
  let z₀ := U / 3^a / 3^(a-1)
  have hU : U = X + 3^a * (Y + 3^(a-1)*z₀) := by
    dsimp only [X,Y,z₀]
    rw [Nat.mod_add_div,Nat.mod_add_div]
  have h0 : actual a e 0 = (U : ℤ) := by
    rw [hrow]
    unfold normalized
    rw [Nat.pow_zero,Nat.pow_one,Nat.add_sub_cancel_left,Nat.add_zero,
      Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
  have hx : x = (X : ℤ) := by
    rw [← hp.2.2,h0]
    exact_mod_cast (show U % 3^a = X from rfl)
  have hY : Z = (Y : ℤ) := by
    rw [hZ,h0]
    exact_mod_cast (show U / 3^a % 3^(a-1) = Y from rfl)
  have hz : actual a e 0 / 3^height a = (z₀ : ℤ) := by
    rw [h0,height,pow_add,← Int.ediv_ediv_of_nonneg (pos3i a).le]
    exact_mod_cast (show U / 3^a / 3^(a-1) = z₀ from rfl)
  have hX₀ : 0 ≤ x := by rw [hx]; positivity
  have hXlt : x < (3:ℤ)^a := by
    rw [hx]
    exact_mod_cast Nat.mod_lt U (Nat.pow_pos (by decide : 0 < 3))
  have hr (j : ℕ) : ∃ r : ℤ, actual a e j / 3^a =
      (Z+aa j*x^2)+3^(a-1)*(upperRow j x Z z₀+3^a*r) := by
    obtain ⟨r,he⟩ := blockExpansion ha hU j
    refine ⟨r,?_⟩
    have eq : actual a e j =
        x+3^a*((Z+aa j*x^2)+3^(a-1)*(upperRow j x Z z₀+3^a*(r:ℤ))) := by
      rw [hrow,he,hx,hY]
      unfold upperRow aa F
      push_cast
      ring
    rw [eq,Int.add_mul_ediv_left _ _ (pos3i a).ne',Int.ediv_eq_zero_of_lt hX₀ hXlt,zero_add]
  obtain ⟨r,eq⟩ := hr 1
  rw [hz,height,pow_add,←Int.ediv_ediv_of_nonneg (pos3i a).le,eq,
    Int.add_mul_ediv_left _ _ (pos3i (a-1)).ne',upperRow,
    show aa 1=1 by decide,show (B 1:ℤ)=1 by decide,mul_one,one_mul]
  apply Int.modEq_of_dvd
  refine ⟨-r,?_⟩
  ring

theorem select (ha : 1 ≤ a) (hp : AtPower a e x)
    (clean : ∀ j ≤ J, CleanTo (height a+n) (actual a e j))
    (hj : 3 ≤ J) (hjn : J ≤ n) (hn : n ≤ a) (hZ : Z = actual a e 0 / 3^a % 3^(a-1)) :
    ∃ z : ℤ, (∀ j ≤ J, CleanTo (a-1) (Z+aa j*x^2)) ∧
      ∀ j ≤ J, CleanTo n (row ((Z+x^2)/3^(a-1)) j x Z z) := by
  have hx : 0 ≤ x := hp.2.2 ▸ Int.emod_nonneg _ (pos3i _).ne'
  let Q := (Z+x^2)/3^(a-1)
  have obs : OccursAt J n (8*x^3) (6*x*Z+x^3+Q) := by
    refine ⟨a,0,x,e,ha,by omega,hp,⟨0,0,?_,?_,?_⟩,?_,?_⟩
    · simp [Int.toNat_of_nonneg hx]
    · simp
    · simp
    · simpa only [Nat.add_zero] using clean
    · rw [Nat.add_zero]
      exact (first_increment ha hp hZ).of_dvd (pow_dvd_pow _ hn)
  obtain ⟨z,hz⟩ := worksAt_of_occursAt hj hjn obs
  refine ⟨z,(power_blocks_with_carry ha hp clean hn hZ).1,fun j h => ?_⟩
  have he : row Q j x Z z = Pattern z (6*x*Z+x^3+Q) (8*x^3) j := by
    rw [row,upperRow,coeff,Pattern]
    ring
  change CleanTo n (row Q j x Z z)
  rw [he]
  exact hz j h

end Erdos406Runs.Intervals.Long.Gap.Carry
