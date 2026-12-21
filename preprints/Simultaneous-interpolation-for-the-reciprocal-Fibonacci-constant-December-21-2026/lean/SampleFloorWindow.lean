module

public import SampleWindow
public import SampleFloors
public import Clearing

@[expose] public section

noncomputable section
namespace FibonacciSample
open Finset Filter Topology FibonacciMass FibonacciPrimary MeasureScout.Clearing

def clearPath (r : Row) (d : ℕ) (x : ℝ) : Prop :=
  ∀ (k : ℕ) (j : ℤ), r.mode.guardedGrid k →
    min x (crossing r d) ≤ (j:ℝ)/(k:ℝ)*(d:ℝ) →
    (j:ℝ)/(k:ℝ)*(d:ℝ) ≤ max x (crossing r d) →
    (j:ℝ)/(k:ℝ) = (r.center:ℝ)

theorem protected_window {r : Row} {d : ℕ} {x L U : ℝ}
    (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hlo : -L ≤ (r.mode.sign:ℝ)*(x-crossing r d))
    (hhi : (r.mode.sign:ℝ)*(x-crossing r d) ≤ U)
    (hguard : ∀ (k : ℕ) (j : ℤ), r.mode.guardedGrid k →
      -L ≤ (r.mode.sign:ℝ)*((j:ℝ)/(k:ℝ)*(d:ℝ)-crossing r d) →
      (r.mode.sign:ℝ)*((j:ℝ)/(k:ℝ)*(d:ℝ)-crossing r d) ≤ U →
      (j:ℝ)/(k:ℝ) = (r.center:ℝ)) : clearPath r d x := by
  intro k j hk hjlo hjhi
  have hs : (r.mode.sign:ℝ)=1 ∨ (r.mode.sign:ℝ)=-1 := by
    cases hm : r.mode.positive <;> norm_num [Mode.sign,hm]
  refine hguard k j hk ?_ ?_
  all_goals
    rcases hs with hs|hs <;> rw [hs] at hlo hhi ⊢
  all_goals
    by_cases he : x ≤ crossing r d
    · rw [min_eq_left he] at hjlo
      rw [max_eq_right he] at hjhi
      linarith
    · have he' := (not_le.mp he).le
      rw [min_eq_right he'] at hjlo
      rw [max_eq_left he'] at hjhi
      linarith

theorem floor_center_above (r : Row) (k : ℕ) :
    sideFloor r k true = ⌊(k:ℝ)*(r.center:ℝ)⌋ := by
  have hk : 0 ≤ (r.mode.slope:ℤ) := Int.natCast_nonneg _
  unfold sideFloor
  simp only [Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false,sub_zero]
  rw [cast_center, ← mul_div_assoc, ← Int.cast_natCast (R:=ℝ) r.mode.slope,
    Int.floor_div_cast_of_nonneg hk, ← Int.cast_natCast (R:=ℝ) k,
    ← Int.cast_natCast (R:=ℝ) r.layer, ← Int.cast_mul, Int.floor_intCast]

theorem center_upper_lower {r : Row} {k : ℕ} (hk : 0 < k) :
    ((sideFloor r k true:ℤ):ℝ)/(k:ℝ) ≤ (r.center:ℝ) ∧
    (r.center:ℝ) < ((sideFloor r k true:ℝ)+1)/(k:ℝ) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [floor_center_above]
  refine ⟨(div_le_iff₀ hk').mpr ?_,(lt_div_iff₀ hk').mpr ?_⟩
  · rw [mul_comm (r.center:ℝ)]
    exact Int.floor_le _
  · rw [mul_comm (r.center:ℝ)]
    exact Int.lt_floor_add_one _

theorem center_lower_upper {r : Row} {k : ℕ} (hk : 0 < k) :
    ((sideFloor r k false:ℤ):ℝ)/(k:ℝ) < (r.center:ℝ) ∧
    (r.center:ℝ) ≤ ((sideFloor r k false:ℝ)+1)/(k:ℝ) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h := center_upper_lower (r:=r) hk
  let A := sideFloor r k true
  by_cases hdiv : r.mode.slope ∣ k*r.layer
  · have ha : sideFloor r k false = A-1 := by simp [A,sideFloor,hdiv]
    have he : (A:ℝ)/(k:ℝ) = (r.center:ℝ) := by
      unfold A
      rw [floor_center_above,cast_center, ← mul_div_assoc]
      obtain ⟨j,hj⟩ := hdiv
      have hj' : (k:ℝ)*(r.layer:ℝ) = (r.mode.slope:ℝ)*(j:ℝ) := by exact_mod_cast hj
      rw [hj',mul_comm (r.mode.slope:ℝ),mul_div_cancel_right₀ _ (slope_pos r).ne',
        ← Int.cast_natCast (R:=ℝ) j,Int.floor_intCast, Int.cast_natCast]
      apply (div_eq_div_iff hk'.ne' (slope_pos r).ne').mpr
      linarith
    rw [ha, Int.cast_sub,Int.cast_one, sub_add_cancel, ← he]
    exact ⟨(div_lt_div_iff_of_pos_right hk').mpr (by linarith),le_rfl⟩
  · have ha : sideFloor r k false = A := by simp [A,sideFloor,hdiv]
    rw [ha]
    refine ⟨h.1.lt_of_ne ?_,h.2.le⟩
    intro he
    rw [cast_center] at he
    have hx := (div_eq_div_iff hk'.ne' (slope_pos r).ne').mp he
    have hz : A * (r.mode.slope:ℤ) = (k:ℤ)*(r.layer:ℤ) := by
      exact_mod_cast (hx.trans (mul_comm _ _))
    have hD : (r.mode.slope:ℤ) ∣ (k:ℤ)*(r.layer:ℤ) :=
      ⟨A, hz.symm.trans (mul_comm _ _)⟩
    exact hdiv (by exact_mod_cast hD)

theorem floor_above {r : Row} {d k : ℕ} {x : ℝ} (hd : 0 < d)
    (hk : r.mode.guardedGrid k)
    (hx : crossing r d < x) (hp : clearPath r d x) :
    ⌊(k:ℝ)*x/(d:ℝ)⌋ = sideFloor r k true := by
  have hk' : 0 < (k:ℝ) := by rcases Mode.guardedGrid_triple hk with rfl|rfl|rfl <;> norm_num
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  let A := sideFloor r k true
  obtain ⟨hlo,hhi⟩ := center_upper_lower (r:=r) (k:=k) (by exact_mod_cast hk')
  change (A:ℝ)/(k:ℝ) ≤ _ at hlo
  change _ < ((A:ℝ)+1)/(k:ℝ) at hhi
  apply Int.floor_eq_iff.mpr
  constructor
  · apply (le_div_iff₀ hd').mpr
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hk').mp hlo) hd'.le
    unfold crossing at hx
    nlinarith [mul_le_mul_of_nonneg_left hx.le hk'.le]
  · apply (div_lt_iff₀ hd').mpr
    by_contra! h
    have hu : ((A:ℝ)+1)/(k:ℝ)*(d:ℝ) ≤ x := by
      have he : ((A:ℝ)+1)/(k:ℝ)*(d:ℝ)*(k:ℝ) = ((A:ℝ)+1)*(d:ℝ) := by field_simp
      exact (le_of_mul_le_mul_right (by rw [he]; nlinarith) hk')
    have hl := mul_lt_mul_of_pos_right hhi hd'
    have hl' : min x (crossing r d) ≤ ((A+1:ℤ):ℝ)/(k:ℝ)*(d:ℝ) := by
      rw [min_eq_right hx.le,Int.cast_add,Int.cast_one]
      exact hl.le
    have hu' : ((A+1:ℤ):ℝ)/(k:ℝ)*(d:ℝ) ≤ max x (crossing r d) := by
      rw [max_eq_left hx.le,Int.cast_add,Int.cast_one]
      exact hu
    have he := hp k (A+1) hk hl' hu'
    rw [Int.cast_add,Int.cast_one] at he
    exact hhi.ne he.symm

theorem floor_below {r : Row} {d k : ℕ} {x : ℝ} (hd : 0 < d)
    (hk : r.mode.guardedGrid k)
    (hx : x < crossing r d) (hp : clearPath r d x) :
    ⌊(k:ℝ)*x/(d:ℝ)⌋ = sideFloor r k false := by
  have hk' : 0 < (k:ℝ) := by rcases Mode.guardedGrid_triple hk with rfl|rfl|rfl <;> norm_num
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  let A := sideFloor r k false
  obtain ⟨hlo,hhi⟩ := center_lower_upper (r:=r) (k:=k) (by exact_mod_cast hk')
  change (A:ℝ)/(k:ℝ) < _ at hlo
  change _ ≤ ((A:ℝ)+1)/(k:ℝ) at hhi
  apply Int.floor_eq_iff.mpr
  constructor
  · apply (le_div_iff₀ hd').mpr
    by_contra! h
    have h1 : x ≤ (A:ℝ)/(k:ℝ)*(d:ℝ) := by
      have he : (A:ℝ)/(k:ℝ)*(d:ℝ)*(k:ℝ) = (A:ℝ)*(d:ℝ) := by field_simp
      exact (le_of_mul_le_mul_right (by rw [he]; nlinarith) hk')
    have h2 := (mul_lt_mul_of_pos_right hlo hd').le
    have he := hp k A hk ((min_eq_left hx.le).trans_le h1)
      (h2.trans (le_max_right _ _))
    exact hlo.ne he
  · apply (div_lt_iff₀ hd').mpr
    have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ hk').mp hhi) hd'.le
    unfold crossing at hx
    nlinarith [mul_lt_mul_of_pos_left hx hk']

theorem paid_of_side {r : Row} {d m : ℕ} {above : Bool}
    (h6 : (6*m/d:ℕ) = sideFloor r 6 above)
    (h7 : (7*m/d:ℕ) = sideFloor r 7 above)
    (h8 : (8*m/d:ℕ) = sideFloor r 8 above) (hd : 0 < d) :
    paid m d ↔ paidSide r above := by
  unfold paid paidSide carry
  rw [← h6,← h7,← h8]
  have hx : 0 < 8*m/d ↔ 0 < d ∧ d ≤ 8*m := Nat.div_pos_iff
  omega

end FibonacciSample
