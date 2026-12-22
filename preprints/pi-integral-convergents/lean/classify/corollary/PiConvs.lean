module

public import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace PiConvs

open Real

def Occurs (r : ℚ) : Prop := ∃ n, (GenContFract.of π).convs n = (r : ℝ)

theorem occurs_iff {r : ℚ} : Occurs r ↔ ∃ n, Real.convergent π n = r := by
  simp only [Occurs, Real.convs_eq_convergent, Rat.cast_inj]

private def err (x : ℝ) (r : ℚ) := (r.den : ℝ)^2 * |x - (r : ℝ)|

private theorem step (m : ℤ) (y : ℝ) (s : ℚ) (hy : 0 < y) (hs : 0 < s) :
    err (m + y⁻¹) ((m : ℚ) + s⁻¹) = err y s * (s : ℝ) / y := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hd : (0:ℝ) < s.den := by exact_mod_cast s.den_pos
  have hn : (s.num.natAbs : ℝ) = (s : ℝ) * s.den := by
    have h : (s.num : ℝ) = (s : ℝ) * s.den := by
      exact_mod_cast (Rat.mul_den_eq_num s).symm
    rw [Nat.cast_natAbs, abs_of_pos (show 0 < s.num by exact_mod_cast
      (show (0:ℝ) < s.num by rw [h]; positivity)), h]
  unfold err
  rw [Rat.intCast_add_den, Rat.den_inv_of_ne_zero hs.ne', hn]
  push_cast
  rw [add_sub_add_left_eq_sub, show y⁻¹ - (s : ℝ)⁻¹ = -(y - s) / (y*s) by field_simp; ring,
    abs_div, abs_neg, abs_of_pos (show (0:ℝ) < y*s by positivity)]
  field_simp

private theorem all_bounds (x : ℝ) (hx : 1 ≤ x) (n : ℕ) :
    (⌊x⌋ : ℚ) ≤ x.convergent n ∧ err x (x.convergent n) < 1 ∧
      err x (x.convergent n) * (x.convergent n : ℝ) < x := by
  have hbase (x : ℝ) (hx : 1 ≤ x) : err x ⌊x⌋ < 1 ∧ err x ⌊x⌋ * (⌊x⌋ : ℝ) < x := by
    have hm : 0 < (⌊x⌋ : ℝ) := by exact_mod_cast (show 0 < ⌊x⌋ by
      have := Int.le_floor.mpr (show ((1:ℤ):ℝ) ≤ x by simpa using hx)
      omega)
    have he : err x ⌊x⌋ < 1 := by
      simp only [err, Rat.den_intCast, Nat.cast_one, one_pow, one_mul, Rat.cast_intCast,
        abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
      linarith [Int.lt_floor_add_one x]
    exact ⟨he, (mul_lt_of_lt_one_left hm he).trans_le (Int.floor_le _)⟩
  induction n generalizing x with
  | zero =>
    rw [Real.convergent_zero, Rat.cast_intCast]
    exact ⟨le_rfl, hbase x hx⟩
  | succ n ih =>
    rcases (Int.fract_nonneg x).eq_or_lt with h|h
    · rw [Real.convergent_succ, ← h, inv_zero, Real.convergent_of_zero, inv_zero, add_zero,
        Rat.cast_intCast]
      exact ⟨le_rfl, hbase x hx⟩
    let y := (Int.fract x)⁻¹
    let s := y.convergent n
    have hy : 1 ≤ y := (one_le_inv₀ h).mpr (Int.fract_lt_one x).le
    obtain ⟨h₀,h₁,h₂⟩ := ih y hy
    have hs : 0 < s := lt_of_lt_of_le (by exact_mod_cast (show 0 < ⌊y⌋ by
      have := Int.le_floor.mpr (show ((1:ℤ):ℝ) ≤ y by simpa using hy)
      omega)) h₀
    have hs' : (0:ℝ) < s := by exact_mod_cast hs
    have hx' : x = ⌊x⌋ + y⁻¹ := by simp [y,Int.floor_add_fract]
    have hstep : err x (⌊x⌋ + s⁻¹) = err y s * (s : ℝ) / y := by
      conv => lhs; arg 1; rw [hx']
      exact step _ _ _ (by linarith) hs
    rw [Real.convergent_succ]
    change (⌊x⌋ : ℚ) ≤ ⌊x⌋ + s⁻¹ ∧ err x (⌊x⌋ + s⁻¹) < 1 ∧
      err x (⌊x⌋ + s⁻¹) * ((⌊x⌋ + s⁻¹ : ℚ) : ℝ) < x
    rw [hstep]
    have hy' : 0 < y := by linarith
    have hh : err y s * (s : ℝ) / y < 1 := (div_lt_iff₀ hy').mpr (by rw [one_mul]; exact h₂)
    refine ⟨le_add_of_nonneg_right (by positivity), hh, ?_⟩
    push_cast
    rw [mul_add]
    conv => rhs; rw [hx']
    apply add_lt_add_of_le_of_lt
    · exact mul_le_of_le_one_left (by linarith [Int.lt_floor_add_one x]) hh.le
    · rw [show err y s * (s : ℝ) / y * (s : ℝ)⁻¹ = err y s / y by field_simp]
      rw [inv_eq_one_div]
      exact div_lt_div_of_pos_right h₁ hy'

theorem bound {r : ℚ} (h : Occurs r) : (r.den : ℝ)^2 * |π - (r : ℝ)| < 1 := by
  obtain ⟨n,rfl⟩ := occurs_iff.mp h
  exact (all_bounds π (by linarith [pi_gt_three]) n).2.1

private theorem fl : ⌊π⌋ = (3 : ℤ) := Int.floor_eq_iff.mpr (by
  constructor <;> norm_num <;> linarith [pi_gt_three,pi_lt_four])

private theorem next_fl : ⌊(Int.fract π)⁻¹⌋ = (7 : ℤ) := by
  rw [Int.fract, fl]
  push_cast
  have hp : 0 < π - 3 := by linarith [pi_gt_three]
  rw [Int.floor_eq_iff, inv_eq_one_div, le_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> norm_num <;> linarith [pi_gt_d2,pi_lt_d4]

theorem three : Occurs 3 := occurs_iff.mpr ⟨0, by rw [Real.convergent_zero, fl]; norm_num⟩

theorem twentyTwo : Occurs (22/7) := occurs_iff.mpr ⟨1, by
  rw [Real.convergent_succ,fl,Real.convergent_zero,next_fl]
  norm_num⟩

theorem upper {r : ℚ} (h : Occurs r) : r ≤ 22/7 := by
  obtain ⟨n,rfl⟩ := occurs_iff.mp h
  cases n with
  | zero => rw [Real.convergent_zero,fl]; norm_num
  | succ n =>
    rw [Real.convergent_succ,fl]
    have hy : 1 ≤ (Int.fract π)⁻¹ := by
      have := Int.floor_le (Int.fract π)⁻¹
      rw [next_fl] at this
      norm_num at this
      linarith
    have h₀ := (all_bounds _ hy n).1
    rw [next_fl] at h₀
    norm_num at h₀
    have hpos : 0 < (Int.fract π)⁻¹.convergent n := by linarith
    have hi := (inv_le_inv₀ hpos (by norm_num : (0:ℚ) < 7)).mpr h₀
    norm_num
    linarith

theorem not_four : ¬ Occurs 4 := fun h => (by norm_num : ¬ (4:ℚ) ≤ 22/7) (upper h)
theorem not_nineteen : ¬ Occurs (19/6) := fun h => (by norm_num : ¬ (19/6:ℚ) ≤ 22/7) (upper h)

end PiConvs
