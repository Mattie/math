module

public import RadiusPeriodic

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Packed Polynomial Finset FibonacciMass
open FibonacciSpacing.Numeric

def lowerCount (n y : ℕ) : ℕ := ((band n false).filter fun i => ⌊radial i⌋₊ ≤ y).card

def clampR (n y : ℕ) (m : Mode) : ℕ := min (cap n m) (m.slope*(y+1)-1)

theorem floor_radius_test (m : Mode) (r y : ℕ) :
    ⌊radius (m,r)⌋₊ ≤ y ↔ r ≤ m.slope*(y+1)-1 := by
  have hs : (0:ℝ) < m.slope := by exact_mod_cast (slope_range m).1
  have h : 0 ≤ radius (m,r) := div_nonneg (Nat.cast_nonneg _) hs.le
  rw [← Nat.lt_succ_iff,Nat.floor_lt h,radius,div_lt_iff₀ hs]
  rw [Nat.cast_succ,mul_comm _ (m.slope:ℝ),← Nat.cast_succ,← Nat.cast_mul,Nat.cast_lt]
  change r < m.slope*(y+1) ↔ r ≤ m.slope*(y+1)-1
  have : 0 < m.slope*(y+1) := Nat.mul_pos (slope_range m).1 (by omega)
  omega

theorem lowerCount_prefix (n y : ℕ) :
    (lowerCount n y:ℝ) =
      ∑ m : Mode, if m.positive = false then prefixMoment m (clampR n y m) 0 else 0 := by
  unfold lowerCount
  rw [←sum_boole (fun i : RootIndex n => ⌊radial i⌋₊ ≤ y) (band n false)]
  unfold radial
  rw [sum_band n false (fun b => if ⌊radius b⌋₊ ≤ y then (1:ℝ) else 0)]
  apply sum_congr rfl
  intro m _
  split
  · simp_rw [floor_radius_test]
    have hs : ((radii n m).filter fun r => r ≤ m.slope*(y+1)-1) =
        ((range (clampR n y m+1)).filter (allowed m)) := by
      ext r
      simp [mem_radii,clampR,le_min_iff,and_assoc,and_comm]
    simp only [nsmul_eq_mul,mul_ite,mul_one,mul_zero]
    rw [← sum_filter,hs,prefixMoment_cells,sum_filter]
    apply sum_congr rfl
    intro r _
    simp [rowWeight]
  · rfl

theorem mode_density_mul (m : Mode) (y : ℕ) :
    (periodWeight m:ℝ)*(m.slope:ℝ)*(y:ℝ)/12 = (modeDensity m:ℝ)*(y:ℝ) := by
  have h : (m.slope:ℝ)*(periodWeight m:ℝ) = 12*(modeDensity m:ℝ) := by
    exact_mod_cast modeDensity_check m
  linear_combination (y:ℝ)/12*h

theorem negCount_upper (n y : ℕ) :
    (lowerCount n y:ℝ) ≤ 30*(y:ℝ)+100 := by
  rw [lowerCount_prefix]
  have h (m : Mode) : prefixMoment m (clampR n y m) 0 ≤
      (modeDensity m:ℝ)*(y:ℝ)+(periodWeight m:ℝ)+modeDensity m := by
    have he := (abs_le.mp (prefix_count_error m (clampR n y m))).2
    have hh : (clampR n y m:ℝ) ≤ (m.slope:ℝ)*((y:ℝ)+1) := by
      exact_mod_cast (show clampR n y m ≤ m.slope*(y+1) from
        (min_le_right _ _).trans (Nat.sub_le _ _))
    have hco := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (periodWeight m))
    have hD := mode_density_mul m y
    have h1 := mode_density_mul m 1
    push_cast at h1
    linarith
  have hS := sum_le_sum (s:=(univ : Finset Mode)) (fun m _ =>
    show (if m.positive = false then prefixMoment m (clampR n y m) 0 else 0) ≤
      (if m.positive = false then (modeDensity m:ℝ)*(y:ℝ)+((periodWeight m:ℝ)+modeDensity m) else 0)
      by
        split
        · linarith [h m]
        · exact le_rfl)
  rw [show (∑ m : Mode, if m.positive = false then (modeDensity m:ℝ)*(y:ℝ)+
      ((periodWeight m:ℝ)+modeDensity m) else 0) =
      (∑ m : Mode, if m.positive = false then (modeDensity m:ℝ) else 0)*(y:ℝ) +
      ∑ m : Mode, if m.positive = false then (periodWeight m:ℝ)+modeDensity m else 0 by
    rw [sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun m _ => by split <;> simp_all] at hS
  have hd : (∑ m : Mode, if m.positive = false then (modeDensity m:ℝ) else 0) = 30 := by
    exact_mod_cast neg_density_sum
  rw [hd] at hS
  linarith [neg_weight_bound]

theorem neg_cutoff_ge {m : Mode} (h : m.positive = false) :
    (c:ℝ) ≤ (m.cutoff:ℝ) := by
  cases m <;> simp [Mode.positive] at h <;> norm_num [Mode.cutoff,c,FibonacciSpacing.Numeric.e,v]

theorem negCount_lower {n y : ℕ} (hy : (y:ℝ) ≤ (c:ℝ)*(n:ℝ)) :
    30*(y:ℝ)-100 ≤ (lowerCount n y:ℝ) := by
  rw [lowerCount_prefix]
  have h (m : Mode) (hm : m.positive = false) :
      (modeDensity m:ℝ)*(y:ℝ)-(periodWeight m:ℝ) ≤ prefixMoment m (clampR n y m) 0 := by
    have hs : m.slope*y ≤ clampR n y m := by
      unfold clampR
      apply le_min
      · apply (Nat.le_floor_iff (cap_nonneg n m)).mpr
        push_cast
        have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
        have ha := hy.trans (mul_le_mul_of_nonneg_right (neg_cutoff_ge hm) hn)
        have hb := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) m.slope)
        linarith only [hb,mul_assoc (m.slope:ℝ) (m.cutoff:ℝ) (n:ℝ)]
      · have hm' := (slope_range m).1
        rw [Nat.mul_add,mul_one]
        omega
    have hh : (m.slope:ℝ)*(y:ℝ) ≤ (clampR n y m:ℝ) := by exact_mod_cast hs
    have hco := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (periodWeight m))
    have he := (abs_le.mp (prefix_count_error m (clampR n y m))).1
    linarith [mode_density_mul m y]
  have hS := sum_le_sum (s:=(univ : Finset Mode)) (fun m _ =>
    show (if m.positive = false then (modeDensity m:ℝ)*(y:ℝ)-((periodWeight m:ℝ)+modeDensity m) else 0)
      ≤ (if m.positive = false then prefixMoment m (clampR n y m) 0 else 0) by
      split
      · have h₁ := h m (by assumption)
        linarith [Nat.cast_nonneg (α:=ℝ) (modeDensity m)]
      · exact le_rfl)
  rw [show (∑ m : Mode, if m.positive = false then (modeDensity m:ℝ)*(y:ℝ)-
      ((periodWeight m:ℝ)+modeDensity m) else 0) =
      (∑ m : Mode, if m.positive = false then (modeDensity m:ℝ) else 0)*(y:ℝ) -
      ∑ m : Mode, if m.positive = false then (periodWeight m:ℝ)+modeDensity m else 0 by
    rw [sum_mul,← sum_sub_distrib]
    exact sum_congr rfl fun m _ => by split <;> simp_all] at hS
  have hd : (∑ m : Mode, if m.positive = false then (modeDensity m:ℝ) else 0) = 30 := by
    exact_mod_cast neg_density_sum
  rw [hd] at hS
  linarith [neg_weight_bound]

end FibFrame.Gates
