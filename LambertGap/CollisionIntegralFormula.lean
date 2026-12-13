module

public import LambertGap.ResidueIntegral

@[expose] public section

/-! An exact formula for the collision integral in terms of residue endpoints. -/
namespace LambertGap.Cutoff

open Set intervalIntegral

noncomputable section

private def step (u z : ℝ) : ℝ := if z < u then 1 else 0

private theorem intervalIntegrable_step_left {u : ℝ} (hu : 0 ≤ u) :
    IntervalIntegrable (step u) MeasureTheory.volume 0 u := by
  have h : EqOn (step u) (fun _ => (1 : ℝ)) (uIoo 0 u) := by
    rw [uIoo_of_le hu]
    exact fun z hz => ite_eq_left hz.2
  exact (intervalIntegrable_congr_uIoo h).mpr intervalIntegrable_const

private theorem intervalIntegrable_step_right {t u : ℝ} (hut : u ≤ t) :
    IntervalIntegrable (step u) MeasureTheory.volume u t := by
  have h : EqOn (step u) (fun _ => (0 : ℝ)) (uIoo u t) := by
    rw [uIoo_of_le hut]
    exact fun z hz => ite_eq_right (not_lt.mpr hz.1.le)
  exact (intervalIntegrable_congr_uIoo h).mpr intervalIntegrable_const

private theorem intervalIntegrable_step {t u : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) :
    IntervalIntegrable (step u) MeasureTheory.volume 0 t :=
  (intervalIntegrable_step_left hu).trans (intervalIntegrable_step_right hut)

private theorem integral_step {t u : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) :
    (∫ z in (0 : ℝ)..t, step u z) = u := by
  rw [← integral_add_adjacent_intervals (intervalIntegrable_step_left hu)
    (intervalIntegrable_step_right hut)]
  have h1 : (∫ z in (0 : ℝ)..u, step u z) = ∫ _ : ℝ in (0 : ℝ)..u, (1 : ℝ) :=
    integral_congr_Ioo_of_le hu (fun z hz => ite_eq_left hz.2)
  have h2 : (∫ z in u..t, step u z) = ∫ _ : ℝ in u..t, (0 : ℝ) :=
    integral_congr_Ioo_of_le hut (fun z hz => ite_eq_right (not_lt.mpr hz.1.le))
  rw [h1, h2]
  simp

private theorem ceil_sub_div_of_endpoint_bounds {x t z : ℝ} {k : ℤ} (ht : 0 < t)
    (hz : z ∈ Ioo 0 t) (hk : 0 ≤ x-k*t ∧ x-k*t ≤ t) :
    ⌈(x-z)/t⌉ = k + if z < x-k*t then 1 else 0 := by
  by_cases hc : z < x-k*t
  · rw [ite_eq_left hc]
    apply Int.ceil_eq_iff.mpr
    push_cast
    exact ⟨(lt_div_iff₀ ht).mpr (by linarith), (div_le_iff₀ ht).mpr (by linarith [hz.1])⟩
  · rw [ite_eq_right hc, add_zero]
    apply Int.ceil_eq_iff.mpr
    exact ⟨(lt_div_iff₀ ht).mpr (by linarith [hz.2]),
      (div_le_iff₀ ht).mpr (by linarith [not_lt.mp hc])⟩

/-- The residual endpoint formula also holds when a residual endpoint is
exactly one period. This gives one formula on a closed root-order panel. -/
theorem collisionIntegral_of_endpoint_bounds {t a b c : ℝ} {i j k : ℤ}
    (ht : 0 < t) (hi : 0 ≤ a-i*t ∧ a-i*t ≤ t) (hj : 0 ≤ b-j*t ∧ b-j*t ≤ t)
    (hk : 0 ≤ c-k*t ∧ c-k*t ≤ t) :
    let m := i+k-j
    let u := a-i*t
    let v := b-j*t
    let w := c-k*t
    let B := fun n : ℤ => (collisionCost n : ℝ)
    (∫ z in (0 : ℝ)..t, (collisionCost (intervalCount 0 a t z + intervalCount b c t z) : ℝ)) =
      t * B m +
      (B (m+1) - B m) * u + (B (m-1)-B m) * v + (B (m+1)-B m) * w +
      (2*B m - B (m+1) - B (m-1)) * min u v +
      (B (m+2) - 2*B (m+1) + B m) * min u w +
      (2*B m - B (m+1) - B (m-1)) * min v w +
      (3*B (m+1) + B (m-1) - B (m+2) - 3*B m) * min (min u v) w := by
  dsimp only
  let m := i+k-j
  let u := a-i*t
  let v := b-j*t
  let w := c-k*t
  let B := fun n : ℤ => (collisionCost n : ℝ)
  have hu : 0 ≤ u ∧ u ≤ t := hi
  have hv : 0 ≤ v ∧ v ≤ t := hj
  have hw : 0 ≤ w ∧ w ≤ t := hk
  let f := fun z => B m +
      (B (m+1)-B m)*step u z + (B (m-1)-B m)*step v z + (B (m+1)-B m)*step w z +
      (2*B m-B (m+1)-B (m-1))*step (min u v) z +
      (B (m+2)-2*B (m+1)+B m)*step (min u w) z +
      (2*B m-B (m+1)-B (m-1))*step (min v w) z +
      (3*B (m+1)+B (m-1)-B (m+2)-3*B m)*step (min (min u v) w) z
  have hfe : EqOn (fun z => (collisionCost (intervalCount 0 a t z + intervalCount b c t z) : ℝ))
      f (Ioo 0 t) := by
    intro z hz
    have hz0 : ⌈((0 : ℝ)-z)/t⌉ = 0 := by
      apply Int.ceil_eq_iff.mpr
      push_cast
      exact ⟨(lt_div_iff₀ ht).mpr (by linarith [hz.2]),
        (div_le_iff₀ ht).mpr (by linarith [hz.1])⟩
    dsimp only
    unfold intervalCount
    rw [hz0, ceil_sub_div_of_endpoint_bounds ht hz hi, ceil_sub_div_of_endpoint_bounds ht hz hj,
      ceil_sub_div_of_endpoint_bounds ht hz hk]
    change B ((i + (if z < u then 1 else 0)) - 0 +
      ((k + (if z < w then 1 else 0))-(j + (if z < v then 1 else 0)))) = f z
    rw [show (i + (if z < u then 1 else 0)) - 0 +
        ((k + (if z < w then 1 else 0))-(j + (if z < v then 1 else 0))) =
        m + ((if z < u then 1 else 0) - (if z < v then 1 else 0) +
          (if z < w then 1 else 0)) by unfold m; ring]
    by_cases h₁ : z < u <;> by_cases h₂ : z < v <;> by_cases h₃ : z < w <;>
      norm_num [f, step, lt_min_iff, h₁, h₂, h₃, sub_eq_add_neg] <;> ring
  rw [integral_congr_Ioo_of_le ht.le hfe]
  have hconst (a : ℝ) : IntervalIntegrable (fun _ : ℝ => a) MeasureTheory.volume 0 t :=
    intervalIntegrable_const
  have hiu := intervalIntegrable_step hu.1 hu.2
  have hiv := intervalIntegrable_step hv.1 hv.2
  have hiw := intervalIntegrable_step hw.1 hw.2
  have hiuv := intervalIntegrable_step (le_min hu.1 hv.1) (min_le_of_left_le hu.2)
  have hiuw := intervalIntegrable_step (le_min hu.1 hw.1) (min_le_of_left_le hu.2)
  have hivw := intervalIntegrable_step (le_min hv.1 hw.1) (min_le_of_left_le hv.2)
  have hiuvw := intervalIntegrable_step (le_min (le_min hu.1 hv.1) hw.1) (min_le_of_right_le hw.2)
  unfold f
  simp (disch := (repeat first | assumption | apply IntervalIntegrable.add |
    apply IntervalIntegrable.const_mul | apply hconst)) only
    [integral_add, integral_const, sub_zero, smul_eq_mul, integral_const_mul,
    integral_step hu.1 hu.2, integral_step hv.1 hv.2, integral_step hw.1 hw.2,
    integral_step (le_min hu.1 hv.1) (min_le_of_left_le hu.2),
    integral_step (le_min hu.1 hw.1) (min_le_of_left_le hu.2),
    integral_step (le_min hv.1 hw.1) (min_le_of_left_le hv.2),
    integral_step (le_min (le_min hu.1 hv.1) hw.1) (min_le_of_right_le hw.2)]
  rfl

/-- Fix the three endpoint floors to evaluate the collision integral. -/
theorem collisionIntegral_of_endpoint_floors {t a b c : ℝ} {i j k : ℤ}
    (ht : 0 < t) (hi : ⌊a/t⌋ = i) (hj : ⌊b/t⌋ = j) (hk : ⌊c/t⌋ = k) :
    let m := i+k-j
    let u := a-i*t
    let v := b-j*t
    let w := c-k*t
    let B := fun n : ℤ => (collisionCost n : ℝ)
    (∫ z in (0 : ℝ)..t, (collisionCost (intervalCount 0 a t z + intervalCount b c t z) : ℝ)) =
      t * B m +
      (B (m+1) - B m) * u + (B (m-1)-B m) * v + (B (m+1)-B m) * w +
      (2*B m - B (m+1) - B (m-1)) * min u v +
      (B (m+2) - 2*B (m+1) + B m) * min u w +
      (2*B m - B (m+1) - B (m-1)) * min v w +
      (3*B (m+1) + B (m-1) - B (m+2) - 3*B m) * min (min u v) w := by
  have bounds {x : ℝ} {p : ℤ} (h : ⌊x/t⌋ = p) : 0 ≤ x-p*t ∧ x-p*t ≤ t := by
    have h₁ : (p : ℝ)*t ≤ x := (le_div_iff₀ ht).mp (by rw [← h]; exact Int.floor_le _)
    have h₂ : x < ((p : ℝ)+1)*t := (div_lt_iff₀ ht).mp
      (by rw [← h]; exact Int.lt_floor_add_one _)
    constructor <;> linarith
  exact collisionIntegral_of_endpoint_bounds ht (bounds hi) (bounds hj) (bounds hk)

end

end LambertGap.Cutoff
