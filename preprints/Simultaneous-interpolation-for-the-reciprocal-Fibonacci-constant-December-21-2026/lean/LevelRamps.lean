module

public import LevelDefs

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset

def ramp (x : ℝ) := max 0 x
def rampPrimitive (x : ℝ) := x^2/2+x

theorem ramp_nonneg (x : ℝ) : 0 ≤ ramp x := le_max_left _ _
theorem le_ramp (x : ℝ) : x ≤ ramp x := le_max_right _ _
theorem ramp_mono : Monotone ramp := fun _ _ h => max_le_max le_rfl h
theorem ramp_of_nonneg {x : ℝ} (hx : 0 ≤ x) : ramp x = x := max_eq_right hx
theorem ramp_of_nonpos {x : ℝ} (hx : x ≤ 0) : ramp x = 0 := max_eq_left hx

theorem ramp_shift (x : ℝ) {w : ℝ} (hw : 0 ≤ w) : ramp (x-w) = ramp (ramp x-w) := by
  by_cases hx : 0 ≤ x
  · rw [ramp_of_nonneg hx]
  · rw [ramp_of_nonpos (le_of_not_ge hx),ramp_of_nonpos (by linarith : x-w ≤ 0),
      ramp_of_nonpos (by linarith : 0-w ≤ 0)]

theorem ramp_step_potential (x : ℝ) :
    ramp x + rampPrimitive (ramp (x-1)) ≤ rampPrimitive (ramp x) := by
  rw [ramp_shift x (by norm_num : (0:ℝ) ≤ 1)]
  by_cases hx : 1 ≤ ramp x
  · rw [ramp_of_nonneg (sub_nonneg.mpr hx)]
    unfold rampPrimitive
    nlinarith
  · rw [ramp_of_nonpos (sub_nonpos.mpr (le_of_not_ge hx))]
    unfold rampPrimitive
    nlinarith [sq_nonneg (ramp x)]

theorem ramp_sum_le (K : ℕ) (x : ℝ) :
    (∑ j ∈ range K, ramp (x-(j:ℝ))) ≤ rampPrimitive (ramp x) := by
  induction K generalizing x with
  | zero => simp only [range_zero,sum_empty,rampPrimitive]; linarith [ramp_nonneg x,sq_nonneg (ramp x)]
  | succ K ih =>
    rw [sum_range_succ']
    have he : (∑ j ∈ range K, ramp (x-((j+1:ℕ):ℝ))) =
        ∑ j ∈ range K, ramp ((x-1)-(j:ℝ)) := by
      apply sum_congr rfl
      intro j _
      congr 1
      push_cast
      ring
    rw [he,Nat.cast_zero,sub_zero,add_comm]
    exact (add_le_add_right (ih (x-1)) _).trans (by simpa only [add_comm] using ramp_step_potential x)

theorem ramp_cube_diff (u h : ℝ) (hh : 0 < h) :
    ramp (u-h)^2 ≤ (ramp u^3-ramp (u-h)^3)/(3*h) ∧
      (ramp u^3-ramp (u-h)^3)/(3*h) ≤ ramp u^2 := by
  have h3 : 0 < 3*h := by positivity
  rw [le_div_iff₀ h3,div_le_iff₀ h3]
  rw [ramp_shift u hh.le]
  let a := ramp u
  change (ramp (a-h))^2*(3*h) ≤ a^3-(ramp (a-h))^3 ∧
    a^3-(ramp (a-h))^3 ≤ a^2*(3*h)
  have ha : 0 ≤ a := ramp_nonneg _
  by_cases hA : h ≤ a
  · rw [ramp_of_nonneg (sub_nonneg.mpr hA)]
    constructor
    · nlinarith [mul_nonneg (sq_nonneg h) (show 0 ≤ 3*a-2*h by linarith)]
    · nlinarith [mul_nonneg (sq_nonneg h) (show 0 ≤ 3*a-h by linarith)]
  · rw [ramp_of_nonpos (sub_nonpos.mpr (le_of_not_ge hA))]
    constructor
    · nlinarith [mul_nonneg (sq_nonneg a) ha]
    · nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ 3*h-a by linarith)]

theorem ramp_square_sum (K : ℕ) (x h : ℝ) (hh : 0 < h) :
    let Q := (ramp x^3-ramp (x-h*(K:ℝ))^3)/(3*h)
    Q ≤ (∑ y ∈ range K, ramp (x-h*(y:ℝ))^2) ∧
    (∑ y ∈ range K, ramp (x-h*(y:ℝ))^2) ≤ Q+ramp x^2-ramp (x-h*(K:ℝ))^2 := by
  dsimp only
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ,Nat.cast_succ,show x-h*((K:ℝ)+1) = (x-h*(K:ℝ))-h by ring]
    obtain ⟨h₁,h₂⟩ := ramp_cube_diff (x-h*(K:ℝ)) h hh
    have he : (ramp x^3-ramp (x-h*(K:ℝ)-h)^3)/(3*h) =
        (ramp x^3-ramp (x-h*(K:ℝ))^3)/(3*h) +
          (ramp (x-h*(K:ℝ))^3-ramp (x-h*(K:ℝ)-h)^3)/(3*h) := by ring
    rw [he]
    constructor <;> linarith [ih.1,ih.2]

theorem finite_ramp_deficit {ι : Type*} (S : Finset ι) (d : ι → ℕ) (J μ : ℕ) (A : ℝ)
    (hJ : ∀ i ∈ S, (d i:ℝ) < A → J ≤ d i)
    (hMultiplicity : ∀ z : ℕ,
      ((S.filter fun i => (d i:ℝ) < A).filter fun i => d i = z).card ≤ μ) :
    (∑ i ∈ S, ramp (A-(d i:ℝ))) ≤ (μ:ℝ)*rampPrimitive (ramp (A-(J:ℝ))) := by
  classical
  let T := S.filter fun i => (d i:ℝ) < A
  let g i := d i-J
  let K := ⌈ramp (A-(J:ℝ))⌉₊
  have hEq : (∑ i ∈ S, ramp (A-(d i:ℝ))) = ∑ i ∈ T, ramp (A-(J:ℝ)-(g i:ℝ)) := by
    unfold T
    rw [sum_filter]
    apply sum_congr rfl
    intro i hi
    by_cases ht : (d i:ℝ) < A
    · rw [ite_eq_left ht]
      have he : (g i:ℝ) = (d i:ℝ)-(J:ℝ) := Nat.cast_sub (hJ i hi ht)
      rw [he]
      congr 1
      ring
    · rw [ite_eq_right ht,ramp_of_nonpos (by linarith)]
  have hmap : ∀ i ∈ T, g i ∈ range K := by
    intro i hi
    obtain ⟨hi,ht⟩ := mem_filter.mp hi
    apply mem_range.mpr
    unfold K
    rw [Nat.lt_ceil]
    have he : (g i:ℝ) = (d i:ℝ)-(J:ℝ) := Nat.cast_sub (hJ i hi ht)
    rw [he]
    exact (by linarith : (d i:ℝ)-(J:ℝ) < A-(J:ℝ)).trans_le (le_ramp _)
  have hμ (z : ℕ) : (T.filter fun i => g i=z).card ≤ μ := by
    have he : (T.filter fun i => g i=z) = T.filter fun i => d i=z+J := by
      ext i
      simp only [mem_filter]
      apply and_congr_right
      intro hi
      have h := mem_filter.mp hi
      unfold g
      have hj := hJ i h.1 h.2
      omega
    rw [he]
    exact hMultiplicity _
  rw [hEq,← sum_fiberwise_of_maps_to' hmap (fun z => ramp (A-(J:ℝ)-(z:ℝ)))]
  have hsum : (∑ z ∈ range K, ∑ _i ∈ T.filter (fun i => g i=z), ramp (A-(J:ℝ)-(z:ℝ))) ≤
      (μ:ℝ)*(∑ z ∈ range K, ramp (A-(J:ℝ)-(z:ℝ))) := by
    rw [mul_sum]
    apply sum_le_sum
    intro z _
    simp only [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hμ z) (ramp_nonneg _)
  exact hsum.trans (mul_le_mul_of_nonneg_left (ramp_sum_le K (A-(J:ℝ))) (Nat.cast_nonneg _))

end FibFrame.Gates
