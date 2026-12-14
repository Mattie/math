module

public import Square
public import Attained

@[expose] public section

namespace Multiplicity
open PowerSeries
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  {H b u q : ℕ} {a : K} {r : ℝ}

theorem hi_last (hu : u < b) (hq : q < H+b) (h₁ : ‖(b:K)/(H+b:ℕ)‖ = 1)
    (h₂ : ‖a*u/(H+u:ℕ)‖ ≤ 1) : Last (hi H b u q a) 1 (H+b) := by
  have h : weight (hi H b u q a) 1 (H+b) = 1 := by
    unfold hi
    rw [weight_dominant one_pos, weight_dominant one_pos, weight_term, h₁, one_pow, one_mul]
    · rw [weight_other _ _ hq.ne', weight_term, h₁, one_pow]; norm_num
    · rw [weight_other _ _ (by omega), weight_dominant one_pos, weight_term, h₁, one_pow]; norm_num
      rw [weight_other _ _ hq.ne', weight_term, h₁, one_pow]; norm_num
  constructor
  · rw [h]; exact one_pos
  · intro i
    rw [h]
    apply Bound.add _ _ one_pos
    · apply Bound.add _ _ one_pos
      · apply (term_bound one_pos _ _).mono
        rw [h₁, one_pow, one_mul]
      · apply (term_bound one_pos _ _).mono
        simp
    · apply (term_bound one_pos _ _).mono
      simpa using h₂
  · intro i hi'
    rw [h]
    apply (weight_add one_pos _ _ _).trans_lt
    apply max_lt
    · apply (weight_add one_pos _ _ _).trans_lt
      rw [weight_other _ _ hi'.ne', weight_other _ _ (by omega)]
      norm_num
    rw [weight_other _ _ (by omega)]
    exact one_pos

theorem square_last [CharZero K] (hr : 0 < r) (hH : 0 < H) (hqu : 3 ≤ q+u)
    (hl : ‖a*u‖ * r^u ≤ ‖(b:K)‖ * r^b)
    (h₁ : ‖(q:K)*b*(q-b:K)‖ * r^(q+b) < ‖(q:K)*(a*u)*(q-u:K)‖ * r^(q+u))
    (h₂ : ‖(H:K)‖ * r^H * ((‖(b:K)‖*r^b)*(‖(b:K)‖*r^b)) <
      ‖(q:K)*(a*u)*(q-u:K)‖ * r^(q+u)) :
    Last (wr ![1,lo b u a,hi H b u q a]) r (q+u-3) := by
  have hg : Bound (euler (lo b u a)) r (‖(b:K)‖*r^b) := by
    rw [lo, euler_add, euler_term, euler_term, one_mul]
    exact (term_bound hr _ _).add ((term_bound hr _ _).mono hl) hr
  apply Last.unshift (k := 3) hr
  rw [square_wr _ _ _ _ _ hH, Nat.sub_add_cancel hqu, pow_two]
  exact term_peak hr (((term_bound hr _ _).mono (le_max_left _ _)).add
    (((term_bound hr _ _).mul (hg.mul hg hr) hr).mono (le_max_right _ _)) hr) (max_lt h₁ h₂)

end Multiplicity
