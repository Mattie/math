module

public import SquareVal

@[expose] public section

namespace Multiplicity
variable (p : ℕ) [hp : Fact p.Prime] {x : ℝ}

theorem choose_low (hx : 2 ≤ x) :
    ∃ c : ℕ, ¬ p ∣ c ∧ (c:ℝ) ≤ x ∧ x < c+2 := by
  let n := ⌊x⌋₊
  have h₀ : 2 ≤ n := (Nat.le_floor (by norm_num; exact hx))
  have h₁ : (n:ℝ) ≤ x := Nat.floor_le (by linarith)
  have h₂ : x < (n:ℝ)+1 := Nat.lt_floor_add_one x
  by_cases h : p ∣ n
  · refine ⟨n-1,?_,?_,?_⟩
    · intro h'
      have he : p ∣ (n-1)+1 := by rwa [Nat.sub_add_cancel (by omega)]
      exact hp.out.not_dvd_one ((Nat.dvd_add_iff_right h').mpr he)
    · rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
    rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
  exact ⟨n,h,h₁,by linarith⟩

theorem choose_high (hx : (p:ℝ) ≤ x) :
    ∃ D : ℕ, padicValNat p D = 1 ∧ (D:ℝ) ≤ x ∧ x < D+(p:ℝ)^2 := by
  have h0 : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  let t := ⌊(x-p)/(p:ℝ)^2⌋₊
  have h₁ : (t:ℝ) ≤ (x-p)/(p:ℝ)^2 :=
    Nat.floor_le (div_nonneg (sub_nonneg.mpr hx) (by positivity))
  have h₂ : (x-p)/(p:ℝ)^2 < (t:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at h₁
  rw [div_lt_iff₀ (by positivity)] at h₂
  have h : ¬ p ∣ p*t+1 := fun H =>
    hp.out.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_right p t)).mpr H)
  refine ⟨p*(p*t+1),?_,?_,?_⟩
  · rw [padicValNat.mul hp.out.ne_zero (by omega),padicValNat.self hp.out.one_lt,
      padicValNat.eq_zero_of_not_dvd h,add_zero]
  · push_cast; linarith
  push_cast; linarith

end Multiplicity
