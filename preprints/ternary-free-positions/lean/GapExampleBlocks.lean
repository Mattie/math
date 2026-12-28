module

public import IntervalLift

@[expose] public section

/-! Clean square and cubic blocks for the low-gap construction. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.GapExample
open Erdos406Runs.Witness Erdos406Runs.FirstZeroLow

def lowWord (d : ℕ) : ℕ := 1 + 3^d
def secondWord (d : ℕ) : ℕ := 3^d + 3^(3*d-1)
def thirdWord (a d : ℕ) : ℕ := if 4*d < a then 3^(4*d) else 0

lemma B_form (j : ℕ) : (B j : ℤ) + 2*aa j = 3^j*aa j := by
  cases j with
  | zero => decide
  | succ j =>
    have hj : 2 ≤ 3^(j+1) :=
      (by decide : 2 ≤ 3^1).trans (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [B, aa, Int.natCast_mul, Int.natCast_sub hj, Int.natCast_pow, Nat.cast_ofNat]
    ring

/-- The digits of the binomial cubic coefficient occupy fewer than `2*j+1` columns. -/
theorem word_B (j : ℕ) : Word (2*j) (B j : ℤ) := by
  cases j with
  | zero => exact Word.zero 0
  | succ j =>
    have ha : aa (j+1) = 1+3*aa j := by
      have h := two (j+1)
      rw [pow_succ] at h
      have := two j
      omega
    have hB : (B (j+1) : ℤ) = 1+3^(j+1+1)*aa j := by
      calc
        _ = 1+3^(j+1)*(aa (j+1)-1) := by
          linear_combination B_form (j+1) - two (j+1)
        _ = _ := by rw [ha, pow_succ _ (j+1)]; ring
    rw [hB]
    simpa only [show j+1+1+j = 2*(j+1) by omega] using
      (Word.one (n := j+1+1) (by omega)).join (ones_word (two j))

theorem square_identity (d j : ℕ) :
    (secondWord d : ℤ) + aa j*(lowWord d : ℤ)^2 =
      aa j + 3^(d+j) + 3^(2*d)*aa j + 3^(3*d-1) := by
  simp only [secondWord, lowWord, Int.natCast_add, Int.natCast_pow, Nat.cast_ofNat,
    pow_add, pow_mul']
  linear_combination (3:ℤ)^d * two j

theorem cubic_identity {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    upperRow j (lowWord d : ℤ) (secondWord d : ℤ) (3^(4*d)) =
      (B j : ℤ) + 3^(d+j+1)*aa j + 3^(2*d+j+1)*aa j +
        3^(3*d+j)*aa j + 3^(4*d+j) := by
  have h3 : 3 * (3:ℤ)^(3*d-1) = ((3:ℤ)^d)^3 := by
    rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ 3*d by omega), mul_comm 3 d, pow_mul]
  simp only [upperRow, lowWord, secondWord, Int.natCast_add, Int.natCast_pow,
    Nat.cast_ofNat, pow_add, pow_one, pow_mul']
  linear_combination (2*aa j*(1+(3:ℤ)^d))*h3 +
    (3*(3:ℤ)^d+3*((3:ℤ)^d)^2+((3:ℤ)^d)^3)*B_form j + ((3:ℤ)^d)^4*two j

theorem low_word {a d : ℕ} (hd : 1 ≤ d) (ha : d+1 ≤ a) :
    Word a (lowWord d : ℤ) := by
  have h := (Word.one (n := d) hd).join (Word.one (n := 1) (by decide))
  simpa [lowWord] using h.pad ha

theorem third_word (a d : ℕ) : Word a (thirdWord a d : ℤ) := by
  unfold thirdWord
  split
  · have h := (Word.one (n := 1) (by decide)).shift (4*d)
    simpa using h.pad (show 4*d+1 ≤ a by omega)
  · exact Word.zero _

theorem square_word {a d j : ℕ} (ha : 3*d+1 ≤ a) (hj : j < d) :
    Word (a-1) ((secondWord d : ℤ) + aa j*(lowWord d : ℤ)^2) := by
  have h₀ : Word j (aa j) := ones_word (two j)
  have h₁ : Word (2*d) (aa j + 3^(d+j)) := by
    simpa only [mul_one, show d+j+(d-j) = 2*d by omega] using
      (h₀.pad (show j ≤ d+j by omega)).join (Word.one (n := d-j) (by omega))
  have h₂ : Word (3*d-1) (aa j + 3^(d+j) + 3^(2*d)*aa j) := by
    simpa only [show 2*d+(d-1) = 3*d-1 by omega] using h₁.join (h₀.pad (show j ≤ d-1 by omega))
  have h₃ : Word (3*d) (aa j + 3^(d+j) + 3^(2*d)*aa j + 3^(3*d-1)) := by
    simpa only [mul_one, Nat.sub_add_cancel (by omega : 1 ≤ 3*d)] using
      h₂.join (Word.one (n := 1) (by decide))
  rw [square_identity]
  exact h₃.pad (by omega)

theorem cubic_word {d j : ℕ} (hd : 1 ≤ d) (hj : j < d) :
    Word (4*d+j+1) (upperRow j (lowWord d : ℤ) (secondWord d : ℤ) (3^(4*d))) := by
  have hA : Word j (aa j) := ones_word (two j)
  have h₁ := ((word_B j).pad (show 2*j ≤ d+j+1 by omega)).join hA
  have h₂ := (h₁.pad (show d+j+1+j ≤ 2*d+j+1 by omega)).join hA
  have h₃ := (h₂.pad (show 2*d+j+1+j ≤ 3*d+j by omega)).join hA
  have h₄ := (h₃.pad (show 3*d+j+j ≤ 4*d+j by omega)).join (Word.one (n := 1) (by decide))
  rw [cubic_identity hd j]
  simpa only [mul_one] using h₄

theorem cubic_clean {a d j : ℕ} (hd : 1 ≤ d) (hj : j < d) :
    CleanTo a (upperRow j (lowWord d : ℤ) (secondWord d : ℤ) (thirdWord a d : ℤ)) := by
  have hb := of_word (cubic_word hd hj) a
  have h : (thirdWord a d : ℤ) ≡ (3:ℤ)^(4*d) [ZMOD (3:ℤ)^a] := by
    unfold thirdWord
    split
    · simp
    · apply Int.modEq_of_dvd
      simp only [Int.natCast_zero, sub_zero]
      exact pow_dvd_pow _ (by omega)
  have hm : upperRow j (lowWord d : ℤ) (secondWord d : ℤ) (thirdWord a d : ℤ) ≡
      upperRow j (lowWord d : ℤ) (secondWord d : ℤ) (3^(4*d)) [ZMOD (3:ℤ)^a] :=
    (h.add_right _).add_right _
  change _ % (3:ℤ)^a = _ % (3:ℤ)^a at hm
  unfold CleanTo
  rw [hm]
  exact hb

end Erdos406Runs.Intervals.GapExample
