module

public import IntervalData

@[expose] public section

/-!
A moving lowest trit forces a constant interval in the background word.
The rows in this file are h + 3^j b + 9^j q. Nothing is assumed about q.
-/

set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long
open Erdos406Runs.Witness

variable {n l J k i : ℕ} {x y h b q : ℤ}

lemma shorten (h : CleanTo n x) (hl : l ≤ n) : CleanTo l x :=
  clean_at fun i hi => h.bit_le i (by omega)

lemma clean_congr (h : CleanTo n x) (he : x ≡ y [ZMOD (3:ℤ)^n]) :
    CleanTo n y := by
  unfold CleanTo at *
  rwa [← he]

lemma clean_add (hc : CleanTo n x) (hi : n ≤ i) (z : ℤ) :
    CleanTo n (x + 3^i*z) := by
  apply clean_at
  intro t ht
  rw [low_bit _ _ (show t < i by omega)]
  exact hc.bit_le _ ht

lemma slice_bit (x : ℤ) (a t : ℕ) : bit (x / 3^a) t = bit x (a+t) := by
  rw [bit, bit, Int.ediv_ediv_of_nonneg (pos3i _).le, ← pow_add]

lemma cut (hc : CleanTo n x) (hi : i+l ≤ n) : CleanTo l (x / 3^i) := by
  apply clean_at
  intro t ht
  rw [slice_bit]
  exact hc.bit_le _ (by omega)

lemma eq_of_bits (he : ∀ i < n, bit x i = bit y i) :
    x ≡ y [ZMOD (3:ℤ)^n] := by
  induction n generalizing x y with
  | zero => simp [Int.ModEq]
  | succ n ih =>
    have bottom := he 0 (by omega)
    simp only [bit, pow_zero, Int.ediv_one] at bottom
    have up : x / 3 ≡ y / 3 [ZMOD (3:ℤ)^n] := by
      apply ih
      intro i hi
      simpa only [pow_one] using
        (show bit (x / (3:ℤ)^1) i = bit (y / (3:ℤ)^1) i by
          rw [slice_bit,slice_bit]
          exact he _ (by omega))
    obtain ⟨a,ha⟩ := up.dvd
    apply Int.modEq_of_dvd
    refine ⟨a,?_⟩
    rw [pow_succ', mul_assoc, ← ha]
    omega

lemma split_power (b : ℤ) (l : ℕ) :
    (∃ z : ℤ, b = 3^l*z) ∨ ∃ k < l, ∃ z : ℤ, b = 3^k*z ∧ z % 3 ≠ 0 := by
  induction l with
  | zero => exact Or.inl ⟨b, by simp⟩
  | succ l ih =>
    rcases ih with ⟨z, rfl⟩ | ⟨k,hk,z,hb,hz⟩
    · by_cases h : z % 3 = 0
      · left
        refine ⟨z/3, ?_⟩
        rw [pow_succ, mul_assoc, show 3*(z/3) = z by omega]
      · exact Or.inr ⟨l,by omega,z,rfl,h⟩
    · exact Or.inr ⟨k,by omega,z,hb,hz⟩

/-- Simultaneously clean rows of a quadratic in the geometric parameter. -/
def Rows (J n : ℕ) (h b q : ℤ) : Prop :=
  ∀ j ≤ J, CleanTo n (h + 3^j*b + 3^(2*j)*q)

/-- The row J agrees with the background for J+k places. -/
lemma background (rows : Rows J n h (3^k*b) q) (hk : k ≤ J)
    (hn : l ≤ n) (hl : l ≤ J+k) : CleanTo l h := by
  have last := rows J le_rfl
  rw [←mul_assoc, ←pow_add] at last
  apply clean_at
  intro t ht
  have a := last.bit_le t (by omega)
  rw [low_bit _ _ (show t < 2*J by omega), low_bit _ _ (show t < J+k by omega)] at a
  exact a

lemma shifted (rows : Rows J n h (3^k*b) q) {s : ℕ}
    (hj : k+s ≤ J) (hn : 2*k+s+l ≤ n) :
    CleanTo l (h / 3^(2*k+s) + b + 3^s*q) := by
  have a := rows (k+s) hj
  have e : h + 3^(k+s)*(3^k*b) + 3^(2*(k+s))*q =
      h + 3^(2*k+s)*(b+3^s*q) := by
    rw [show 2*(k+s) = 2*k+s+s by omega, show 2*k = k+k by omega]
    simp only [pow_add]
    ring
  rw [e] at a
  have z := cut a hn
  rwa [Int.add_mul_ediv_left _ _ (pos3i _).ne', ← add_assoc] at z

/-- Only one clean trit can stay clean upon adding a fixed nonzero trit. -/
lemma frozen (rows : Rows J n h (3^k*b) q) (hb : b % 3 ≠ 0)
    {s : ℕ} (hs : 0 < s) (hj : k+s < J) (hn : 2*k+s < n) :
    bit h (2*k+s) = if b % 3 = 1 then 0 else 1 := by
  have a := (background rows (by omega) (l:=2*k+s+1) (by omega) (by omega)).bit_le
    (2*k+s) (by omega)
  have d := (shifted rows (s:=s) (l:=1) (by omega) (by omega)).bit_le 0 (by decide)
  rw [low_bit _ _ hs] at d
  simp only [bit, pow_zero, Int.ediv_one] at a d ⊢
  split <;> omega

/-- A long strip in which the background is constant exposes every shift of q. -/
lemma moving (rows : Rows J n h (3^k*b) q) (hb : b % 3 ≠ 0)
    (hj : k+2*l+2 ≤ J) (hn : 2*k+2*l+2 ≤ n) :
    ∃ x : ℤ, ∀ t : ℕ, CleanTo l (x + 3^t*q) := by
  let z := h / 3^(2*k+1) + b
  have part (t : ℕ) (ht : t ≤ l) : CleanTo l (z / 3 + 3^t*q) := by
    have e : h / 3^(2*k+(t+1)) ≡ h / 3^(2*k+1) [ZMOD (3:ℤ)^(l+1)] := by
      apply eq_of_bits
      intro i hi
      rw [slice_bit,slice_bit, Nat.add_assoc, Nat.add_assoc (2*k) 1 i]
      rw [frozen rows hb (s:=t+1+i) (by omega) (by omega) (by omega),
        frozen rows hb (s:=1+i) (by omega) (by omega) (by omega)]
    have a := shifted rows (s:=t+1) (l:=l+1) (by omega) (by omega)
    have d : CleanTo (l+1) (z + 3^(t+1)*q) :=
      clean_congr a ((e.add_right b).add_right _)
    have u := cut d (i:=1) (l:=l) (by omega)
    rwa [pow_one, pow_succ', mul_assoc, Int.add_mul_ediv_left _ _ (by decide)] at u
  refine ⟨z/3, fun t => ?_⟩
  by_cases ht : t ≤ l
  · exact part _ ht
  have base : CleanTo l (z/3) := by
    apply clean_at
    intro i hi
    have a := (part l le_rfl).bit_le i hi
    rwa [low_bit _ _ hi] at a
  exact clean_add base (by omega) _

theorem remove_linear (rows : Rows J n h b q)
    (hj : 3*l+1 ≤ J) (hn : 4*l ≤ n) :
    ∃ x : ℤ, ∀ j : ℕ, CleanTo l (x+3^(2*j)*q) := by
  rcases split_power b l with ⟨b,rfl⟩ | ⟨k,hk,b,rfl,hb⟩
  · refine ⟨h,fun j => ?_⟩
    by_cases ha : j ≤ J
    · apply clean_at
      intro i hi
      have a := (rows j ha).bit_le i (by omega)
      rw [← mul_assoc, ←pow_add, add_right_comm, low_bit _ _ (show i < j+l by omega)] at a
      exact a
    exact clean_add (background rows (by omega) (by omega) (by omega)) (by omega) _
  · obtain ⟨x,hx⟩ := moving rows hb (l:=l) (by omega) (by omega)
    exact ⟨x,fun j => hx (2*j)⟩

end Erdos406Runs.Intervals.Long
