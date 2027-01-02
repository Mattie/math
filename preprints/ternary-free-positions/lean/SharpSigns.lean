module

public import SharpColumns

@[expose] public section

/-! Reading earlier rows beyond the initial constant strip. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long
open Paired.Balanced

variable {k i r l : ℕ} {b q : ℤ}

/-- The nonzero digits have a single sign, even across the two parities. -/
def OneSign (l : ℕ) (q : ℤ) : Prop :=
  (∀ i < l, 0 ≤ sdigit q i) ∨ (∀ i < l, sdigit q i ≤ 0)

lemma OneSign.sign (a : OneSign l q) : SignRule l q := by
  intro i hi j hj _
  rcases a with a|a
  · have := mul_nonneg (a i hi) (a j hj)
    omega
  · have := mul_nonneg_of_nonpos_of_nonpos (a i hi) (a j hj)
    omega

lemma OneSign.flip (a : OneSign l (-q)) : OneSign l q := by
  simp only [OneSign,digit_neg,Left.nonneg_neg_iff,neg_nonpos] at a
  exact a.symm

lemma Compatible.positive (a : Compatible k r b q)
    (hr : 2 ≤ r) (hl : l ≤ 2*r) (hl' : l ≤ k+r ∨ k%2 = 0 ∧ l ≤ k+r+1)
    (hb : sdigit b 0 = 1) (hq : sdigit q 0 = 1) :
    ∀ i < l, 0 ≤ sdigit q i := by
  have hz (u : ℕ) (hu : 0 < u) (hu' : u ≤ r) : sdigit b u = 0 := by
    have ⟨z,v⟩ := a.linear hb hu hu'
    have := bounds b u
    rw [hq,low] at v
    omega
  have hg : sdigit q 1 ≠ 1 := by
    have z := a.back hb (t:=0) (i:=1) (by omega) (by omega) (by omega)
    rw [pow_zero,one_mul] at z
    change 0 ≤ low (next (q+b)) at z
    have h1 := hz 1 (by omega) (by omega)
    simp only [sdigit,tail,low,next] at h1 hq hb z ⊢
    omega
  have modB := zero_tail b hb hz
  intro i hi
  by_cases hsmall : i < r
  · have h := a.forward hb (s:=1) (i:=i+1) (by omega) (by omega)
    have no (u : ℕ) (hu : u < i+1) :
        -1 ≤ sdigit b u + sdigit (3^1*q) u ∧ sdigit b u + sdigit (3^1*q) u ≤ 1 := by
      rw [sdigit_shift]
      split
      · rw [hz u (by omega) (by omega),zero_add]
        exact bounds q _
      · rw [add_zero]
        exact bounds b _
    rw [digit_add no,hz (i+1) (by omega) (by omega),zero_add,sdigit_shift,
      ite_eq_left (by omega : 1 ≤ i+1),Nat.add_sub_cancel,low_of_signed (bounds q i)] at h
    exact h
  let t := i-r
  have ht : t ≤ k := by dsimp [t]; omega
  have hti : t+r = i := by dsimp [t]; omega
  have z := a.back hb ht (i:=i) (by omega) (by omega)
  suffices ∃ e, t ≤ e ∧ e < i ∧ sdigit q e ≠ 1 by
    obtain ⟨e,he,he',gap⟩ := this
    rwa [gap_digit he he' gap (by omega) modB] at z
  by_cases h0 : t = 0
  · exact ⟨1,by omega,by omega,hg⟩
  by_cases hp : t%2=0
  · exact ⟨t,le_rfl,by omega,a.even_gap hb hq (by omega) ht hp⟩
  exact ⟨t+1,by omega,by omega,a.even_gap hb hq (by omega) (by omega) (by omega)⟩

lemma Compatible.negative (a : Compatible k r b q)
    (hl : l ≤ 2*r) (hl' : l ≤ k+r+1)
    (hb : sdigit b 0 = 1) (hq : sdigit q 0 = -1) :
    ∀ i < l, sdigit q i ≤ 0 := by
  have ho (u : ℕ) (hu : u ≤ r) : sdigit b u = 1 := by
    by_cases hu' : u = 0
    · rwa [hu']
    have ⟨z,v⟩ := a.linear hb (by omega : 0 < u) hu
    have := bounds b u
    rw [hq,low] at v
    omega
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases h0 : i = 0
    · rw [h0,hq]
      decide
    let t := i-r
    have ht : t ≤ k := by dsimp [t]; omega
    have hti : i ≤ t+r := by dsimp [t]; omega
    have hti' : 2*t < i := by dsimp [t]; omega
    have z := a.back hb ht hti' hti
    have no (u : ℕ) (hu : u < i) :
        -1 ≤ sdigit q u + sdigit (3^t*b) u ∧ sdigit q u + sdigit (3^t*b) u ≤ 1 := by
      have := ih u hu (by omega)
      have := bounds q u
      rw [sdigit_shift]
      split
      · rw [ho _ (by omega)]
        omega
      · omega
    rw [digit_add no,sdigit_shift,ite_eq_left (by omega : t ≤ i),ho _ (by omega),low] at z
    have := bounds q i
    omega

lemma Compatible.rigid (a : Compatible k r b q) (hr : 2 ≤ r)
    (hl : l ≤ 2*r) (hl' : l ≤ k+r ∨ k%2 = 0 ∧ l ≤ k+r+1)
    (hb : b % 3 ≠ 0) (hq : q % 3 ≠ 0) : OneSign l q := by
  have main {b q : ℤ} (a : Compatible k r b q) (hb : sdigit b 0 = 1)
      (hq : q % 3 ≠ 0) : OneSign l q := by
    have h : sdigit q 0 = 1 ∨ sdigit q 0 = -1 := by
      simp only [sdigit,tail,low]
      omega
    rcases h with h|h
    · exact Or.inl (a.positive hr hl hl' hb h)
    · exact Or.inr (a.negative hl (by omega) hb h)
  by_cases z : sdigit b 0 = 1
  · exact main a z hq
  apply OneSign.flip
  apply main a.flip _ (by omega)
  simp only [sdigit,tail,low] at z ⊢
  omega

end Erdos406Runs.Intervals.Long
