module

public import Projection
public import SharpSigns

@[expose] public section

/-! Sharp width for detecting all signed prefixes which admit a lift. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long
open Erdos406Runs.Witness Paired Paired.Balanced

variable {J n l k : ℕ} {h b q c : ℤ}

/-- The first width at which every violation can be detected, for l at least 3. -/
def width (l : ℕ) := 2*((3*l+1)/2)

/-- The least last row index which detects every violation, at l at least 3. -/
def lastIndex (l : ℕ) := 2*l + 1 + l%2

lemma all_shifts {x : ℤ} (a : ∀ t : ℕ, CleanTo l (x + 3^t*q)) : OneSign l q := by
  have base : CleanTo l x := by
    apply clean_at
    intro i hi
    have z := (a l).bit_le i hi
    rwa [low_bit _ _ hi] at z
  let u := l-1
  have read (i : ℕ) (hi : i < l) :
      0 ≤ sdigit q i + bit x u ∧ sdigit q i + bit x u ≤ 1 := by
    have hu : u < l := by dsimp [u]; omega
    have y := a (u-i)
    have z := sdigit_sub ((tidy_clean ..).mpr base) ((tidy_clean ..).mpr y) hu
    rw [add_sub_cancel_left,read_shift (d:=i) (by dsimp [u]; omega)] at z
    rw [z,sub_add_cancel]
    exact ⟨Int.emod_nonneg _ (by decide),y.bit_le u hu⟩
  by_cases e : bit x u ≤ 0
  · left
    intro i hi
    have := read i hi
    omega
  right
  intro i hi
  have := read i hi
  omega

lemma reduce_rows (a : Rows J n h (3*b) (3*q)) :
    Rows J (n-1) (h/3) b q := by
  intro j hj
  by_cases hn : 0 < n
  · have z := a j hj
    rw [show h+3^j*(3*b)+3^(2*j)*(3*q) = h+3*(3^j*b+3^(2*j)*q) by ring] at z
    have w := cut (i:=1) (l:=n-1) z (by omega)
    rwa [pow_one,Int.add_mul_ediv_left _ _ (by decide),←add_assoc] at w
  · exact clean_at (by intro i hi; omega)

lemma OneSign.shift (a : OneSign (l-1) q) : OneSign l (3*q) := by
  rw [show 3*q = 3^1*q by ring]
  rcases a with a|a
  · left
    intro i hi
    rw [sdigit_shift]
    split
    · exact a _ (by omega)
    · exact le_rfl
  right
  intro i hi
  rw [sdigit_shift]
  split
  · exact a _ (by omega)
  · exact le_rfl

/-- When q vanishes at the first place, the constant strip starts at zero. -/
lemma moving_zero (a : Rows J n h (3^0*b) q) (hb : b % 3 ≠ 0) (hq : q % 3 = 0)
    (hj : 2*l ≤ J) (hn : 2*l ≤ n) : OneSign l q := by
  have fixed (i : ℕ) (hi : i < 2*l) :
      bit h i = if b % 3 = 1 then 0 else 1 := by
    by_cases h0 : i = 0
    · subst i
      have z := (background a (l:=1) (by omega) (by omega) (by omega)).bit_le 0 (by omega)
      have u := (a 0 (by omega)).bit_le 0 (by omega)
      simp only [bit,mul_zero,pow_zero,one_mul,Int.ediv_one] at z u ⊢
      split <;> omega
    simpa only [mul_zero,zero_add] using
      frozen a hb (s:=i) (by omega) (by omega) (by omega)
  apply all_shifts (x:=h+b)
  intro t
  have part (s : ℕ) (hs : s ≤ l) : CleanTo l (h+b+3^s*q) := by
    have he : h / 3^(2*0+s) ≡ h [ZMOD (3:ℤ)^l] := by
      apply eq_of_bits
      intro i hi
      rw [slice_bit,fixed _ (by omega),fixed i (by omega)]
    exact clean_congr (shifted a (s:=s) (by omega) (by omega)) ((he.add_right b).add_right _)
  by_cases ht : t ≤ l
  · exact part t ht
  have base : CleanTo l (h+b) := by
    apply clean_at
    intro i hi
    have z := (part l le_rfl).bit_le i hi
    rwa [low_bit _ _ hi] at z
  exact clean_add base (by omega) _

/-- Unless the linear term vanishes modulo the prefix, even the signs
on *different* parities agree. Small lengths carry slack from the induction. -/
lemma linear_rigidity (a : Rows J n h (3^k*b) q) (hk : k < l) (hb : b % 3 ≠ 0)
    (hj : lastIndex l ≤ J) (hj' : l+5 ≤ J) (hn : width l ≤ n) (hn' : l+6 ≤ n) :
    OneSign l q := by
  unfold lastIndex at hj
  induction k generalizing l n h q with
  | zero =>
    have hh : 2*l+2 ≤ n := by unfold width at hn; omega
    by_cases hm : 2*l+2 ≤ J
    · obtain ⟨x,hx⟩ := moving a hb (l:=l) (by omega) (by omega)
      exact all_shifts hx
    by_cases hq : q % 3 = 0
    · exact moving_zero a hb hq (by omega) (by omega)
    have z := compatible_rows a (r:=l-1) (by omega) (by omega)
    exact z.rigid (by omega) (by omega) (by omega) hb hq
  | succ k ih =>
    by_cases hq : q % 3 = 0
    · obtain ⟨u,rfl⟩ := Int.dvd_of_emod_eq_zero hq
      rw [pow_succ',mul_assoc] at a
      apply OneSign.shift
      apply ih (reduce_rows a) (by omega) (by omega) (by omega) _ (by omega)
      unfold width at *
      omega
    let r := max 2 (max ((l+1)/2) (l-(k+1)))
    have aj : k+1+2*r+2 ≤ J := by dsimp [r]; omega
    have an : 2*(k+1)+2*r+2 ≤ n := by dsimp [r]; unfold width at hn; omega
    apply (compatible_rows a aj an).rigid _ _ _ hb hq
    all_goals dsimp [r]; omega

lemma stationary (a : Rows J n h (3^l*b) q) (hj : l ≤ J) (hn : l ≤ n) :
    SignRule l q := by
  apply pure_iff.mp
  refine ⟨h,fun j => ?_⟩
  by_cases ht : j ≤ J
  · apply clean_at
    intro i hi
    have z := (a j ht).bit_le i (by omega)
    rw [←mul_assoc,←pow_add,add_right_comm,low_bit _ _ (by omega : i < j+l)] at z
    exact z
  exact clean_add (background a hj hn (by omega)) (by omega) _

theorem sharp_rigidity (a : Rows J n h b q)
    (hj : lastIndex l ≤ J) (hn : width l ≤ n) : SignRule l q := by
  unfold lastIndex at hj
  by_cases hl : l ≤ 2
  · intro i hi j hj hp
    rw [show j=i by omega]
    have := mul_self_nonneg (sdigit q i)
    omega
  rcases split_power b l with ⟨b,rfl⟩|⟨k,hk,b,rfl,hb⟩
  · exact stationary a (by omega) (by unfold width at hn; omega)
  exact (linear_rigidity a hk hb hj (by omega) hn (by unfold width at hn; omega)).sign

theorem sharp_necessary (a : Works J n c) (hj : lastIndex l ≤ J) (hn : width l ≤ n) :
    Admissible l c := by
  obtain ⟨h,b,q,e,rows⟩ := coordinates a
  exact ⟨q,e.of_dvd (pow_dvd_pow _ (by unfold width at hn; omega : l ≤ n)),
    sharp_rigidity rows hj hn⟩

theorem sharp_projection (hj : lastIndex l ≤ J) (hn : width l ≤ n) (c : ℤ) :
    (∃ d : ℤ, d ≡ c [ZMOD (3:ℤ)^l] ∧ Works J n d) ↔ Admissible l c := by
  constructor
  · rintro ⟨d,e,a⟩
    obtain ⟨q,r,hq⟩ := sharp_necessary a hj hn
    exact ⟨q,r.trans e,hq⟩
  · intro a
    obtain ⟨d,e,h⟩ := zero_extend a
    exact ⟨d,e,work_at_width (h n) J⟩

end Erdos406Runs.Intervals.Long
