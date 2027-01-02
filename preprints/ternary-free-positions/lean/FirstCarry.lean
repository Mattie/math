module

public import CarryGap

@[expose] public section

/-! Rigidity of the first outgoing carry. Two upper digits already suffice. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap
open Erdos406Runs.Witness Erdos406Runs.Restart Erdos406Runs.FirstZeroLow GapExample

variable {a J j n e d m : ℕ} {x Z z : ℤ}

lemma upper_mod_nine (hj : 1 ≤ j) (hx : x%3=1) (hz : Z%3=0) :
    upperRow j x Z z ≡ z+1 [ZMOD 9] := by
  obtain ⟨b,hb⟩ := Int.dvd_of_emod_eq_zero (show (x-1)%3=0 by omega)
  obtain ⟨v,hv⟩ := Int.dvd_of_emod_eq_zero hz
  obtain ⟨r,hr⟩ := pow_dvd_pow (3:ℤ) hj
  rw [pow_one] at hr
  have a : aa j = 1+3*aa (j-1) := by
    have := two j
    have := two (j-1)
    have eq : (3:ℤ)^j=3^(j-1)*3 := by rw [←pow_succ,Nat.sub_add_cancel hj]
    omega
  have t : (B j:ℤ) = 1+9*(r*aa (j-1)) := by
    have h : (B j:ℤ)=1+3^j*(aa j-1) := by linear_combination B_form j - two j
    rw [h,hr,a]
    ring
  rw [upperRow,t,show x=1+3*b by omega,hv]
  apply Int.modEq_of_dvd
  refine ⟨-(2*aa j*(1+3*b)*v + b + 3*b^2 + 3*b^3 + r*aa (j-1)*(1+3*b)^3),?_⟩
  ring

private theorem no_first (hj : 2 ≤ J) (hm : 1 ≤ m) (hx : x%3=1)
    (hz : Word m Z) (h : x^2 < (3:ℤ)^m)
    (sq : ∀ j ≤ J, CleanTo m (Z+aa j*x^2))
    (c : ∀ j ≤ J, CleanTo 2 (upperRow j x Z z+(Z+aa j*x^2)/3^m)) :
    ∀ j ≤ J, Z+aa j*x^2 < 3^m := by
  let H := (3:ℤ)^m
  have hH : 0 < H := pos3i m
  have z0 : 0 ≤ Z := hz.1
  have zh : 2*Z < H := hz.half
  have sq1 : CleanTo m (Z+x^2) := by simpa only [show aa 1=1 by rfl,one_mul] using sq 1 (by omega)
  have z3 : Z%3=0 := by
    have l := hz.clean 0 hm
    have u := sq1.bit_le 0 hm
    have e : x^2 ≡ 1 [ZMOD 3] := (show x ≡ 1 [ZMOD 3] from hx).pow 2
    have e' : (Z+x^2)%3 = (Z+1)%3 := e.add_left Z
    simp only [bit,pow_zero,Int.ediv_one] at l u
    omega
  have cz : CleanTo 2 z := by
    simpa only [upperRow,show aa 0=0 by rfl,show B 0=0 by rfl,Int.natCast_zero,
      zero_mul,mul_zero,add_zero,Int.ediv_eq_zero_of_lt z0 (by change Z < H; omega : Z < 3^m)]
      using c 0 (by omega)
  have clean (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ J) :
      CleanTo 2 (z+1+(Z+aa j*x^2)/H) :=
    clean_congr (c j hj') ((upper_mod_nine hj hx z3).add_right _)
  have first : Z+x^2 < H := by
    by_contra! bad
    have q1 : (Z+x^2)/H = 1 := by
      apply le_antisymm
      · have : (Z+x^2)/H < 2 := (Int.ediv_lt_iff_lt_mul hH).mpr (by change x^2 < H at h; omega)
        omega
      · exact (Int.le_ediv_iff_mul_le hH).mpr (by omega)
    have sq2 : CleanTo m (Z+4*x^2) := by simpa only [show aa 2=4 by rfl] using sq 2 (by omega)
    have q2 : 3 ≤ (Z+4*x^2)/H ∧ (Z+4*x^2)/H < 5 := by
      have lt : 2*((Z+4*x^2)%H) < H := sq2.half
      have add := Int.emod_add_mul_ediv (Z+4*x^2) H
      constructor
      · by_contra! u
        have := mul_le_mul_of_nonneg_left (show (Z+4*x^2)/H ≤ 2 by omega) hH.le
        linarith only [add,lt,this,bad,zh]
      · exact (Int.ediv_lt_iff_lt_mul hH).mpr (by change x^2 < H at h; omega)
    have h1 := clean 1 le_rfl (by omega)
    have h2 := clean 2 (by omega) hj
    rw [show aa 1=1 by rfl,one_mul,q1] at h1
    rw [show aa 2=4 by rfl] at h2
    have a0 := cz.bit_le 0 (by decide)
    have a1 := cz.bit_le 1 (by decide)
    have b0 := h1.bit_le 0 (by decide)
    have b1 := h1.bit_le 1 (by decide)
    have c0 := h2.bit_le 0 (by decide)
    have c1 := h2.bit_le 1 (by decide)
    simp only [bit,pow_zero,pow_one,Int.ediv_one] at a0 a1 b0 b1 c0 c1
    omega
  have half (j : ℕ) (hj' : j ≤ J) (lt : Z+aa j*x^2 < H) : 2*(Z+aa j*x^2) < H := by
    have t : 0 ≤ aa j := by unfold aa; positivity
    have w : 0 ≤ Z+aa j*x^2 := add_nonneg z0 (mul_nonneg t (sq_nonneg _))
    have aux : 2*((Z+aa j*x^2)%H) < H := (sq j hj').half
    rwa [Int.emod_eq_of_lt w lt] at aux
  have one : 2*(Z+x^2) < H := by
    have t := half 1 (by omega)
    rw [show aa 1=1 by rfl,one_mul] at t
    exact t first
  have q1 : (Z+x^2)/H = 0 := Int.ediv_eq_zero_of_lt (add_nonneg z0 (sq_nonneg _)) first
  have h1 := clean 1 le_rfl (by omega)
  rw [show aa 1=1 by rfl,one_mul,q1,add_zero] at h1
  intro j hj'
  induction j with
  | zero =>
    rw [show aa 0=0 by rfl,zero_mul,add_zero]
    change Z < H
    omega
  | succ j ih =>
    have prev := half j (by omega) (ih (by omega))
    have eq : aa (j+1) = 3*aa j+1 := by
      have a := two (j+1)
      rw [pow_succ] at a
      have := two j
      omega
    by_contra! bad
    have q : (Z+aa (j+1)*x^2)/H = 1 := by
      apply le_antisymm
      · have aux : (Z+aa (j+1)*x^2)/H < 2 := by
          rw [Int.ediv_lt_iff_lt_mul hH,eq]
          linarith only [one,prev,z0]
        omega
      · exact (Int.le_ediv_iff_mul_le hH).mpr (by rw [one_mul]; exact bad)
    have h2 := clean (j+1) (by omega) hj'
    rw [q] at h2
    have a0 := cz.bit_le 0 (by decide)
    have b0 := h1.bit_le 0 (by decide)
    have c0 := h2.bit_le 0 (by decide)
    simp only [bit,pow_zero,Int.ediv_one] at a0 b0 c0
    omega

/-- On a clean chain, the square alone decides if the entire middle block
is free from outgoing carries. The cutoff does not depend on the row count. -/
theorem chain_iff_square (ha : 2 ≤ a) (hj : 2 ≤ J) (hn : 2 ≤ n) (hn' : n ≤ a)
    (he : Layer a e) (cl : ∀ j ≤ J, CleanTo (height a+n) (actual a e j)) :
    Chain a J n e ↔ (lowBlock a e)^2 < (3:ℤ)^(a-1) := by
  rw [chain_iff_no_carry (by omega) hn' he cl]
  constructor
  · intro h
    have f := h 1 (by omega)
    rw [show aa 1=1 by rfl,one_mul] at f
    have z := Int.emod_nonneg (actual a e 0 / 3^a) (pos3i (a-1)).ne'
    omega
  · intro h
    obtain ⟨sq,c⟩ := power_blocks_with_carry (by omega : 1 ≤ a) (at_low he) cl hn'
      (Z:=middle a e) rfl
    exact no_first hj (by omega) (low_unit (by omega) he cl) (word_middle (by omega) he cl)
      h sq (fun j hj' => shorten (c j hj') hn)

/-- Within the small-square range, for each prescribed layer an allowed
second one is realized arbitrarily often, even with the entire upper block clean. -/
theorem square_spectrum (ha : 2 ≤ a) (hj : 6 ≤ J) (hd : 1 ≤ d)
    (hn : min a (2*J+4) ≤ n) (hn' : n ≤ a) (limit : ℕ) :
    (∃ e > limit, Layer a e ∧ (∀ j ≤ J, CleanTo (height a+n) (actual a e j)) ∧
      (lowBlock a e)^2 < (3:ℤ)^(a-1) ∧ Second a e d) ↔ J < d ∧ 2*d+J+1 ≤ a := by
  rw [←gap_spectrum (by omega : 1 ≤ a) hj hd hn hn' limit]
  constructor
  · rintro ⟨e,h,he,cl,b,hs⟩
    exact ⟨e,h,(chain_iff_square ha (by omega) (by omega) hn' he cl).mpr b,hs⟩
  · rintro ⟨e,h,w,hs⟩
    exact ⟨e,h,w.1,w.2.1,(chain_iff_square ha (by omega) (by omega) hn' w.1 w.2.1).mp w,hs⟩

/-- If the square is small, then it is in fact exponentially smaller. -/
theorem square_jump (ha : 2 ≤ a) (hj : 2 ≤ J) (hn : 2 ≤ n) (hn' : n ≤ a)
    (he : Layer a e) (cl : ∀ j ≤ J, CleanTo (height a+n) (actual a e j)) :
    ((3:ℤ)^J-1)*(lowBlock a e)^2 ≤ 3^(a-1) ∨ (3:ℤ)^(a-1) ≤ (lowBlock a e)^2 := by
  exact or_iff_not_imp_right.mpr fun h => ((chain_iff_square ha hj hn hn' he cl).mpr
    (lt_of_not_ge h)).2.2

end Erdos406Runs.Intervals.Long.Gap
