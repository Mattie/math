module

public import FirstCarry
public import CarryLong

@[expose] public section

/-! A wider sharp gap spectrum. Here the square may occupy the entire
low block, and only part of the upper block needs to be clean. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap
open Erdos406Runs.Witness Erdos406Runs.Restart Erdos406Runs.FirstZeroLow

variable {a J e n d : ℕ} {x Z z : ℤ}

/-- At the first overflow, carries 1 and 4 are incompatible in two columns. -/
lemma overflow_edge (ha : 2 ≤ a) (hx : x%3=1) (hz : Word (a-1) Z)
    (lo : (3:ℤ)^(a-1) ≤ x^2) (hi : 8*x^2 < 9*(3:ℤ)^(a-1))
    (sq : CleanTo (a-1) (Z+x^2))
    (rows : ∀ j ≤ 2, CleanTo 2 (upperRow j x Z z+(Z+aa j*x^2)/3^(a-1))) : False := by
  let H := (3:ℤ)^(a-1)
  have hH : 0 < H := pos3i _
  have z0 : 0 ≤ Z := hz.nonneg
  have zh : 2*Z < H := hz.half
  change H ≤ x^2 at lo
  change 8*x^2 < 9*H at hi
  have z3 : Z%3=0 := by
    have l := hz.clean 0 (by omega)
    have u := sq.bit_le 0 (by omega)
    have e : x^2 ≡ 1 [ZMOD 3] := (show x ≡ 1 [ZMOD 3] from hx).pow 2
    have e' : (Z+x^2)%3 = (Z+1)%3 := e.add_left Z
    simp only [bit,pow_zero,Int.ediv_one] at l u
    omega
  have cz : CleanTo 2 z := by
    simpa only [upperRow,show aa 0=0 by rfl,show B 0=0 by rfl,Int.natCast_zero,
      zero_mul,mul_zero,add_zero,Int.ediv_eq_zero_of_lt z0 (by change Z < H; omega : Z < 3^(a-1))]
      using rows 0 (by omega)
  have clean (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 2) :
      CleanTo 2 (z+1+(Z+aa j*x^2)/H) :=
    clean_congr (rows j hj') ((upper_mod_nine hj hx z3).add_right _)
  have q1 : (Z+x^2)/H = 1 := by
    have h1 : 1 ≤ (Z+x^2)/H := (Int.le_ediv_iff_mul_le hH).mpr (by omega)
    have h2 : (Z+x^2)/H < 2 := (Int.ediv_lt_iff_lt_mul hH).mpr (by omega)
    omega
  have q2 : (Z+4*x^2)/H = 4 := by
    have h1 : 4 ≤ (Z+4*x^2)/H := (Int.le_ediv_iff_mul_le hH).mpr (by omega)
    have h2 : (Z+4*x^2)/H < 5 := (Int.ediv_lt_iff_lt_mul hH).mpr (by omega)
    omega
  have h1 := clean 1 le_rfl (by omega)
  have h2 := clean 2 (by omega) le_rfl
  rw [show aa 1=1 by rfl,one_mul,q1] at h1
  rw [show aa 2=4 by rfl,q2] at h2
  have a0 := cz.bit_le 0 (by decide)
  have a1 := cz.bit_le 1 (by decide)
  have b0 := h1.bit_le 0 (by decide)
  have b1 := h1.bit_le 1 (by decide)
  have c0 := h2.bit_le 0 (by decide)
  have c1 := h2.bit_le 1 (by decide)
  simp only [bit,pow_zero,pow_one,Int.ediv_one] at a0 a1 b0 b1 c0 c1
  omega

lemma two_trit_room (hd : 3 ≤ d) (hj : 2 ≤ J) (hn : 2 ≤ n) (hn' : n ≤ a)
    (ha : 2*d+1 ≤ a) (he : Layer a e)
    (cl : ∀ j ≤ J, CleanTo (height a+n) (actual a e j))
    (hx : lowBlock a e = 1+3^d) : 2*d+J+1 ≤ a := by
  have big : (27:ℤ) ≤ 3^d := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) hd
  have small : 8*(lowBlock a e)^2 < 9*(3:ℤ)^(2*d) := by
    rw [hx,pow_mul']
    nlinarith only [big]
  by_cases eq : a = 2*d+1
  · have ha' : a-1 = 2*d := by omega
    have up : (3:ℤ)^(a-1) ≤ (lowBlock a e)^2 := by
      rw [ha',pow_mul',hx]
      nlinarith only [big]
    obtain ⟨sq,rows⟩ := power_blocks_with_carry (by omega : 1 ≤ a) (at_low he) cl hn'
      (Z:=middle a e) rfl
    exfalso
    apply overflow_edge (by omega) (low_unit (by omega) he cl) (word_middle (by omega) he cl)
      up (by rwa [ha']) _ (fun j h => shorten (rows j (by omega)) hn)
    simpa only [show aa 1=1 by rfl,one_mul] using sq 1 (by omega)
  have olt : (lowBlock a e)^2 < (3:ℤ)^(a-1) := by
    have t := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) (by omega : 2*d+1 ≤ a-1)
    rw [pow_succ] at t
    have := pos3i (2*d)
    omega
  have h := (chain_iff_square (by omega) hj hn hn' he cl).mpr olt
  exact square_room (by omega : 1 ≤ a) (by omega : 1 ≤ J) (show (3:ℤ)^d ≤ lowBlock a e by omega) h.2.2

lemma second_size (_hd : 1 ≤ d) (hs : Second a e d) (bound : (lowBlock a e)^2 < (3:ℤ)^a) :
    2*d+1 ≤ a := by
  have h : 1+(3:ℤ)^d ≤ lowBlock a e :=
    (show 1+(3:ℤ)^d = lowBlock a e%3^(d+1) from Eq.symm hs).trans_le
      (by
        have hn : 0 ≤ lowBlock a e := Int.emod_nonneg _ (pos3i a).ne'
        have := mul_nonneg (pos3i (d+1)).le (Int.ediv_nonneg hn (pos3i (d+1)).le)
        rw [Int.emod_def]
        omega)
  have h' : (3:ℤ)^(2*d) < 3^a := by
    rw [pow_mul']
    exact lt_of_le_of_lt (pow_le_pow_left₀ (pos3i d).le (by omega) _) bound
  by_contra! h
  exact (not_le_of_gt h') (pow_le_pow_right₀ (by decide) (by omega))

def visibility (a J : ℕ) : ℕ := min a (max (2*J+4) ((a+J)/2+2))

theorem broad_necessary (ha : 17 ≤ a) (hj : 6 ≤ J)
    (hn : visibility a J ≤ n) (hn' : n ≤ a) (he : Layer a e)
    (cl : ∀ j ≤ J, CleanTo (height a+n) (actual a e j))
    (bound : (lowBlock a e)^2 < (3:ℤ)^a) (hd : 1 ≤ d) (hs : Second a e d) :
    J < d ∧ 2*d+J+1 ≤ a := by
  let K := min J ((a-5)/2)
  unfold visibility at hn
  have hK : 6 ≤ K := by dsimp [K]; omega
  have haK : 2*K+5 ≤ a := by dsimp [K]; omega
  have hnK : 2*K+4 ≤ n := by dsimp [K]; omega
  have cl' (j : ℕ) (h : j ≤ K) := cl j (le_trans h (min_le_left ..))
  have hs' := second_size hd hs bound
  have hk : K < d := by
    by_contra! h
    have t := (carry_barrier hK haK hnK he cl' hd h hs).2
    have hu := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) hd) (pos3i (a-1)).le
    rw [show (3:ℤ)^a = 3^(a-1)*3 by rw [←pow_succ,Nat.sub_add_cancel (by omega)]] at bound
    linarith only [hu,t,bound,pos3i (a-1)]
  have room : 2*d+K+1 ≤ a := by
    by_contra! h
    obtain ⟨u,hx,hu⟩ := second_split hs
    have w : Word a (lowBlock a e) := shorten (cl 0 (by omega)) (by unfold height; omega)
    have single := Carry.force_single_actual hK hk hs' (by omega) hx hu w bound
      (at_low he) (Z:=middle a e) rfl (by dsimp [K]; omega) hn' cl'
    have := two_trit_room (by omega) (by omega) (by omega) hn' hs' he cl' single
    omega
  dsimp [K] at *
  omega

theorem broad_spectrum (ha : 17 ≤ a) (hj : 6 ≤ J) (hd : 1 ≤ d)
    (hn : visibility a J ≤ n) (hn' : n ≤ a) (limit : ℕ) :
    (∃ e > limit, Layer a e ∧ (∀ j ≤ J, CleanTo (height a+n) (actual a e j)) ∧
      (lowBlock a e)^2 < (3:ℤ)^a ∧ Second a e d) ↔ J < d ∧ 2*d+J+1 ≤ a := by
  constructor
  · rintro ⟨e,_,he,cl,b,hs⟩
    exact broad_necessary ha hj hn hn' he cl b hd hs
  · intro h
    have hmin : min a (2*J+4) ≤ n := by unfold visibility at hn; omega
    obtain ⟨e,hl,he,cl,b,hs⟩ :=
      (square_spectrum (by omega : 2 ≤ a) hj hd hmin hn' limit).mpr h
    exact ⟨e,hl,he,cl,b.trans_le (pow_le_pow_right₀ (by decide) (by omega)),hs⟩

end Erdos406Runs.Intervals.Long.Gap
