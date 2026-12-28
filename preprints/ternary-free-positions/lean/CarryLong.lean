module

public import CarryLongDigits

@[expose] public section

/-! When the gap exceeds the chain length, the low block has exactly two
ones in the range where the square bound leaves fewer than J spare digits. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap.Carry
open Erdos406Runs.Witness Erdos406Runs.Restart

/-- This carry bound holds in particular for the first carry of the
actual power rows when `x² < 3^a`. -/
theorem force_single {d a J n : ℕ} {x Z u z Q : ℤ}
    (_hj : 6 ≤ J) (hd : J < d) (ha : 2*d+1 ≤ a) (ha' : a ≤ 2*d+J)
    (hx : x = 1+3^d*u) (hu : u%3 = 1) (hw : Word a x) (hsize : x^2 < (3:ℤ)^a)
    (lo : 0 ≤ Q) (hi : Q ≤ 2*3^J)
    (sq : ∀ j ≤ J, CleanTo (a-1) (Z+aa j*x^2))
    (hn : (a+J)/2+2 ≤ n)
    (rows : ∀ j ≤ J, CleanTo n (row Q j x Z z)) : x = 1+3^d := by
  obtain ⟨Y,D,hY₀,hYhalf,⟨C,hY⟩,hZ⟩ := long_square_prefix hd.le (by omega) hx hu sq
  rw [hY] at hY₀ hYhalf hZ
  have hP₀ : 0 ≤ Q+6*((3:ℤ)^J*C) := by linarith only [lo,hY₀]
  have hP : Q+6*((3:ℤ)^J*C)+3^J ≤ (3:ℤ)^(d+1) := by
    rw [pow_succ']
    linarith only [hi,hYhalf]
  have hposPow : 1 < (3:ℤ)^d := one_lt_pow₀ (by decide) (by omega)
  have hu₀ : 0 ≤ u := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_left (show u ≤ -1 by omega) (pos3i d).le
    linarith only [hw.nonneg,hx,hm,hposPow]
  have hu₁ : 1 ≤ u := by omega
  have hUsq : u^2 < (3:ℤ)^J := by
    have h₁ : 0 ≤ (3:ℤ)^d*u := mul_nonneg (pos3i d).le hu₀
    have h₂ : (3:ℤ)^d*u ≤ x := by linarith only [hx]
    have hm : ((3:ℤ)^d)^2*u^2 < ((3:ℤ)^d)^2*3^J := by
      rw [← mul_pow]
      calc
        _ ≤ x^2 := pow_le_pow_left₀ h₁ h₂ 2
        _ < (3:ℤ)^a := hsize
        _ ≤ (3:ℤ)^(2*d+J) := pow_le_pow_right₀ (by decide) ha'
        _ = _ := by rw [pow_add,pow_mul']
    by_contra! hn
    exact (not_le_of_gt hm) (mul_le_mul_of_nonneg_left hn (sq_nonneg _))
  let K := (J+1)/2
  have hU : u < (3:ℤ)^K := by
    by_contra! hn
    have hm := pow_le_pow_left₀ (pos3i K).le hn 2
    rw [← pow_mul'] at hm
    exact (not_le_of_gt hUsq) ((pow_le_pow_right₀ (by decide : (1:ℤ)≤3)
      (by dsimp only [K]; omega : J ≤ 2*K)).trans hm)
  have hcu : CleanTo (a-d) u := by
    have h := cut (i:=d) (l:=a-d) (of_word hw a) (by omega)
    rwa [hx,Int.add_mul_ediv_left _ _ (pos3i d).ne',
      Int.ediv_eq_zero_of_lt (by decide) hposPow,zero_add] at h
  rcases split_power (u-1) K with ⟨v,hv⟩ | ⟨r,hr,v,hv,hunit⟩
  · have hv0 : v = 0 := by
      by_contra h
      rcases lt_or_gt_of_ne h with hneg|hpos
      · have hn := mul_lt_mul_of_pos_left hneg (pos3i K)
        linarith only [hn,hv,hu₁]
      · have hn := mul_le_mul_of_nonneg_left (show 1 ≤ v by omega) (pos3i K).le
        linarith only [hn,hv,hU]
    have he : u = 1 := by rw [hv0,mul_zero] at hv; omega
    rw [hx,he,mul_one]
  · exfalso
    have hr₀ : 0 < r := by
      by_contra! h
      rw [show r=0 by omega,pow_zero,one_mul] at hv
      omega
    have hrJ : 2*r+1 ≤ J := by dsimp only [K] at hr; omega
    have hh : u = 1+3^r*v := by omega
    have hread : bit u r = v%3 := by
      have hp := one_lt_pow₀ (by decide : (1:ℤ)<3) hr₀.ne'
      rw [hh,bit,Int.add_mul_ediv_left _ _ (pos3i r).ne',
        Int.ediv_eq_zero_of_lt (by decide) hp,zero_add]
    have hb := hcu.bit_le r (by omega)
    rw [hread] at hb
    have hvmod : v%3 = 1 := by omega
    have hprefix : u ≡ 1+3^r [ZMOD (3:ℤ)^(r+1)] := by
      have he := ((show v ≡ 1 [ZMOD (3:ℤ)] from hvmod).mul_left' (c:=(3:ℤ)^r)).add_left 1
      simpa only [hh,pow_succ,mul_one] using he
    have he (hcritical : 2*r+1 = J) : u = 1+3^r := by
      have hk : K = r+1 := by dsimp only [K]; omega
      rw [hk,pow_succ] at hU
      have hvlt : v < 3 := by
        by_contra! h
        have hm := mul_le_mul_of_nonneg_left h (pos3i r).le
        linarith only [hU,hm,hh]
      have hvpos : 0 ≤ v := by
        by_contra! h
        have hm := mul_lt_mul_of_pos_left h (pos3i r)
        linarith only [hm,hh,hu₁]
      have hv1 : v = 1 := by omega
      rw [hh,hv1,mul_one]
    have hrA : 2*r+1 ≤ a-2*d := by
      have hvpos : 0 < v := by
        by_contra! h
        have hm := mul_neg_of_pos_of_neg (pos3i r) (show v < 0 by omega)
        omega
      have hlo : (3:ℤ)^r ≤ u := by
        have hm := mul_le_mul_of_nonneg_left (show 1 ≤ v by omega) (pos3i r).le
        linarith only [hm,hh]
      have low : (3:ℤ)^(d+r) ≤ x := by
        rw [pow_add]
        linarith only [hx,mul_le_mul_of_nonneg_left hlo (pos3i d).le]
      have less := lt_of_le_of_lt (pow_le_pow_left₀ (pos3i _).le low 2) hsize
      rw [←pow_mul] at less
      by_contra! h
      exact (not_le_of_gt less) (pow_le_pow_right₀ (by decide) (by omega))
    exact no_second_trit hd hr₀ hrJ (by omega) hP₀ hP hx hZ hu hprefix he rows

/-- For genuine powers the outgoing first carry is at most three under
the low-square bound. This yields the single-gap obstruction. -/
theorem force_single_actual {d a J e n : ℕ} {x Z u : ℤ}
    (hj : 6 ≤ J) (hd : J < d) (ha : 2*d+1 ≤ a) (ha' : a ≤ 2*d+J)
    (hx : x = 1+3^d*u) (hu : u%3 = 1) (hw : Word a x) (hsize : x^2 < (3:ℤ)^a)
    (hp : AtPower a e x) (hZ : Z = actual a e 0 / 3^a % 3^(a-1))
    (hn : (a+J)/2+2 ≤ n) (hn' : n ≤ a)
    (clean : ∀ j ≤ J, CleanTo (height a+n) (actual a e j)) : x = 1+3^d := by
  obtain ⟨z,sq,rows⟩ := select (by omega) hp clean (by omega) (by omega) hn' hZ
  have hZ₀ : 0 ≤ Z := by rw [hZ]; exact Int.emod_nonneg _ (pos3i (a-1)).ne'
  have hZlt : Z < (3:ℤ)^(a-1) := by rw [hZ]; exact Int.emod_lt_of_pos _ (pos3i (a-1))
  have hq₀ : 0 ≤ (Z+x^2)/(3:ℤ)^(a-1) :=
    Int.ediv_nonneg (add_nonneg hZ₀ (sq_nonneg _)) (pos3i (a-1)).le
  have hq : (Z+x^2)/(3:ℤ)^(a-1) < 4 := by
    rw [Int.ediv_lt_iff_lt_mul (pos3i (a-1))]
    rw [show (3:ℤ)^a = (3:ℤ)^(a-1)*3 by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ a)]] at hsize
    linarith only [hsize,hZlt]
  have hjpow : (3:ℤ) ≤ 3^J := by
    simpa only [pow_one] using pow_le_pow_right₀ (a := (3:ℤ)) (by decide) (show 1 ≤ J by omega)
  exact force_single hj hd ha ha' hx hu hw hsize hq₀ (by omega) sq hn rows

end Erdos406Runs.Intervals.Long.Gap.Carry
