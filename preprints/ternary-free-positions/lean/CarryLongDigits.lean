module

public import CarryLongSquare

@[expose] public section

/-! The retained free square prefix only changes the cubic base and a
common offset at the last early column. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap.Carry
open Erdos406Runs.Witness Paired Paired.Balanced
open Erdos406Runs.FirstZeroLow (B)

private lemma add_high (s v : ℤ) {n k : ℕ} (hk : n ≤ k) :
    s+3^k*v ≡ s [ZMOD (3:ℤ)^n] :=
  Int.ModEq.of_dvd (pow_dvd_pow _ hk) (Int.add_mul_emod_self_left ..)

lemma long_low_congr {x y : ℤ} (h : x ≡ y [ZMOD (3:ℤ)]) : low x = low y := by
  unfold low
  rw [show (x+1)%3 = (y+1)%3 from h.add_right 1]

lemma long_aa_unit {j : ℕ} (hj : 0 < j) : aa j ≡ 1 [ZMOD (3:ℤ)] := by
  have h := two j
  rw [show (3:ℤ)^j = 3*3^(j-1) by rw [← pow_succ',Nat.sub_add_cancel hj]] at h
  change aa j%3 = 1%3
  omega

lemma long_tail_div (z : ℤ) (n : ℕ) : tail z n = (z+aa n)/3^n := by
  induction n with
  | zero => simp [tail,show aa 0 = 0 by rfl]
  | succ n ih =>
    rw [tail_succ,ih,next,nextA,pow_succ]
    have hadd := Int.add_mul_ediv_left (z+aa n) 1 (pos3i n).ne'
    rw [mul_one,add_assoc] at hadd
    rw [← hadd,Int.ediv_ediv_of_nonneg (pos3i n).le]

lemma long_digit_at_top {t : ℕ} {s v : ℤ} (hs₀ : 0 ≤ s) (hs : 2*s < (3:ℤ)^t) :
    sdigit (s+3^t*v) t = low v := by
  rw [sdigit,long_tail_div,show s+3^t*v+aa t = s+aa t+3^t*v by ring,
    Int.add_mul_ediv_left _ _ (pos3i t).ne']
  have ha := two t
  have hp := pos3i t
  rw [Int.ediv_eq_zero_of_lt (by omega : 0 ≤ s+aa t) (by omega : s+aa t < (3:ℤ)^t),
    zero_add]

private lemma long_base_bound {d J j : ℕ} {P : ℤ}
    (hjJ : j ≤ J) (hp₀ : 0 ≤ P) (hp : P+3^J ≤ (3:ℤ)^(d+1)) :
    0 ≤ base P j ∧ 2*base P j < (3:ℤ)^(d+j+1) := by
  have aw := ones_word (two j)
  have bw := GapExample.word_B j
  refine ⟨add_nonneg bw.nonneg (mul_nonneg aw.nonneg hp₀),?_⟩
  have hb := bw.half.trans_le (pow_le_pow_right₀ (a := (3:ℤ)) (by decide) (by omega : 2*j ≤ j+J))
  have hA := mul_le_mul_of_nonneg_right aw.half.le hp₀
  have hh := mul_le_mul_of_nonneg_left hp (pos3i j).le
  rw [show d+j+1=j+(d+1) by omega,pow_add]
  rw [pow_add] at hb
  unfold base
  linarith only [hb,hA,hh]

private lemma long_expansion {d J n j : ℕ} {Q x Z u C D : ℤ}
    (hd : 1 ≤ d) (hn : n ≤ 2*d+1) (hx : x = 1+3^d*u)
    (hZ : Z = 3^J*C+(x-1)+3^(d+J)*D) :
    row Q j x Z 0 ≡
      base (Q+6*(3^J*C)) j + 3^(d+j+1)*aa j*u +
        3^(d+J+1)*(aa j*(2*(D+C*u))) [ZMOD (3:ℤ)^n] := by
  let P := Q+6*(3^J*C)
  have hmod := cubic_expansion_mod (j:=j) (n:=n) (by omega : n ≤ 3*d) hx
    (show x-1 = (x-1)+3^(2*d)*0 by ring)
  simp only [mul_zero, add_zero] at hmod
  rw [mul_assoc ((3:ℤ)^(2*d+1)) (aa j) (3^j*u^2)] at hmod
  have he : row P j x (x-1) 0 ≡ base P j+3^(d+j+1)*aa j*u [ZMOD (3:ℤ)^n] := by
    have hm := (hmod.trans (add_high _ _ hn)).add_right (aa j*P)
    unfold row upperRow base
    convert hm using 1 <;> ring
  have hdiff : row Q j x Z 0 = row P j x (x-1) 0 +
      3^(d+J+1)*(aa j*(2*(D+C*u))) + 3^(d+d+J+1)*(6/3*aa j*u*D) := by
    simp only [row,upperRow,hZ,P,pow_add,pow_one]
    rw [hx]
    norm_num
    ring
  rw [hdiff]
  exact (add_high _ _ (by omega : n ≤ d+d+J+1)).trans (he.add_right _)

lemma long_digit {d J t j : ℕ} {Q x Z u C D : ℤ}
    (hd : 1 ≤ d) (ht : t+1 ≤ 2*d+1) (htJ : t ≤ d+J+1) (hj : 0 < j)
    (hx : x = 1+3^d*u) (hZ : Z = 3^J*C+(x-1)+3^(d+J)*D) :
    sdigit (row Q j x Z 0) t =
      sdigit (base (Q+6*(3^J*C)) j+3^(d+j+1)*aa j*u +
        3^t*(if t = d+J+1 then 2*(D+C*u) else 0)) t := by
  have h := long_expansion (j:=j) (Q:=Q) hd ht hx hZ
  let s := base (Q+6*(3^J*C)) j+3^(d+j+1)*aa j*u
  apply sdigit_equiv _ (by omega : t < t+1)
  apply h.trans
  change s+3^(d+J+1)*(aa j*(2*(D+C*u))) ≡
    s+3^t*(if t=d+J+1 then 2*(D+C*u) else 0) [ZMOD (3:ℤ)^(t+1)]
  by_cases e : t = d+J+1
  · rw [ite_eq_left e,← e,pow_succ]
    have hh := (long_aa_unit hj).mul_right (2*(D+C*u))
    simpa only [one_mul] using (hh.mul_left' (c:=(3:ℤ)^t)).add_left s
  · rw [ite_eq_right e,mul_zero,add_zero]
    exact add_high _ _ (by omega)

theorem no_second_trit_of_small_bases {d J r n : ℕ} {Q x Z u C D z : ℤ}
    (hJ : J < d) (hr : 0 < r) (hrJ : 2*r+1 ≤ J) (htn : d+2*r+2 < n)
    (hbase : ∀ j ≤ 2*r+1, let P := Q+6*(3^J*C)
      0 ≤ base P j ∧ 2*base P j < (3:ℤ)^(d+j+1))
    (hx : x = 1+3^d*u) (hZ : Z = 3^J*C+(x-1)+3^(d+J)*D)
    (hu : u%3 = 1) (huv : u ≡ 1+3^r [ZMOD (3:ℤ)^(r+1)])
    (end_case : 2*r+1 = J → u = 1+3^r)
    (rows : ∀ j ≤ J, CleanTo n (row Q j x Z z)) : False := by
  let t := d+2*r+2
  let s := d+r+2
  let P := Q+6*(3^J*C)
  let v := if t = d+J+1 then 2*(D+C*u) else 0
  have ht : t+1 ≤ 2*d+1 := by dsimp only [t]; omega
  have htJ : t ≤ d+J+1 := by dsimp only [t]; omega
  have hlocal (j : ℕ) (hj : 0 < j) :
      sdigit (row Q j x Z 0) t = sdigit (base P j+3^(d+j+1)*aa j*u+3^t*v) t :=
    long_digit (by omega) ht htJ hj hx hZ
  have hb (j : ℕ) (hj : j ≤ 2*r+1) : 0 ≤ base P j ∧ 2*base P j < (3:ℤ)^(d+j+1) :=
    hbase j hj
  have hA : sdigit (row Q (r+1) x Z 0) t = low (2+v) := by
    rw [hlocal _ (by omega),show d+(r+1)+1 = s by dsimp only [s]; omega]
    have hm : base P (r+1)+3^s*aa (r+1)*u+3^t*v ≡
        base P (r+1)+3^s*aa (r+1)*(1+3^r)+3^t*v [ZMOD (3:ℤ)^(t+1)] := by
      rw [show t+1 = s+(r+1) by dsimp only [t,s]; omega,pow_add, mul_assoc, mul_assoc]
      exact ((((huv.mul_left (aa (r+1))).mul_left').add_left _).add_right _)
    rw [sdigit_equiv hm (by omega : t < t+1)]
    have eq : base P (r+1)+3^s*aa (r+1)*(1+3^r)+3^t*v =
        (base P (r+1)+3^s*aa r)+3^t*(1+aa (r+1)+v) := by
      rw [show t = s+r by dsimp only [t,s]; omega,pow_add,nextA]
      ring
    rw [eq,long_digit_at_top]
    · exact long_low_congr ((long_aa_unit (by omega : 0 < r+1)).add_left 1 |>.add_right v)
    · exact add_nonneg (hb (r+1) (by omega)).1
        (mul_nonneg (pos3i s).le (by unfold aa; positivity))
    · have hs : 2*base P (r+1) < 3^s := (hb (r+1) (by omega)).2
      have ht' : (3:ℤ)^t = 3^s*3^r := by
        rw [show t = s+r by dsimp only [t,s]; omega,pow_add]
      rw [ht',← two r]
      nlinarith only [hs]
  have hB : sdigit (row Q (2*r+1) x Z 0) t = low (1+v) := by
    rw [hlocal _ (by omega),show d+(2*r+1)+1=t by dsimp only [t]; omega,
      mul_assoc,add_assoc,← mul_add,long_digit_at_top]
    · exact long_low_congr (((long_aa_unit (by omega : 0 < 2*r+1)).mul
        (show u ≡ 1 [ZMOD (3:ℤ)] from hu)).add_right v)
    · exact (hb (2*r+1) (by omega)).1
    · exact (hb (2*r+1) (by omega)).2
  have cz : CleanTo n z := by
    simpa only [row,upperRow,show aa 0 = 0 by rfl,show (B 0:ℤ) = 0 by rfl,
      mul_zero,zero_mul,add_zero] using rows 0 (Nat.zero_le J)
  have read (j : ℕ) (hj : j ≤ J) :
      sdigit (row Q j x Z 0) t = bit (row Q j x Z z) t - bit z t := by
    have h := sdigit_sub ((tidy_clean ..).mpr cz) ((tidy_clean ..).mpr (rows j hj)) htn
    rw [show row Q j x Z z-z = row Q j x Z 0 by unfold row upperRow; ring] at h
    exact h
  have opposite (i j : ℕ) (hi : i ≤ J) (hj : j ≤ J)
      (hneg : sdigit (row Q i x Z 0) t = -1) (hpos : sdigit (row Q j x Z 0) t = 1) : False := by
    rw [read i hi] at hneg
    rw [read j hj] at hpos
    have hip : 0 ≤ bit (row Q i x Z z) t := Int.emod_nonneg _ (by decide)
    have hjp := (rows j hj).bit_le t htn
    omega
  by_cases hlast : t = d+J+1
  · have hu₁ : u = 1+3^r := end_case (by dsimp only [t] at hlast; omega)
    have hC : sdigit (row Q 1 x Z 0) t = low v := by
      rw [hlocal _ (by omega),show aa 1 = 1 by decide, mul_one,long_digit_at_top]
      · exact add_nonneg (hb 1 (by omega)).1 (mul_nonneg (pos3i _).le (by rw [hu₁]; positivity))
      · have hbound := (hb 1 (by omega)).2
        have hR : (3:ℤ) ≤ 3^r := by
          simpa only [pow_one] using pow_le_pow_right₀ (a := (3:ℤ)) (by decide) (show 1 ≤ r by omega)
        have hsmall : 1+2*u ≤ ((3:ℤ)^r)^2 := by rw [hu₁]; nlinarith only [hR]
        have hmul := mul_le_mul_of_nonneg_left hsmall (pos3i (d+2)).le
        rw [show d+1+1 = d+2 by omega] at hbound ⊢
        have ht' : (3:ℤ)^t = 3^(d+2)*((3:ℤ)^r)^2 := by
          rw [show t = d+2+2*r by dsimp only [t]; omega,pow_add (3:ℤ) (d+2) (2*r),pow_mul']
        rw [ht']
        nlinarith only [hbound,hmul]
    have hv (w : ℤ) : low (w+v) = low (w+v%3) :=
      long_low_congr ((show v ≡ v%3 [ZMOD (3:ℤ)] from (Int.emod_emod ..).symm).add_left w)
    rw [hv] at hA hB
    have hv₀ : low v = low (v%3) := by simpa only [zero_add] using hv 0
    rw [hv₀] at hC
    have hs : v%3 = 0 ∨ v%3 = 1 ∨ v%3 = 2 := by omega
    rcases hs with hs|hs|hs
    · rw [hs] at hA hB
      exact opposite (r+1) (2*r+1) (by omega) (by omega) hA hB
    · rw [hs] at hB hC
      exact opposite (2*r+1) 1 (by omega) (by omega) hB hC
    · rw [hs] at hC hA
      exact opposite 1 (r+1) (by omega) (by omega) hC hA
  · have hv : v = 0 := by simp [v,hlast]
    rw [hv] at hA hB
    exact opposite (r+1) (2*r+1) (by omega) (by omega) hA hB

theorem no_second_trit {d J r n : ℕ} {Q x Z u C D z : ℤ}
    (hJ : J < d) (hr : 0 < r) (hrJ : 2*r+1 ≤ J) (htn : d+2*r+2 < n)
    (hP₀ : 0 ≤ Q+6*(3^J*C)) (hP : Q+6*(3^J*C)+3^J ≤ (3:ℤ)^(d+1))
    (hx : x = 1+3^d*u) (hZ : Z = 3^J*C+(x-1)+3^(d+J)*D)
    (hu : u%3 = 1) (huv : u ≡ 1+3^r [ZMOD (3:ℤ)^(r+1)])
    (end_case : 2*r+1 = J → u = 1+3^r)
    (rows : ∀ j ≤ J, CleanTo n (row Q j x Z z)) : False :=
  no_second_trit_of_small_bases hJ hr hrJ htn
    (fun j hj => long_base_bound (by omega) hP₀ hP) hx hZ hu huv end_case rows

end Erdos406Runs.Intervals.Long.Gap.Carry
