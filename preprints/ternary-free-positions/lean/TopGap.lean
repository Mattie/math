module

public import HalfSpectrum

@[expose] public section

/-! The leading gap in a clean low block with its upper half blank. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap
open Erdos406Runs.Witness Erdos406Runs.Restart Erdos406Runs.FirstZeroLow Paired Paired.Balanced

variable {a J e n d : ℕ} {x Z z : ℤ}

/-- At the first overflow, carries 1 and either 4 or 5 are incompatible in two columns. -/
lemma overflow_leading (ha : 2 ≤ a) (hx : x%3=1) (hz : Word (a-1) Z)
    (lo : (3:ℤ)^(a-1) ≤ x^2) (hi : 8*x^2 < 11*(3:ℤ)^(a-1))
    (sq : CleanTo (a-1) (Z+x^2))
    (rows : ∀ j ≤ 2, CleanTo 2 (upperRow j x Z z+(Z+aa j*x^2)/3^(a-1))) : False := by
  let H := (3:ℤ)^(a-1)
  have hH : 0 < H := pos3i _
  have z0 : 0 ≤ Z := hz.nonneg
  have zh : 2*Z < H := hz.half
  change H ≤ x^2 at lo
  change 8*x^2 < 11*H at hi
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
  have q2 : (Z+4*x^2)/H = 4 ∨ (Z+4*x^2)/H = 5 := by
    have h1 : 4 ≤ (Z+4*x^2)/H := (Int.le_ediv_iff_mul_le hH).mpr (by omega)
    have h2 : (Z+4*x^2)/H < 6 := (Int.ediv_lt_iff_lt_mul hH).mpr (by omega)
    omega
  have h1 := clean 1 le_rfl (by omega)
  have h2 := clean 2 (by omega) le_rfl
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

lemma rounded_digit {z v : ℤ} {k : ℕ}
    (lo : -(3:ℤ)^k < 2*(z-3^k*v)) (hi : 2*(z-3^k*v) < (3:ℤ)^k) :
    sdigit z k = low v := by
  have ht := two k
  rw [sdigit,Carry.long_tail_div,
    show z+aa k = (z-3^k*v+aa k)+3^k*v by ring,
    Int.add_mul_ediv_left _ _ (pos3i k).ne',
    Int.ediv_eq_zero_of_lt (by omega : 0 ≤ z-3^k*v+aa k)
      (by omega : z-3^k*v+aa k < (3:ℤ)^k),zero_add]

/-- The row indexed by the gap rounds up by one in the leading square column. -/
lemma leading_round {R T D U A : ℤ} (hD : 0 < D) (hR : 9 ≤ R)
    (hT : T = R*D) (hA : 2*A+1=R) (hU : D ≤ U) (hU' : 2*U < 3*D) :
    -T^2 < 2*(A*(T+U)^2-T^2*(A+1)) ∧ 2*(A*(T+U)^2-T^2*(A+1)) < T^2 := by
  have t : 9*D ≤ T := by nlinarith only [hT,mul_le_mul_of_nonneg_right hR hD.le]
  have hT₀ : 0 < T := by omega
  have hU₀ : 0 < U := by omega
  have k : 2*R*U < 3*T := by
    linarith only [hT,mul_lt_mul_of_pos_left hU' (by omega : 0 < R)]
  have g : T-D ≤ (R-1)*U := by
    linarith only [hT,mul_le_mul_of_nonneg_left hU (by omega : 0 ≤ R-1)]
  have eq : 2*(A*(T+U)^2-T^2*(A+1)) =
      2*((R-1)*U-T)*T + (R-1)*U^2 := by
    linear_combination (2*T*U+U^2)*hA
  rw [eq]
  constructor
  · have h := mul_lt_mul_of_pos_right (show -T < 2*((R-1)*U-T) by omega) hT₀
    linarith only [h,mul_nonneg (by omega : 0 ≤ R-1) (sq_nonneg U)]
  · have h := mul_lt_mul_of_pos_right (show 2*R*U-2*T < T by omega) hT₀
    have l : (R-1)*U-2*T < 0 := by linarith only [k,hT₀,hU₀]
    linarith only [h,mul_neg_of_neg_of_pos l hU₀]

lemma leading_size {T U : ℤ} (hT : 0 < T) (hU : 0 < U) (h : 6*U ≤ T) :
    T^2 ≤ (T+U)^2 ∧ 8*(T+U)^2 < 11*T^2 := by
  have ht : 6*(T+U) ≤ 7*T := by omega
  have hm := pow_le_pow_left₀ (by omega : 0 ≤ 6*(T+U)) ht 2
  exact ⟨pow_le_pow_left₀ hT.le (by omega) _,by nlinarith only [hm,pow_pos hT 2]⟩

lemma top_forbidden {r t : ℕ} {x Z : ℤ} (hj : 2 ≤ J)
    (hz : Word (a-1) Z) (ht : 2*t < a-1)
    (p : sdigit (x^2) (2*t) = 1) (m : sdigit (aa r*x^2) (2*t) = -1)
    (sq : ∀ j ≤ J, CleanTo (a-1) (Z+aa j*x^2)) : J < r := by
  by_contra! bad
  have base := (tidy_clean ..).mpr (of_word hz (a-1))
  have h1 := sdigit_sub base ((tidy_clean ..).mpr (sq 1 (by omega))) ht
  have h2 := sdigit_sub base ((tidy_clean ..).mpr (sq r bad)) ht
  rw [add_sub_cancel_left,show aa 1 = 1 by rfl,one_mul,p] at h1
  rw [add_sub_cancel_left,m] at h2
  have b1 := (sq 1 (by omega)).bit_le (2*t) ht
  rw [show aa 1 = 1 by rfl,one_mul] at b1
  have b2 : 0 ≤ bit (Z+aa r*x^2) (2*t) := Int.emod_nonneg _ (by decide)
  omega

/-- If the two highest ones are not adjacent, they are more than J positions apart.
The lower part w is arbitrary. Two upper digits suffice. -/
theorem top_gap {s r : ℕ} {w : ℤ} (hj : 2 ≤ J) (hn : 2 ≤ n) (hn' : n ≤ a)
    (chain : HalfChain a J n e) (hr : 2 ≤ r)
    (hx : lowBlock a e = 3^(s+r)+3^s+w) (hw : 0 ≤ w) (hw' : 2*w < (3:ℤ)^s) :
    J < r ∧ 2*(s+r)+J+1 ≤ a := by
  obtain ⟨he,cl,b⟩ := half_chain_iff.mp chain
  let t := s+r
  let T := (3:ℤ)^t
  let U := (3:ℤ)^s+w
  have hT : 0 < T := pos3i _
  have hD := pos3i s
  have hr' : (9:ℤ) ≤ 3^r := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) hr
  have hmul : T = 3^r*3^s := by dsimp [T,t]; rw [pow_add,mul_comm]
  have hd : 9*(3:ℤ)^s ≤ T := hmul ▸ mul_le_mul_of_nonneg_right hr' hD.le
  have hu : (3:ℤ)^s ≤ U := by dsimp [U]; omega
  have hu' : 2*U < 3*(3:ℤ)^s := by dsimp [U]; omega
  have hx' : lowBlock a e = T+U := by rw [hx,add_assoc]
  have hs := leading_size hT (by omega : 0 < U) (by omega)
  have hT2 : (3:ℤ)^(2*t) = T^2 := pow_mul' _ _ _
  rw [←hx',←hT2] at hs
  have hb : 2*t < a := by
    by_contra! h
    exact (not_le_of_gt (hs.1.trans_lt b)) (pow_le_pow_right₀ (by decide) h)
  obtain ⟨sq,rows⟩ := power_blocks_with_carry (by omega : 1 ≤ a) (at_low he) cl hn'
    (Z:=middle a e) rfl
  have hz := word_middle (by omega) he cl
  have ht : 2*t < a-1 := by
    by_contra! h
    rw [show 2*t=a-1 by omega] at hs
    apply overflow_leading (by omega) (low_unit (by omega) he cl) hz hs.1 hs.2 _
      (fun j j' => shorten (rows j (by omega)) hn)
    simpa only [show aa 1=1 by rfl,one_mul] using sq 1 (by omega)
  have olt : (lowBlock a e)^2 < (3:ℤ)^(a-1) := by
    have h := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) (show 2*t+1 ≤ a-1 by omega)
    rw [pow_succ] at h
    have := pos3i (2*t)
    omega
  have h := (chain_iff_square (by omega) hj hn hn' he cl).mpr olt
  refine ⟨?_,square_room (by omega : 1 ≤ a) (by omega : 1 ≤ J)
    (show T ≤ lowBlock a e by omega) h.2.2⟩
  apply top_forbidden hj hz ht _ _ sq
  · have := pos3i (2*t)
    exact (rounded_digit (z:=(lowBlock a e)^2) (v:=1) (k:=2*t)
      (by omega) (by omega)).trans (by decide)
  · have hm := leading_round hD hr' hmul (two r) hu hu'
    rw [←hx',←hT2] at hm
    rw [rounded_digit hm.1 hm.2,Carry.long_low_congr ((Carry.long_aa_unit (by omega :
      0 < r)).add_right 1)]
    decide

lemma third_exclusion {u : ℤ} {r : ℕ} (hj : 6 ≤ J) (hd : J < d)
    (ha : 2*d+J+1 ≤ a) (hr : 0 < r) (hrj : 2*r+1 ≤ J)
    (hx : x = 1+3^d*u) (hu : u%3 = 1) (hsize : x^2 < (3:ℤ)^a)
    (hprefix : u ≡ 1+3^r [ZMOD (3:ℤ)^(r+1)])
    (end_case : 2*r+1 = J → u = 1+3^r)
    (hp : AtPower a e x) (hZ : Z = actual a e 0 / 3^a % 3^(a-1))
    (hn : d+J+2 ≤ n) (hn' : n ≤ a)
    (clean : ∀ j ≤ J, CleanTo (height a+n) (actual a e j)) : False := by
  obtain ⟨z,sq,rows⟩ := Carry.select (by omega) hp clean (by omega) (by omega) hn' hZ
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
  let Q := (Z+x^2)/(3:ℤ)^(a-1)
  have lo : 0 ≤ Q := hq₀
  have hi : Q ≤ 2*3^J := by dsimp [Q]; omega
  obtain ⟨Y,D,hY₀,hYhalf,⟨C,hY⟩,hZ⟩ := Carry.long_square_prefix hd.le (by omega) hx hu sq
  rw [hY] at hY₀ hYhalf hZ
  have hP₀ : 0 ≤ Q+6*((3:ℤ)^J*C) := by linarith only [lo,hY₀]
  have hP : Q+6*((3:ℤ)^J*C)+3^J ≤ (3:ℤ)^(d+1) := by
    rw [pow_succ']
    linarith only [hi,hYhalf]
  exact Carry.no_second_trit hd hr hrj (by omega) hP₀ hP hx hZ hu hprefix end_case rows

lemma second_of_split {u : ℤ}
    (hx : lowBlock a e = 1+3^d*u) (hu : u%3 = 1) : Second a e d := by
  have eq : lowBlock a e ≡ 1+3^d [ZMOD (3:ℤ)^(d+1)] := by
    rw [hx,pow_succ]
    simpa only [mul_one] using ((show u ≡ 1 [ZMOD (3:ℤ)] from hu).mul_left'
      (c:=(3:ℤ)^d)).add_left 1
  rw [Second,show lowBlock a e%3^(d+1)=(1+3^d)%3^(d+1) from eq,
    Int.emod_eq_of_lt (by positivity) (by rw [pow_succ]; have := pos3i d; omega)]

/-- Beyond the exceptional layer, the third one cannot closely follow the second.
No condition is imposed on later digits. -/
theorem third_gap {u : ℤ} {r : ℕ} (ha : 1 ≤ a) (h5 : a ≠ 5) (hj : 6 ≤ J)
    (hn : visibility a J ≤ n) (hn' : n ≤ a) (chain : HalfChain a J n e)
    (hd : 1 ≤ d) (hr : 1 ≤ r) (hx : lowBlock a e = 1+3^d*u) (hu : u%3 = 1)
    (hprefix : u ≡ 1+3^r [ZMOD (3:ℤ)^(r+1)]) :
    J < d ∧ 2*d+J+1 ≤ a ∧ J ≤ 2*r+1 := by
  have h := (half_necessary ha hj hd hn hn' chain (second_of_split hx hu)).resolve_left
    (fun h => h5 h.1)
  refine ⟨h.1,h.2,?_⟩
  by_contra! hbad
  obtain ⟨he,cl,hsize⟩ := half_chain_iff.mp chain
  exact third_exclusion hj h.1 h.2 hr hbad.le hx hu hsize hprefix (by omega)
    (at_low he) (Z:=middle a e) rfl (by unfold visibility at hn; omega) hn' cl

/-- For a block of weight three both gaps exceed the row index, except at layer five. -/
theorem three_ones {r : ℕ} (ha : 1 ≤ a) (hj : 6 ≤ J)
    (hn : visibility a J ≤ n) (hn' : n ≤ a) (chain : HalfChain a J n e)
    (hd : 1 ≤ d) (hr : 1 ≤ r) (hx : lowBlock a e = 1+3^d+3^(d+r)) :
    (a=5 ∧ d=1 ∧ r=1) ∨ (J < d ∧ J < r ∧ 2*(d+r)+J+1 ≤ a ∧ 5*J+5 ≤ a) := by
  have d3 : (3:ℤ) ≤ 3^d := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) hd
  by_cases h5 : a=5
  · left
    have b := (half_chain_iff.mp chain).2.2
    have lt : (3:ℤ)^(2*(d+r)) < 3^a := by
      rw [pow_mul']
      exact lt_of_le_of_lt (pow_le_pow_left₀ (pos3i _).le (by omega) _) b
    have rlt : 2*(d+r) < a := by
      by_contra! bad
      exact (not_le_of_gt lt) (pow_le_pow_right₀ (by decide) bad)
    omega
  right
  have hs : lowBlock a e = 1+3^d*(1+3^r) := by rw [hx,pow_add]; ring
  have hu : (1+(3:ℤ)^r)%3=1 := by
    rw [show (3:ℤ)^r = 3*3^(r-1) by rw [← pow_succ',Nat.sub_add_cancel hr]]
    omega
  have t := third_gap ha h5 hj hn hn' chain hd hr hs hu (Int.ModEq.refl _)
  have top : lowBlock a e = 3^(d+r)+3^d+1 := by omega
  have g := top_gap (by omega : 2 ≤ J) (by unfold visibility at hn; omega) hn' chain
    (by omega : 2 ≤ r) top (by decide) (by omega)
  omega

end Erdos406Runs.Intervals.Long.Gap
