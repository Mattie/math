module

public import GapSmall
public import GapLate
public import GapBridge
public import GapExample
public import PowerGap

@[expose] public section

/-! The possible positions of the second nonzero trit of a small low block. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap
open Erdos406Runs.Witness Erdos406Runs.Restart GapExample

variable {a J n e d : ℕ} {x Z u : ℤ}

def lowBlock (a e : ℕ) : ℤ := actual a e 0 % 3^a

/-- Clean normalized powers with the square term small enough to fit in the middle block. -/
def Chain (a J n e : ℕ) : Prop :=
  Layer a e ∧ (∀ j ≤ J, CleanTo (height a+n) (actual a e j)) ∧
    ((3:ℤ)^J-1)*(lowBlock a e)^2 ≤ 3^(a-1)

/-- In a clean low block this is the position of the first one above its unit digit. -/
def Second (a e d : ℕ) : Prop :=
  lowBlock a e % 3^(d+1) = 1+3^d

theorem chain_iff_no_carry (ha : 1 ≤ a) (hn : n ≤ a) (he : Layer a e)
    (cl : ∀ j ≤ J, CleanTo (height a+n) (actual a e j)) :
    Chain a J n e ↔ ∀ j ≤ J,
      actual a e 0 / 3^a % 3^(a-1) + aa j * (lowBlock a e)^2 < 3^(a-1) := by
  let Z := actual a e 0 / 3^a % 3^(a-1)
  have hp : AtPower a e (lowBlock a e) :=
    ⟨Nat.pos_of_ne_zero (fun h => he.2 (h.symm ▸ dvd_zero _)),he,rfl⟩
  have hs := (power_blocks_with_carry ha hp cl hn (Z:=Z) rfl).1
  have h0 : 0 ≤ Z := Int.emod_nonneg _ (pos3i (a-1)).ne'
  have hlt : Z < 3^(a-1) := Int.emod_lt_of_pos _ (pos3i (a-1))
  have hZ : Word (a-1) Z := by
    have z : CleanTo (a-1) Z := by simpa only [show aa 0=0 by rfl,zero_mul,add_zero] using hs 0 (by omega)
    unfold CleanTo at z
    rwa [Int.emod_eq_of_lt h0 hlt] at z
  have hJ : (3:ℤ)^J-1=2*aa J := by have := two J; omega
  constructor
  · rintro ⟨_,_,bound⟩ j hj
    rw [hJ] at bound
    have hj' : 2*aa j*(lowBlock a e)^2 ≤ 2*aa J*(lowBlock a e)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) hj
      have := two j
      omega
    change Z+aa j*(lowBlock a e)^2 < _
    linarith only [hZ.half,hj',bound]
  · intro nc
    have z := hs J le_rfl
    have hA : 0 ≤ aa J := by unfold aa; positivity
    unfold CleanTo at z
    rw [Int.emod_eq_of_lt (add_nonneg h0 (mul_nonneg hA (sq_nonneg _))) (nc J le_rfl)] at z
    refine ⟨he,cl,?_⟩
    rw [hJ]
    linarith only [z.half,h0]

/-- The square term by itself gives room for the exact number of digits
consumed by the obstruction. -/
lemma square_room (ha : 1 ≤ a) (hj : 1 ≤ J) (hx : (3:ℤ)^d ≤ x)
    (bound : ((3:ℤ)^J-1)*x^2 ≤ 3^(a-1)) : 2*d+J+1 ≤ a := by
  have ht : (3:ℤ)^(J-1) < 3^J-1 := by
    have eq : (3:ℤ)^J = 3^(J-1)*3 := by rw [←pow_succ,Nat.sub_add_cancel hj]
    have := pos3i (J-1)
    omega
  have lo : (3:ℤ)^(J-1+2*d) < 3^(a-1) := by
    rw [pow_add,mul_comm 2 d,pow_mul]
    apply lt_of_lt_of_le _ bound
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos ht (pow_le_pow_left₀ (pos3i d).le hx 2)
      (by positivity) (pow_pos ((pos3i d).trans_le hx) 2)
  have e : J-1+2*d < a-1 := by
    by_contra! hn
    exact (not_le_of_gt lo) (pow_le_pow_right₀ (by decide) hn)
  omega

lemma exclude_gap (ha : 1 ≤ a) (hj : 6 ≤ J) (hn : min a (2*J+4) ≤ n)
    (hn' : n ≤ a) (h : Chain a J n e) (hd : 1 ≤ d)
    (hx : lowBlock a e=1+3^d*u) (hu : u%3=1) :
    J < d ∧ 2*d+J+1 ≤ a := by
  have hpos : 0 ≤ lowBlock a e := Int.emod_nonneg _ (pos3i a).ne'
  have hpow : 1 < (3:ℤ)^d := one_lt_pow₀ (by decide) (by omega)
  have hu' : 1 ≤ u := by
    by_contra! hneg
    have := mul_le_mul_of_nonneg_left (show u ≤ -1 by omega) (pos3i d).le
    linarith only [this,hpos,hx,hpow]
  have hx' : (3:ℤ)^d ≤ lowBlock a e := by
    have := mul_le_mul_of_nonneg_left hu' (pos3i d).le
    linarith only [this,hx]
  have room := square_room ha (by omega : 1 ≤ J) hx' h.2.2
  refine ⟨?_,room⟩
  by_contra! hdj
  have hp : AtPower a e (lowBlock a e) :=
    ⟨Nat.pos_of_ne_zero (fun he => h.1.2 (he.symm ▸ dvd_zero _)),h.1,rfl⟩
  obtain ⟨z,sq,rows⟩ := power_blocks_no_carry ha hp h.2.1 hn' rfl
    ((chain_iff_no_carry ha hn' h.1 h.2.1).mp h)
  have cx : Word a (lowBlock a e) := shorten (h.2.1 0 (by omega)) (by unfold height; omega)
  by_cases hs : d ≤ 7
  · exact small_local (n:=min (a-1) n) hd hs hj hdj (by omega) hx hu (of_word cx _)
      (fun j hj => shorten (sq j hj) (by omega))
      (fun j hj => shorten (rows j hj) (by omega))
  exact large_forces (by omega) hx hu (of_word cx _)
    (fun j hj => shorten (sq j (by omega)) (by omega))
    (fun j hj => shorten (rows j (by omega)) (by omega))

theorem gap_necessary (ha : 1 ≤ a) (hj : 6 ≤ J) (hn : min a (2*J+4) ≤ n)
    (hn' : n ≤ a) (h : Chain a J n e) (hd : 1 ≤ d) (hx : Second a e d) :
    J < d ∧ 2*d+J+1 ≤ a := by
  let t := lowBlock a e/3^(d+1)
  have e' : lowBlock a e = 1+3^d*(1+3*t) := by
    have he := Int.emod_add_mul_ediv (lowBlock a e) (3^(d+1))
    rw [show lowBlock a e%3^(d+1)=1+3^d from hx,pow_succ] at he
    unfold t
    rw [pow_succ (3:ℤ) d]
    linear_combination -he
  exact exclude_gap ha hj hn hn' h hd e' (by omega)

theorem gap_forced (ha : 1 ≤ a) (hj : 6 ≤ J) (hn : min a (2*J+4) ≤ n)
    (hn' : n ≤ a) (h : Chain a J n e) :
    lowBlock a e ≡ 1 [ZMOD (3:ℤ)^(J+1)] := by
  have cx : Word a (lowBlock a e) := shorten (h.2.1 0 (by omega)) (by unfold height; omega)
  have hx : lowBlock a e%3=1 := by
    have hi := cx.clean 0 (by omega)
    rw [bit,pow_zero,Int.ediv_one] at hi
    have heq : lowBlock a e ≡ actual a e 0 [ZMOD (3:ℤ)^a] := Int.emod_emod ..
    have hu := heq.of_dvd (pow_dvd_pow _ ha)
    change lowBlock a e%3 = actual a e 0%3 at hu
    have := layer_unit ha h.1
    omega
  rcases split_power (lowBlock a e-1) (J+1) with ⟨v,hv⟩|⟨k,hk,v,hv,hunit⟩
  · exact Int.modEq_of_dvd ⟨-v,by rw [mul_neg,←hv]; ring⟩
  have hpos : 1 ≤ k := by
    by_contra! h
    rw [show k=0 by omega,pow_zero,one_mul] at hv
    omega
  have ht : 1 < (3:ℤ)^k := one_lt_pow₀ (by decide) (by omega)
  have hv' : lowBlock a e = 1+3^k*v := by omega
  have ht1 := (of_word cx (k+1)).bit_le k (by omega)
  rw [hv'] at ht1
  have top := high_bit (by decide : (0:ℤ) ≤ 1) ht v 0
  rw [Nat.add_zero,show bit v 0 = v%3 by simp [bit]] at top
  have := (exclude_gap ha hj hn hn' h hpos hv' (by omega)).1
  omega

private lemma short_square {j : ℕ} (hj : j < d) (ha : 2*d+j+1 ≤ a) :
    Word (a-1) ((3:ℤ)^d+aa j*(lowWord d : ℤ)^2) := by
  have h₀ : Word j (aa j) := ones_word (two j)
  have h₁ : Word (2*d) (aa j + 3^(d+j)) := by
    simpa only [mul_one,show d+j+(d-j)=2*d by omega] using
      (h₀.pad (by omega : j ≤ d+j)).join (Word.one (by omega : 0 < d-j))
  have h := (h₁.join h₀).pad (by omega : 2*d+j ≤ a-1)
  convert h using 1
  have hs := square_identity d j
  simp only [secondWord,Int.natCast_add,Int.natCast_pow,Nat.cast_ofNat] at hs
  linear_combination hs

private lemma short_cube {j : ℕ} (hj : j < d) (ha : a ≤ 3*d) :
    CleanTo a (upperRow j (lowWord d) (3^d) 0) := by
  have h := of_word (cubic_word (by omega : 1 ≤ d) hj) a
  apply clean_congr h
  apply Int.ModEq.of_dvd (n := (3:ℤ)^(3*d)) (pow_dvd_pow _ ha)
  apply Int.modEq_of_dvd
  refine ⟨-(3^d+2*aa j*(lowWord d:ℤ)),?_⟩
  have m : 3*(3:ℤ)^(3*d-1)=3^(3*d) := by rw [←pow_succ',Nat.sub_add_cancel (by omega)]
  simp only [upperRow,secondWord,Int.natCast_add,Int.natCast_pow,Nat.cast_ofNat]
  rw [show 4*d=3*d+d by omega,pow_add]
  linear_combination -(2*aa j*(lowWord d:ℤ))*m

private lemma construct (hj : J < d) (hd : 2 ≤ d) (ha : 2*d+J+1 ≤ a) (limit : ℕ) :
    ∃ e > limit, AtPower a e (lowWord d : ℤ) ∧
      ∀ j ≤ J, CleanTo (height a+a) (actual a e j) := by
  by_cases he : 3*d+1 ≤ a
  · obtain ⟨e,hl,hp,h⟩ := low_gap_power hd he limit
    refine ⟨e,hl,hp,fun j h' => ?_⟩
    rw [show height a+a=3*a-1 by unfold height; omega]
    exact (h j (by omega)).1
  have hx : Word a (lowWord d : ℤ) := low_word (by omega) (by omega)
  have hu : (lowWord d : ℤ)%3=1 := by
    have h : 3 ∣ (3:ℕ)^d := Nat.pow_dvd_pow 3 (by omega : 1 ≤ d)
    exact_mod_cast (show lowWord d%3 = 1 by
      rw [lowWord,Nat.add_mod,Nat.mod_eq_zero_of_dvd h])
  let W := fun j => upperRow j (lowWord d) (3^d) 0
  have vis (j : ℕ) (_ : j ≤ J) : Visible 0 a (upperRow j (lowWord d) (3^d) 0) (W j) := by
    refine ⟨clean_at (by intro i hi; omega),?_⟩
    rw [pow_zero,Int.ediv_one]
  obtain ⟨e,hl,hp,_,h⟩ := lift (J:=J) (w:=0) (p:=0) (n:=a) (by omega : 1 ≤ a)
    (by omega) hx hu le_rfl (fun _ => Word.zero a)
    (fun j hj => short_square (by omega) (by omega)) vis limit 0
  refine ⟨e,hl,hp,fun j hj' => ?_⟩
  simpa only [Nat.add_zero] using (h j hj').clean (short_cube (by omega) (by omega))

/-- Every permitted gap is attained by arbitrarily large genuine exponents with only
two ones in the low block. This even works at the full cubic width. -/
theorem realize_gap (hj : J < d) (hd : 2 ≤ d) (ha : 2*d+J+1 ≤ a) (limit : ℕ) :
    ∃ e > limit, Chain a J a e ∧ lowBlock a e=1+3^d := by
  obtain ⟨e,hl,hp,cl⟩ := construct hj hd ha limit
  have hx : lowBlock a e = (lowWord d:ℤ) := hp.2.2
  refine ⟨e,hl,⟨hp.2.1,cl,?_⟩,?_⟩
  · rw [hx,show (3:ℤ)^J-1=2*aa J by have := two J; omega]
    have hh := (short_square hj ha).half
    linarith only [hh,pos3i d]
  · simp [hx,lowWord]

/-- Complete spectrum. Each position occurs for arbitrarily large exponents or
for no exponent. The upper and lower boundaries concern different parameters. -/
theorem gap_spectrum (ha : 1 ≤ a) (hj : 6 ≤ J) (hd : 1 ≤ d)
    (hn : min a (2*J+4) ≤ n) (hn' : n ≤ a) (limit : ℕ) :
    (∃ e > limit, Chain a J n e ∧ Second a e d) ↔ J < d ∧ 2*d+J+1 ≤ a := by
  constructor
  · rintro ⟨e,_,h,hs⟩
    exact gap_necessary ha hj hn hn' h hd hs
  · rintro ⟨hdj,hr⟩
    obtain ⟨e,hl,⟨he,cl,b⟩,hx⟩ := realize_gap hdj (by omega) hr limit
    refine ⟨e,hl,⟨he,fun j hj => shorten (cl j hj) (by omega),b⟩,?_⟩
    rw [Second,hx,Int.emod_eq_of_lt (by positivity) (by rw [pow_succ]; have := pos3i d; omega)]

end Erdos406Runs.Intervals.Long.Gap
