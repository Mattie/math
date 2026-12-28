module

public import IntervalData
public import FirstZeroLift

@[expose] public section

/-! Lifting one interval for any number of rows. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals
open Erdos406Runs.Witness Erdos406Runs.Restart
open Erdos406Runs.FirstZeroLow Erdos406Runs.GrowWord
open Erdos406Runs.FirstZeroLift Erdos406Runs.FirstZeroPowers

section
variable {a e w i u v : ℕ}

private theorem digit_eq_of_mod {N : Nat} (hi : i<N) (e : u%3^N=v%3^N) : dig u i = dig v i := by
  have h (b : Nat) : dig b i = dig (b%3^N) i := by
    simpa only [Nat.mod_add_div] using low (b%3^N) (b/3^N) hi
  rw [h u,h v,e]

private theorem largeThree (ha : 1≤a) : 1<3^a :=
  Nat.lt_of_lt_of_le (by decide : 1<3^1) (Nat.pow_le_pow_right (by decide) ha)

private theorem unitFour (e : ℕ) : 4^e%3=1 := by
  rw [Nat.pow_mod,show 4%3=1 by decide,Nat.one_pow]

private theorem lifted (t y : ℕ) : ∃ v, 4^(3^t*y)=1+3^(t+1)*(y+3*v) := by
  obtain ⟨r,hr⟩ := leadingTerm t
  induction y with
  | zero => exact ⟨0,by simp⟩
  | succ y ih =>
    obtain ⟨v,h⟩ := ih
    refine ⟨v+r+3^t*(y+3*v)*(1+3*r),?_⟩
    rw [Nat.mul_succ,Nat.pow_add,h,hr,Nat.pow_succ 3 t]
    ring

private theorem nextDigit (t r y : ℕ) :
    dig (4^(r+3^t*y)) (t+1) = (dig (4^r) (t+1)+y)%3 := by
  obtain ⟨v,h⟩ := lifted t y
  rw [Nat.pow_add,h,show 4^r*(1+3^(t+1)*(y+3*v)) =
    4^r+3^(t+1)*(4^r*(y+3*v)) by ring,dig,Nat.add_mul_div_left _ _ (pos _)]
  rw [Nat.add_mod,Nat.mul_mod,unitFour,dig]
  omega

private theorem period (e t : ℕ) :
    4^e % 3^(t+1) = 4^(e%3^t) % 3^(t+1) := by
  obtain ⟨v,h⟩ := lifted t (e/3^t)
  calc
    _ = 4^(e%3^t+3^t*(e/3^t)) % 3^(t+1) := by rw [Nat.mod_add_div]
    _ = _ := by
      rw [Nat.pow_add,h,show 4^(e%3^t)*(1+3^(t+1)*(e/3^t+3*v)) =
        4^(e%3^t)+3^(t+1)*(4^(e%3^t)*(e/3^t+3*v)) by ring,Nat.add_mul_mod_self_left]

private theorem four_order (t e f : ℕ) :
    4^e % 3^(t+1) = 4^f % 3^(t+1) ↔ e%3^t=f%3^t := by
  induction t with
  | zero => simp [unitFour,Nat.mod_one]
  | succ t ih =>
    refine ⟨fun h => ?_,fun h => by rw [period e,period f,h]⟩
    have he := ih.mp (Nat.ModEq.of_dvd (Nat.pow_dvd_pow 3 (Nat.le_succ _)) h)
    have g := digit_eq_of_mod (Nat.lt_succ_self (t+1)) h
    have eq (x : ℕ) : dig (4^x) (t+1) = (dig (4^(x%3^t)) (t+1)+x/3^t)%3 := by
      simpa only [Nat.mod_add_div] using nextDigit t (x%3^t) (x/3^t)
    rw [eq e,eq f,he] at g
    rw [Nat.pow_succ,Nat.mod_mul,Nat.mod_mul,he,show (e/3^t)%3=(f/3^t)%3 by omega]

private theorem four_one (ha : 1≤a) :
    4^e % 3^a = 1 ↔ 3^(a-1) ∣ e := by
  have h := four_order (a-1) e 0
  rwa [Nat.sub_add_cancel ha,Nat.pow_zero,Nat.mod_eq_of_lt (largeThree ha),Nat.zero_mod,
    Nat.dvd_iff_mod_eq_zero.symm] at h

private theorem lowPart (ha : 1≤a) (w n : ℕ) :
    (1+3^a*w)%3^(a+n) = 1+3^a*(w%3^n) := by
  rw [Nat.pow_add,Nat.mod_mul,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (largeThree ha),
    Nat.add_mul_div_left _ _ (pos _),Nat.div_eq_of_lt (largeThree ha),Nat.zero_add]

private theorem layer_iff (ha : 1≤a) (eq : 4^e=1+3^a*w) : Layer a e ↔ w%3≠0 := by
  have h : 3^(a-1) ∣ e := (four_one ha).mp (by
    rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (largeThree ha)])
  have k := four_one (e:=e) (show 1≤a+1 by omega)
  rw [eq,lowPart ha,Nat.pow_one,show a+1-1=a by omega] at k
  rw [Layer,and_iff_right h,← k]
  simp

end

private theorem expBig (n : Nat) : n < 3^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private theorem large {p w : Nat} (hp : 1 ≤ p) (hw : w%3=1) (N : Nat) :
    ∃ n > N, ∃ b, 4^n = w+3^p*b := by
  let q := p+(w+4^N)
  have big : w+4^N < 3^q := Nat.lt_of_le_of_lt (by unfold q; omega) (expBig q)
  have hpq : 1 ≤ q := Nat.le_trans hp (Nat.le_add_right _ _)
  have dv : 3 ∣ 3^q := Nat.pow_dvd_pow 3 hpq
  have ok : (w+3^q)%3 = 1 := by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dv,hw]
  obtain ⟨n,_,h⟩ := fourLift (by omega : 1 ≤ q+1) ok
  rw [Nat.pow_succ, Nat.mod_eq_of_lt (by have l := Nat.lt_of_le_of_lt (Nat.le_add_right w (4^N)) big; have t := Nat.add_lt_add_left l (3^q); omega : w+3^q < 3^q*3)] at h
  have eq := Nat.mod_add_div (4^n) (3^q*3)
  rw [h] at eq
  refine ⟨n,?_,3^(w+4^N)*(1+3*(4^n/(3^q*3))),?_⟩
  · apply Classical.byContradiction
    intro no
    have := Nat.pow_le_pow_right (by decide : 0<4) (show n ≤ N by omega)
    have := Nat.mod_le (4^n) (3^q*3)
    omega
  · rw [←Nat.mul_assoc,←Nat.pow_add]
    change 4^n = w+3^q*_
    grind only


private theorem asNat {n w : ℕ} (h : Word n w) : w < 3^n ∧ Clean n w := by
  constructor
  · exact_mod_cast h.lt
  intro i hi
  have hb := h.clean i hi
  unfold bit at hb
  exact_mod_cast hb

variable {a e J n p : ℕ}

lemma rowsOfPower {x : ℤ} (ha : 1 ≤ a) (hp : AtPower a e x) :
    ∃ U : ℕ, x.toNat = U % 3^a ∧ ∀ j, actual a e j = normalized a U j := by
  have r := (four_one (e:=e) ha).mpr hp.2.1.1
  let U := 4^e / 3^a
  have eq : 4^e = 1 + 3^a * U := by
    simpa only [r] using (Nat.mod_add_div (4^e) (3^a)).symm
  have f (j : ℕ) : actual a e j = normalized a U j := by
    unfold actual normalized
    rw [Nat.pow_mul,eq]
  refine ⟨U,?_,f⟩
  rw [← hp.2.2,f]
  simp only [normalized, Nat.pow_zero, Nat.pow_one, Nat.add_zero, Nat.add_sub_cancel_left,
    Nat.mul_div_cancel_left _ (pos _), show (3:ℤ)^a = ((3^a:ℕ):ℤ) by simp]
  rw [← Int.natCast_emod,Int.toNat_natCast]

lemma clean_nat {n t : ℕ} (hw : CleanTo n t) : Clean n t := by
  intro i hi
  have h := hw.bit_le i hi
  unfold bit at h
  exact_mod_cast h

lemma clean_int {n t : ℕ} (hw : Clean n t) : CleanTo n t := by
  apply clean_at
  intro i hi
  unfold bit
  exact_mod_cast hw i hi

/-- Real occurrences necessarily pass the restarted comparison. -/
theorem necessary {c : ℤ} (hj : 3 ≤ J) (hn : J ≤ n) (occ : Occurs J n c) :
    Works J n c := by
  obtain ⟨a,p,x,e,ha,range,hp,cut,h⟩ := occ
  obtain ⟨U,hx,eq⟩ := rowsOfPower ha hp
  have cl (j : ℕ) (h' : j ≤ J) : Clean (height a+p+n) (normalized a U j) := by
    apply clean_nat
    rw [← eq]
    exact h j h'
  obtain ⟨S,q,s,lo,hi⟩ := cut
  have old : Cut x.toNat J p n c := by
    refine ⟨S,q,s,?_,?_⟩ <;>
      have l : (3:ℤ)^J ≤ 3^(2*J) := pow_le_pow_right₀ (by decide) (by omega)
    · by_cases hs : S < 0
      · exact lo.trans (mul_le_mul_of_nonpos_right l hs.le)
      · exact le_trans (neg_nonpos.mpr (pos3i _).le) (mul_nonneg (pos3i _).le (le_of_not_gt hs))
    · by_cases hs : S < 0
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (pos3i _).le hs.le) (pos3i _).le
      · exact (mul_le_mul_of_nonneg_right l (le_of_not_gt hs)).trans hi
  obtain ⟨y,V,v,hv⟩ := fromPowers ha hx range old hj hn cl
  refine ⟨V 0,y,?_⟩
  intro j h'
  have step : (V j:ℤ) ≡ Pattern (V 0) y c j [ZMOD (3:ℤ)^n] := by
    rcases j with _|j
    · simp [Pattern,aa,A,cc,curve]
    obtain ⟨z,hz⟩ := hv (j+1) (by omega) h'
    change (V (j+1):ℤ) - V 0 = aa (j+1)*y + cc (j+1)*c + 3^n*z at hz
    rw [show (V (j+1):ℤ) = Pattern (V 0) y c (j+1)+3^n*z by unfold Pattern; omega]
    exact Int.add_mul_emod_self_left ..
  unfold CleanTo
  rw [← step]
  exact clean_int (v j h')

def upperRow (j : ℕ) (x Z z : ℤ) := z + 6*aa j*x*Z + (B j:ℤ)*x^3

private lemma liftNat {x Z z : ℕ} {w : ℤ} {W : ℕ → ℤ} (ha : 1 ≤ a)
    (room : p+n ≤ a) (hx : Word a x) (hu : (x:ℤ)%3=1)
    (hz : CleanTo n w → Word a z)
    (sq : ∀ j ≤ J, Word (a-1) ((Z:ℤ)+aa j*(x:ℤ)^2))
    (win : ∀ j ≤ J, Visible p n (upperRow j x Z z) (W j)) (N M : ℕ) :
    ∃ e > N, AtPower a e x ∧ (CleanTo n w → CleanTo M (actual a e 0)) ∧
      ∀ j ≤ J, Visible (height a+p) n (actual a e j) (W j) := by
  have dv : 3 ∣ 3^a := Nat.pow_dvd_pow 3 ha
  let base := 1+3^a*(x+3^a*(Z+3^(a-1)*z))
  let prec := a+a+(a-1)+(a+M)
  have hw : base%3=1 := by
    unfold base
    rw [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd dv]
    simp
  obtain ⟨e,he,b,hb⟩ := large (by unfold prec; omega : 1 ≤ prec) hw N
  let U := x+3^a*(Z+3^(a-1)*(z+3^a*(3^M*b)))
  have eq : 4^e = 1+3^a*U := by
    rw [hb]
    unfold prec base U
    rw [Nat.pow_add,Nat.pow_add,Nat.pow_add,Nat.pow_add]
    grind only
  have zero : actual a e 0 = U := by
    unfold actual
    rw [Nat.pow_zero,Nat.mul_one,Nat.add_zero,eq,Nat.add_sub_cancel_left,
      Nat.mul_div_cancel_left _ (pos _)]
  obtain ⟨lx,cx⟩ := asNat hx
  have hZ : Word (a-1) Z := by simpa [aa,A] using sq 0 (by omega)
  refine ⟨e,he,⟨by omega,(layer_iff ha eq).mpr ?_,?_⟩,?_,?_⟩
  · have hm : x%3=1 := by exact_mod_cast hu
    unfold U
    rw [Nat.add_mod,hm,Nat.mul_mod,Nat.mod_eq_zero_of_dvd dv]
    simp
  · rw [zero]
    exact_mod_cast (show U%3^a=x by unfold U; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lx])
  · intro clean
    obtain ⟨lZ,cZ⟩ := asNat hZ
    obtain ⟨lz,cz⟩ := asNat (hz clean)
    have c := join lx cx (join lZ cZ (longer (n:=M) lz cz))
    rw [zero]
    apply clean_int
    intro i hi
    have rew : U = x+3^a*(Z+3^(a-1)*z)+3^M*(3^a*3^(a-1)*3^a*b) := by
      unfold U
      ring
    change dig U i ≤ 1
    rw [rew,low _ _ hi]
    exact c i (by omega)
  · intro j hj
    obtain ⟨t,ht⟩ := blockExpansion (x:=x) (Z:=Z) (z:=z+3^a*(3^M*b)) ha
      (show U=x+3^a*(Z+3^(a-1)*(z+3^a*(3^M*b))) from rfl) j
    have h : actual a e j = normalized a U j := by
      unfold actual
      rw [Nat.pow_mul,eq]
      rfl
    have hs : Visible p n (upperRow j x Z z + 3^a*((3:ℤ)^M*b+t)) (W j) :=
      (win j hj).congr (Int.ModEq.of_dvd (pow_dvd_pow _ room) (Int.add_mul_emod_self_left ..))
    have res := (hs.attach (sq j hj)).attach hx
    rw [h,ht,height,add_assoc a]
    unfold upperRow aa at res
    unfold F
    push_cast
    convert res using 1
    ring

theorem lift {x Z z w : ℤ} {W : ℕ → ℤ} (ha : 1 ≤ a)
    (room : p+n ≤ a) (hx : Word a x) (hu : x%3=1) (pos : 0 ≤ z)
    (hz : CleanTo n w → Word a z)
    (sq : ∀ j ≤ J, Word (a-1) (Z+aa j*x^2))
    (win : ∀ j ≤ J, Visible p n (upperRow j x Z z) (W j)) (N M : ℕ) :
    ∃ e > N, AtPower a e x ∧ (CleanTo n w → CleanTo M (actual a e 0)) ∧
      ∀ j ≤ J, Visible (height a+p) n (actual a e j) (W j) := by
  have zn : 0 ≤ Z := by simpa [aa,A] using (sq 0 (by omega)).nonneg
  obtain ⟨x,rfl⟩ := Int.eq_ofNat_of_zero_le hx.nonneg
  obtain ⟨Z,rfl⟩ := Int.eq_ofNat_of_zero_le zn
  obtain ⟨z,rfl⟩ := Int.eq_ofNat_of_zero_le pos
  exact liftNat ha room hx hu hz sq win N M

end Erdos406Runs.Intervals
