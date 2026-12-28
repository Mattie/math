module

public import GapExampleBlocks

@[expose] public section

/-! Lift the low-gap blocks to genuine positive powers of four. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.GapExample
open Erdos406Runs.Witness Erdos406Runs.FirstZeroLow Erdos406Runs.FirstZeroPowers
open Erdos406Runs.FirstZeroLift

private lemma factor_three {e : ℕ} (he : 0 < e) :
    ∃ k m : ℕ, e = 3^k*m ∧ m%3 ≠ 0 := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    by_cases h : e%3 = 0
    · obtain ⟨m,hm⟩ := Nat.dvd_of_mod_eq_zero h
      obtain ⟨k,v,hv,hmod⟩ := ih m (by omega) (by omega)
      refine ⟨k+1,v,?_ ,hmod⟩
      rw [hm,hv,pow_succ]
      ring
    · exact ⟨0,e,by simp,h⟩

private lemma power_at_layer (k m : ℕ) :
    ∃ r : ℕ, 4^(3^k*m) = 1+3^(k+1)*(m+3*r) := by
  obtain ⟨v,hv⟩ := leadingTerm k
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ m ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨r+v+3^k*(m+3*r)*(1+3*v),?_⟩
    rw [Nat.mul_succ,Nat.pow_add,hr,hv,Nat.pow_succ 3 k]
    ring

private lemma layer_from_unit {a e U : ℕ} (he : 0 < e)
    (hU : U%3 = 1) (eq : 4^e = 1+3^a*U) : Layer a e := by
  obtain ⟨k,m,hem,hmod⟩ := factor_three he
  obtain ⟨r,hr⟩ := power_at_layer k m
  have hEq : 3^a*U = 3^(k+1)*(m+3*r) := by
    rw [hem,hr] at eq
    omega
  have hsame : a = k+1 := by
    apply Nat.le_antisymm
    · by_contra h
      obtain ⟨b,hb⟩ := Nat.pow_dvd_pow 3 (show k+1+1 ≤ a by omega)
      have hb' : 3^a = 3^(k+1)*(3*b) := by rw [hb,pow_succ]; ring
      rw [hb'] at hEq
      have hp : (3:ℕ)^(k+1) * (3*(b*U)) = 3^(k+1)*(m+3*r) := by
        simpa only [Nat.mul_assoc] using hEq
      have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hp
      omega
    · by_contra h
      obtain ⟨b,hb⟩ := Nat.pow_dvd_pow 3 (show a+1 ≤ k+1 by omega)
      have hb' : (3:ℕ)^(k+1) = 3^a*(3*b) := by rw [hb,pow_succ]; ring
      rw [hb'] at hEq
      have hp : 3^a*U = 3^a*(3*(b*(m+3*r))) := by
        simpa only [Nat.mul_assoc] using hEq
      have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hp
      omega
  constructor
  · exact ⟨m, by rw [hsame, Nat.add_sub_cancel, hem]⟩
  · rintro ⟨b,hb⟩
    rw [hem,hsame,pow_succ] at hb
    have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide))
      (show 3^k*m = 3^k*(3*b) by simpa only [Nat.mul_assoc] using hb)
    omega

/-- A fixed low gap is attained by arbitrarily large exponents in layer `a`.
All the first `d` normalized rows are clean through column `3*a-2`,
and their second blocks are the square expressions without outgoing carry. -/
theorem low_gap_power {d a : ℕ} (hd : 2 ≤ d) (ha : 3*d+1 ≤ a) (limit : ℕ) :
    ∃ e > limit, AtPower a e (lowWord d : ℤ) ∧
      ∀ j < d, CleanTo (3*a-1) (actual a e j) ∧
        actual a e j / 3^a % 3^(a-1) = ((secondWord d + A j*(lowWord d)^2 : ℕ) : ℤ) ∧
        secondWord d + A j*(lowWord d)^2 < 3^(a-1) := by
  let x := lowWord d
  let Z := secondWord d
  let z := thirdWord a d
  let n := a+(a-1)+a
  let U := x+3^a*(Z+3^(a-1)*z)
  let base := 1+3^a*U
  let p := a+n
  have ha₁ : 1 ≤ a := by omega
  have hx : Word a (x : ℤ) := low_word (by omega) (by omega)
  have hS (j : ℕ) (hj : j < d) : Word (a-1) ((Z:ℤ)+aa j*(x:ℤ)^2) :=
    square_word ha hj
  have hZ : Word (a-1) (Z : ℤ) := by
    simpa [aa, A] using hS 0 (by omega)
  have hz : Word a (z : ℤ) := third_word a d
  have hU : Word n (U : ℤ) := by
    simpa [n,U,add_assoc] using hx.join (hZ.join hz)
  have hUbound : U < 3^n := by exact_mod_cast hU.lt
  have hxbound : x < 3^a := by exact_mod_cast hx.lt
  have hbase : base < 3^p := by
    have hT : 1 < (3:ℕ)^a :=
      (by decide : 1 < 3^1).trans_le (Nat.pow_le_pow_right (by decide) ha₁)
    have hbig := Nat.mul_le_mul_left (3^a) (show U+1 ≤ 3^n by omega)
    rw [Nat.mul_add, Nat.mul_one] at hbig
    dsimp only [base,p]
    rw [pow_add]
    omega
  have hdv : 3 ∣ (3:ℕ)^a := Nat.pow_dvd_pow 3 ha₁
  have hw : base%3 = 1 := by
    dsimp only [base]
    rw [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd hdv]
    simp
  have hp : 1 ≤ p := by dsimp [p,n]; omega
  have hpT : 1 < (3:ℕ)^p :=
    (by decide : 1 < 3^1).trans_le (Nat.pow_le_pow_right (by decide) hp)
  obtain ⟨e₀,_,hpow₀⟩ := fourLift hp hw
  let e := e₀+3^p*(limit+1)
  have he : limit < e := by
    have h := Nat.mul_le_mul_right (limit+1) (show 1 ≤ (3:ℕ)^p by omega)
    rw [Nat.one_mul] at h
    dsimp only [e]
    omega
  have hperiod : 4^(3^p*(limit+1)) % 3^p = 1 := by
    obtain ⟨r,hr⟩ := power_at_layer p (limit+1)
    rw [hr,Nat.pow_succ,Nat.mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hpT]
  have hpow : 4^e % 3^p = base % 3^p := by
    dsimp only [e]
    rw [Nat.pow_add,Nat.mul_mod,hperiod,Nat.mul_one,Nat.mod_mod,hpow₀]
  rw [Nat.mod_eq_of_lt hbase] at hpow
  let b := 4^e/3^p
  have hfull : 4^e = base+3^p*b := by
    have h := Nat.mod_add_div (4^e) (3^p)
    rw [hpow] at h
    exact h.symm
  let u := x+3^a*(Z+3^(a-1)*(z+3^a*b))
  have eq : 4^e = 1+3^a*u := by
    rw [hfull]
    simp only [base,p,n,U,u,pow_add]
    ring
  have hxmod : x%3 = 1 := by
    dsimp only [x,lowWord]
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 3 (show 1 ≤ d by omega))]
  have humod : u%3 = 1 := by
    dsimp only [u]
    rw [Nat.add_mod,hxmod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd hdv]
    simp
  have hact (j : ℕ) : actual a e j = (normalized a u j : ℤ) := by
    unfold actual normalized
    rw [Nat.pow_mul,eq]
  have hzero : normalized a u 0 = u := by
    unfold normalized
    rw [Nat.pow_zero,Nat.pow_one,Nat.add_zero,Nat.add_sub_cancel_left,
      Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
  have hxread : actual a e 0 % 3^a = (x : ℤ) := by
    rw [hact 0,hzero]
    exact_mod_cast (show u%3^a = x by
      dsimp only [u]
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hxbound])
  refine ⟨e,he,⟨by omega,layer_from_unit (by omega) humod eq,hxread⟩,?_⟩
  intro j hj
  obtain ⟨r,hr⟩ := blockExpansion ha₁
    (show u = x+3^a*(Z+3^(a-1)*(z+3^a*b)) by rfl) j
  have hrow : normalized a u j = x+3^a*((Z+A j*x^2)+3^(a-1)*(z+F j x Z+3^a*(b+r))) := by
    rw [hr]
    ring
  have hSq := hS j hj
  have hcarry : Z+A j*x^2 < 3^(a-1) := by
    unfold aa at hSq
    exact_mod_cast hSq.lt
  have hread : normalized a u j / 3^a % 3^(a-1) = Z+A j*x^2 := by
    rw [hrow,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt hxbound,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hcarry]
  refine ⟨?_, ?_,hcarry⟩
  · let w := upperRow j (x:ℤ) (Z:ℤ) (z:ℤ)
    have hv : Visible 0 a (w+3^a*((b:ℤ)+r)) w := by
      refine ⟨by simpa [CleanTo] using Word.zero 0, ?_⟩
      simp [Int.ModEq]
    have hc := ((hv.attach hSq).attach hx).clean (cubic_clean (a:=a) (by omega : 1 ≤ d) hj)
    have eqRow : (normalized a u j : ℤ) =
        x+3^a*(Z+aa j*(x:ℤ)^2+3^(a-1)*(w+3^a*((b:ℤ)+r))) := by
      rw [hrow]
      unfold w upperRow aa F
      push_cast
      ring
    rw [hact j,eqRow]
    simpa only [Nat.add_zero, show a+(a-1)+a = 3*a-1 by omega] using hc
  · rw [hact j]
    exact_mod_cast hread

end Erdos406Runs.Intervals.GapExample
