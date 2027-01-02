module

public import ExactWindow

@[expose] public section

/-! A gap after the low unit of an actual power. No chosen interior cut or carry hypothesis. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long
open Erdos406Runs.Witness Erdos406Runs.Restart Erdos406Runs.FirstZeroLift

variable {a J n e d l : ℕ} {x u : ℤ}

/-- The first nonconstant digit in the cube occurs one place later. -/
lemma cube_prefix (hd : 1 ≤ d) (hu : u%3=1) :
    (1+3^d*u)^3 ≡ 1+3^(d+1) [ZMOD (3:ℤ)^(d+2)] := by
  obtain ⟨v,hv⟩ := Int.dvd_of_emod_eq_zero (show (u-1)%3=0 by omega)
  have e : u = 1+3*v := by omega
  obtain ⟨b,hb⟩ := (pow_dvd_pow (3:ℤ) (by omega : d+2 ≤ 2*d+1))
  obtain ⟨c,hc⟩ := (pow_dvd_pow (3:ℤ) (by omega : d+2 ≤ 3*d))
  apply Int.modEq_of_dvd
  refine ⟨-(v+b*u^2+c*u^3),?_⟩
  rw [mul_neg,mul_add,mul_add,←mul_assoc _ b,←mul_assoc _ c,←hb,←hc,
    pow_succ (3:ℤ) (2*d),mul_comm 2 d,mul_comm 3 d,pow_mul,pow_mul,
    pow_succ (3:ℤ) (d+1),pow_succ (3:ℤ) d]
  rw [e]
  ring

/-- Clean x with low digit 1 cannot have a second 1 below position l-1
if its cubic coefficient has an admissible prefix of length l. -/
lemma gap_of_admissible (hx : x%3=1) (clean : CleanTo l x) (ad : Admissible l (8*x^3)) :
    x ≡ 1 [ZMOD (3:ℤ)^(l-1)] := by
  rcases split_power (x-1) (l-1) with ⟨v,hv⟩|⟨k,hk,v,hv,hunit⟩
  · exact Int.modEq_of_dvd ⟨-v,by rw [mul_neg,←hv]; ring⟩
  have hpos : 1 ≤ k := by
    by_contra! h
    rw [show k=0 by omega,pow_zero,one_mul] at hv
    omega
  have ht : 1 < (3:ℤ)^k := one_lt_pow₀ (by decide) (by omega)
  have hv' : x = 1+3^k*v := by omega
  have ht1 := clean.bit_le k (by omega)
  rw [hv',show k=k+0 by omega] at ht1
  change bit (1+3^k*v) (k+0) ≤ 1 at ht1
  rw [high_bit (by decide) ht,bit,pow_zero,Int.ediv_one] at ht1
  have hh := (cube_prefix hpos (show v%3=1 by omega)).mul_left 8
  obtain ⟨q,hq,ok⟩ := ad
  rw [hv'] at hq
  exfalso
  apply sharp_family_not_admissible (L:=k+2) (by omega)
  exact ⟨q,(hq.of_dvd (pow_dvd_pow _ (by omega : k+2 ≤ l))).trans hh,
    fun i hi j hj hp => ok i (by omega) j (by omega) hp⟩

private lemma normalized_residue (t v : ℕ) :
    ∃ r, 4^(3^t*v)=1+3^(t+1)*(v+3*r) := by
  obtain ⟨b,hb⟩ := leadingTerm t
  induction v with
  | zero => exact ⟨0,by simp⟩
  | succ v ih =>
    obtain ⟨r,h⟩ := ih
    refine ⟨r+b+3^t*(v+3*r)*(1+3*b),?_⟩
    rw [Nat.mul_succ,Nat.pow_add,h,hb,Nat.pow_succ 3 t]
    ring

lemma layer_unit (ha : 1 ≤ a) (he : Layer a e) : actual a e 0%3 ≠ 0 := by
  obtain ⟨⟨v,rfl⟩,hn⟩ := he
  obtain ⟨r,hr⟩ := normalized_residue (a-1) v
  rw [Nat.sub_add_cancel ha] at hr
  have hv : v%3 ≠ 0 := by
    intro hv
    apply hn
    have h : 3^a = 3^(a-1)*3 := by rw [←pow_succ,Nat.sub_add_cancel ha]
    nth_rw 1 [h]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero hv)
  rw [actual,Nat.pow_zero,Nat.mul_one,Nat.add_zero,hr,Nat.add_sub_cancel_left,
    Nat.mul_div_cancel_left _ (by positivity)]
  exact_mod_cast (show (v+3*r)%3 ≠ 0 by omega)

lemma power_occurs_zero (ha : 1 ≤ a) (hn : n ≤ a) (he : AtPower a e x)
    (h : ∀ j ≤ J, CleanTo (height a+n) (actual a e j)) :
    Occurs J n (8*x^3) := by
  have hx : 0 ≤ x := he.2.2 ▸ Int.emod_nonneg _ (pos3i _).ne'
  refine ⟨a,0,x,e,ha,by omega,he,⟨0,0,?_,?_,?_⟩,by simpa only [Nat.add_zero] using h⟩ <;>
    simp [Int.toNat_of_nonneg hx]

/-- A clean chain forces the low digits of its normalized first member.
The threshold uses only the height and the number of rows. -/
theorem power_gap (hl : 3 ≤ l) (hj : lastIndex l ≤ J) (hn : width l ≤ n)
    (hn' : n ≤ a) (he : Layer a e)
    (h : ∀ j ≤ J, CleanTo (height a+n) (actual a e j)) :
    actual a e 0 ≡ 1 [ZMOD (3:ℤ)^(l-1)] := by
  have ha : 1 ≤ a := by unfold width at hn; omega
  have hpos : 0 < e := Nat.pos_of_ne_zero (fun h => he.2 (h.symm ▸ dvd_zero _))
  let x := actual a e 0 % 3^a
  have hp : AtPower a e x := ⟨hpos,he,rfl⟩
  have cl : Word a x := shorten (h 0 (by omega)) (by unfold height; omega)
  have heq : actual a e 0 ≡ x [ZMOD (3:ℤ)^a] := (Int.emod_emod ..).symm
  have hu : x%3=1 := by
    have hh := cl.clean 0 (by omega)
    rw [bit,pow_zero,Int.ediv_one] at hh
    have he3 := heq.of_dvd (pow_dvd_pow _ ha)
    change actual a e 0%3=x%3 at he3
    have := layer_unit ha he
    omega
  have occ := power_occurs_zero ha hn' hp h
  have ad := (detects hl hj hn _).mp ⟨_,Int.ModEq.refl _,occ⟩
  exact (heq.of_dvd (pow_dvd_pow _ (by unfold width at hn; omega))).trans
    (gap_of_admissible hu (of_word cl _) ad)

end Erdos406Runs.Intervals.Long
