module

public import ThirdDigits
public import TowerIndex

@[expose] public section

/-! A nonzero coefficient on each progression forbids long gaps in the digits. -/

namespace Expo.Third

variable {p e x W q : ℕ}

private lemma window_bound {P T : ℕ} (ht : W + 1 ≤ T) (hP : P ≤ p*T) :
    W + q*((e+1)*(W+1))*P ≤ (1+q*(e+1)*p)*T^2 := by
  have h₁ : W ≤ T^2 := by nlinarith
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul_left (q*(e+1)) ht) hP
  calc
    _ ≤ T^2 + q*(e+1)*T*(p*T) := by rw [← Nat.mul_assoc q]; exact Nat.add_le_add h₁ h₂
    _ = _ := by ring

private lemma before_boundary {r b h : ℕ} (hp : p.Prime) (hx : p^r ≤ x)
    (hb : x % p^r + 1 < p^b) (hbr : p^b ≤ p^r) (hd : p^b ∣ h) (hle : h ≤ x+1) :
    h ≤ x-x%p^r := by
  have hd' : p^b ∣ x-x%p^r := by
    have eq := Nat.div_add_mod x (p^r)
    rw [show x-x%p^r = p^r*(x/p^r) by omega]
    exact dvd_mul_of_dvd_left (pow_dvd_pow p ((pow_le_pow_iff_right₀ hp.one_lt).mp hbr)) _
  by_contra! hh
  have hd'' : p^b ∣ h-(x-x%p^r) := Nat.dvd_sub hd hd'
  have := Nat.le_of_dvd (by omega) hd''
  omega

private lemma borrow_bound {r h : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hx : p^r ≤ x)
    (hlo : h ≤ x-x%p^r) (hhi : x+1 ≤ h+(p^r-1))
    (hc : (p-1)*h + e*ds p (h-1) ≤ (p-1)*(x+1) + e*ds p x + W) :
    r ≤ (p+e)*(x+1-h) + W := by
  let i := x-x%p^r-h
  have hm : 0 ≤ x%p^r := Nat.zero_le _
  have ho : 0 < p^r := pow_pos hp.pos _
  have hi : i < p^r := by unfold i; omega
  have hs := borrow hp hx hi
  rw [show x-x%p^r-i=h by unfold i;omega] at hs
  have hx' : x%p^r < p^r := Nat.mod_lt x (pow_pos hp.pos _)
  rw [show ds p (h-1)+x%p^r+1+i=ds p (h-1)+(x+1-h) by unfold i;omega] at hs
  have h₁ := Nat.mul_le_mul_left e hs
  have h₂ : r ≤ e*((p-1)*r) :=
    (Nat.le_mul_of_pos_left r (show 0 < p-1 by have := hp.two_le;omega)).trans
      (Nat.le_mul_of_pos_left _ he)
  have hd : (p-1)*(x+1) = (p-1)*h+(p-1)*(x+1-h) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
  have he' := Nat.mul_le_mul_right (x+1-h) (Nat.sub_le p 1)
  nlinarith only [hc,hd,h₁,h₂,he']

/-- The deficit W accounts for the finite precision and also for the distance
from the first large coefficient to the last possible initial coefficient. -/
theorem gap_bound (hp : p.Prime) (he : 1 ≤ e)
    (hw : ∀ b : ℕ, ∃ h : ℕ, h ≤ x+1 ∧ p^b ∣ h ∧
      x+1 ≤ h+(W+q*((e+1)*(W+1))*p^b) ∧
      (0 < h → (p-1)*h + e*ds p (h-1) ≤ (p-1)*(x+1) + e*ds p x + W))
    (r : ℕ) (hr : x % (p ^ (r+1)) ≥ p ^ r) :
    r ≤ ((p+e+1)*(1+q*(e+1)*p)) * (x % (p^r)+W+2)^2 := by
  let T := x % (p^r)+W+2
  let D := (1+q*(e+1)*p)*T^2
  have hm : 0 ≤ x%p^r := Nat.zero_le _
  have ht : W+1 ≤ T := by dsimp [T];omega
  have hpow : T ≤ T^2 := by nlinarith
  have htd : T ≤ D := hpow.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hwd : W ≤ D := by omega
  have hx := hr.trans (Nat.mod_le _ _)
  let b := Nat.clog p (x%p^r+2)
  have hb : x%p^r+1 < p^b := Nat.le_pow_clog hp.one_lt _
  have hP : p^b ≤ p*T := by
    have hpos : 0 < b := Nat.clog_pos hp.one_lt (by omega)
    have hpred : p^b.pred < x%p^r+2 := Nat.pow_pred_clog_lt_self hp.one_lt (by omega)
    calc
      _ = p * p^b.pred := by rw [← pow_succ', show b.pred + 1 = b by exact Nat.succ_pred_eq_of_pos hpos]
      _ ≤ _ := Nat.mul_le_mul_left _ (by unfold T; omega)
  have hwD : W+q*((e+1)*(W+1))*p^b ≤ D := window_bound ht hP
  rw [Nat.mul_assoc]
  change r ≤ (p+e+1)*D
  by_cases ha : D < p^r
  · have hbr : p^b ≤ p^r := by
      by_contra! h
      have hrb := (pow_lt_pow_iff_right₀ hp.one_lt).mp h
      have hpred : p^b.pred < x%p^r+2 := Nat.pow_pred_clog_lt_self hp.one_lt (by omega)
      have hr' : p^r ≤ p^b.pred := Nat.pow_le_pow_right hp.pos (Nat.le_pred_of_lt hrb)
      unfold T at htd;omega
    obtain ⟨h,hle,hd,hhi,hc⟩ := hw b
    have hlo := before_boundary hp hx hb hbr hd hle
    have H := borrow_bound (W:=W) hp he hx hlo (by omega) (hc (by omega))
    rw [Nat.add_mul, one_mul]
    exact H.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) hwd)
  · have hr' := Nat.lt_two_pow_self (n:=r)
    have := Nat.pow_le_pow_left hp.two_le r
    exact le_trans (show r ≤ D by omega) (Nat.le_mul_of_pos_left _ (by omega))

end Expo.Third
