module

public import classify.Jump

@[expose] public section

noncomputable section
namespace PiSmall
open PiIntegral Polynomial Real

theorem process {n m A B : ℕ} {S : ℤ[X]} {c : ℤ}
    (hm : 0 < m) (hn : 0 < n) (hn' : n = A+2*B)
    (he : X^A * (1-X)^(2*B) = (1+X^2)*S + C c)
    (k a b d y : ℕ) (t : ℤ)
    (ha : A ≤ a) (hl : n = a+2*b) (hk : a < 4*k)
    (hd : d = m*2^b) (hv : Valid m a (2*b) t) (hy : Scale m a (2*b) y)
    (h : loop n k a d y t = true) :
    let r := PiFractions.fraction (A+2*B) S.coeff c
    1 < (r.den:ℝ)^2 * |π - (r:ℝ)| := by
  induction k generalizing a b d y t with
  | zero => omega
  | succ k ih =>
    rw [loop, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases heq : A = a
    · have hbe : B = b := by omega
      subst a b
      exact single hm (by omega) hd hv hy h.1 he
    have h4 : A + 4 ≤ a := by
      obtain ⟨T,z,ht,_⟩ := hv
      have hp := PiDyadicParity.parity_of_identity S c he
      have hp' := PiDyadicParity.parity_of_identity T z ht
      omega
    obtain ⟨x,hx⟩ : ∃ x, a = x+4 := ⟨a-4, by omega⟩
    subst a
    have ht := h.2
    rw [ite_eq_right (by omega : ¬ x+4 < 4)] at ht
    dsimp only at ht
    rw [show n-(x+4) = 2*b by omega, show x+4-4 = x by omega,
      Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at ht
    have j := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ht.1.1)
    have f := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ht.1.2)
    rw [hl] at j
    rw [hl] at ht ih
    refine ih x (b+2) _ _ _ (by omega) (by omega) (by omega) ?_ ?_ ?_ ht.2
    · rw [hd, pow_add]; ring
    · rw [show 2*(b+2) = 2*b+4 by omega]
      apply valid_step hv hy
      exact j
    · rw [show 2*(b+2) = 2*b+4 by omega]
      exact scale_step hy f

theorem J_axis (a : ℕ) : ((a:ℝ)+1) * (J a 0 + J (a+2) 0) = 1 := by
  have h := J_A a 0
  simp only [Nat.add_zero, Nat.factorial_zero, Nat.cast_one, mul_one, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add] at h
  apply mul_right_cancel₀ (by exact_mod_cast (Nat.factorial_pos a).ne' : (a.factorial:ℝ) ≠ 0)
  linear_combination h

theorem quo {m n : ℕ} (h : m%n = 0) : ((m/n:ℕ):ℝ) * n = m := by
  exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)

theorem even_start (m k : ℕ) (h : axisOK m k = true) : Valid m (2*k) 0 (axis m k) := by
  induction k with
  | zero => exact ⟨0,1,by simp,by simp [axis]⟩
  | succ k ih =>
    rw [axisOK, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨S,c,he,ht⟩ := ih h.2
    refine ⟨X^(2*k)-S,-c,?_,?_⟩
    · rw [mul_add,mul_one,pow_add,map_neg,pow_zero,mul_one]
      rw [pow_zero,mul_one] at he
      linear_combination -he
    · rw [axis, Int.cast_sub, Int.cast_natCast, ht, mul_add, mul_one, Int.cast_neg]
      have hq := quo h.1
      rw [Nat.cast_add,Nat.cast_one] at hq
      linear_combination -((m/(2*k+1):ℕ):ℝ)*J_axis (2*k) +
        (J (2*k) 0 + J (2*k+2) 0)*hq

theorem odd_start (m k : ℕ) (hdiv : m%(2*k+2)=0) (h : axisOK m (k+1) = true) :
    Valid m (2*k+1) 2 (((m/(2*k+2):ℕ):ℤ) - 2*axis m (k+1)) := by
  obtain ⟨S,c,he,ht⟩ := even_start m (k+1) h
  refine ⟨X^(2*k+1)-2*S,-2*c,?_,?_⟩
  · rw [pow_zero, mul_one, mul_add, mul_one, pow_add] at he
    rw [pow_add, pow_one, map_mul, map_neg, map_ofNat]
    linear_combination -2*he
  · rw [mul_add, mul_one] at ht
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
    rw [ht, J_B _ 1, J_B _ 0, J_B _ 0]
    have hq := quo hdiv
    rw [show 2*k+2 = 2*k+1+1 by omega, Nat.cast_succ] at hq
    linear_combination -((m/(2*k+2):ℕ):ℝ)*J_axis (2*k+1) +
      (J (2*k+1) 0 + J (2*k+1+2) 0)*hq

end PiSmall
