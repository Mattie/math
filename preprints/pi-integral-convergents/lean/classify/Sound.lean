module

public import classify.Process

@[expose] public section

noncomputable section
namespace PiSmall
open Polynomial Real

theorem scale_of_choose (m a B y : ℕ) (he : y * ((a+B+1) * (a+B).choose B) = m) :
    Scale m a B y := by
  unfold Scale
  rw [Nat.factorial_succ, ← Nat.add_choose_mul_factorial_mul_factorial a B, ← he]
  push_cast
  ring

theorem odd_scale (m k : ℕ)
    (he : m % ((2*k+3+1)*((2*k+3)*(2*k+3-1)/2)) = 0) :
    Scale m (2*k+1) 2 (m / ((2*k+3+1)*((2*k+3)*(2*k+3-1)/2))) ∧ m%(2*k+2)=0 := by
  have h : (2*k+3+1)*((2*k+3)*(2*k+3-1)/2) = (2*k+3+1)*(2*k+3)*(k+1) := by
    rw [show 2*k+3-1=(k+1)*2 by omega, ← mul_assoc (2*k+3), Nat.mul_div_cancel _ (by decide : 0 < 2)]
    ring
  have h' : (2*k+2) ∣ (2*k+3+1)*((2*k+3)*(2*k+3-1)/2) :=
    ⟨(k+2)*(2*k+3), by rw [h]; ring⟩
  refine ⟨scale_of_choose _ _ _ _ ?_, Nat.mod_eq_zero_of_dvd (h'.trans (Nat.dvd_of_mod_eq_zero he))⟩
  rw [show 2*k+1+2=2*k+3 by omega, Nat.choose_two_right]
  exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero he)


theorem factor_bound {m B p x z : ℕ} (hm : 0 < m) (hz : z ∣ p*x)
    (h : Nat.gcd (p*x%m) m ≤ B) : Nat.gcd z m ≤ B := by
  apply le_trans _ h
  apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hm)
  exact Nat.dvd_gcd ((Nat.dvd_mod_iff (Nat.gcd_dvd_right z m)).2
    ((Nat.gcd_dvd_left z m).trans hz)) (Nat.gcd_dvd_right z m)

theorem scaled_bound {m B d x : ℕ} (hm : 0 < m) (hd : 0 < d) (hdm : m ∣ d)
    (h : Nat.gcd x m ≤ B) : Nat.gcd (4*x) d ≤ 4*B*(d/m) := by
  apply le_trans _ (Nat.mul_le_mul_right (d/m) (Nat.mul_le_mul_left 4 h))
  have hp : 0 < d/m := Nat.div_pos (Nat.le_of_dvd hd hdm) hm
  apply Nat.le_of_dvd (by have := Nat.gcd_pos_of_pos_right x hm; positivity)
  rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_right]
  apply Nat.dvd_gcd
  · exact (Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ _)
  · rw [mul_assoc, Nat.mul_div_cancel' hdm]
    exact (Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _)

theorem batch_sound {n m B k p a d y : ℕ} {t : ℤ}
    (hm : 0 < m) (hd : 0 < d) (hdm : m ∣ d)
    (h : batch n m B k p a d y t = true) :
    Nat.gcd p m ≤ B ∧ loop n k a d y t = true := by
  induction k generalizing p a d y t with
  | zero => exact ⟨of_decide_eq_true h, rfl⟩
  | succ k ih =>
    rw [batch, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [loop, Bool.and_eq_true, decide_eq_true_eq]
    suffices Nat.gcd (p*t.natAbs%m) m ≤ B ∧ _ by
      exact ⟨factor_bound hm (dvd_mul_right _ _) this.1,
        lt_of_le_of_lt (Nat.pow_le_pow_left (scaled_bound hm hd hdm
          (factor_bound hm (dvd_mul_left _ _) this.1)) 2) h.1.1, this.2⟩
    by_cases ha : a < 4
    · have he : a/4 = 0 := by omega
      exact ⟨by simpa [he] using h.1.2, by simp [ha]⟩
    · have ht := h.2
      simp only [ha, ite_false, Bool.and_eq_true] at ht ⊢
      have hi := ih (by positivity : 0 < 4*d) (hdm.trans (dvd_mul_left _ _)) ht.2
      refine ⟨?_, ht.1, hi.2⟩
      by_cases hc : a/4 % (n/12) == 0
      · simpa [hc] using h.1.2
      · simpa [hc] using hi.1

theorem run_sound {n m k a d y : ℕ} {t : ℤ}
    (hm : 0 < m) (hd : 0 < d) (hdm : m ∣ d)
    (h : run n m k a d y t = true) : loop n k a d y t = true := by
  unfold run at h
  split at h
  · exact h
  · exact (batch_sound hm hd hdm h).2

theorem test_sound {m n A b : ℕ} {S : ℤ[X]} {c : ℤ}
    (hn : 12 ≤ n) (hn' : n = A+2*b)
    (eq : X^A * (1-X)^(2*b) = (1+X^2)*S + C c)
    (hm : 0 < m) (h : test n m = true) :
    let r := PiFractions.fraction (A+2*b) S.coeff c
    1 < (r.den:ℝ)^2 * |π - (r:ℝ)| := by
  have hp := PiDyadicParity.parity_of_identity S c eq
  unfold test at h
  dsimp only at h
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  by_cases he : n%2 = 0
  · simp only [he, beq_self_eq_true, ite_true, mul_zero, Nat.sub_zero] at h
    have hv : Valid m n 0 (axis m (n/2)) := by
      simpa only [show 2*(n/2)=n by omega] using even_start m (n/2) h.1.1
    have hy : Scale m n 0 (m/(n+1)) := by
      apply scale_of_choose
      rw [Nat.add_zero, Nat.choose_zero_right, mul_one]
      exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.1.2)
    exact process hm (by omega) hn' eq _ n 0 _ _ _ (by omega) (by omega) (by omega)
      (by simp) hv hy (run_sound hm hm (dvd_refl m) h.2)
  · obtain ⟨k,rfl⟩ : ∃ k, n=2*k+3 := ⟨n/2-1, by omega⟩
    simp only [show (2*k+3)%2=1 by omega, show (2*k+3)/2=k+1 by omega,
      show 2*k+3-1=2*k+2 by omega, show 2*k+3-2*1=2*k+1 by omega,
      show ((1:ℕ) == 0) = false by decide, Bool.false_eq_true, ite_false] at h
    obtain ⟨hy,hd⟩ := odd_scale m k h.1.2
    exact process hm (by omega) hn' eq _ (2*k+1) 1 _ _ _ (by omega) (by omega)
      (by omega) (by ring) (odd_start m k hd h.1.1) hy
      (run_sound hm (by positivity : 0 < 2*m) (dvd_mul_left _ _) h.2)

end PiSmall
