module

public import Padic

@[expose] public section

/-! # The sharp logarithmic correction at a power of the residue characteristic

Two contributions to the derivatives cancel at L = p^a. Below L
the digits of a number near L have large sum. Above L the only
competitors of cost one have indices that are powers of p.
-/

noncomputable section

namespace Expo.Envelope

open Winner

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    {p a b e f : ℕ} {ρ : ℝ}

private lemma single_digit (hp : p.Prime) (k : ℕ) :
    (Nat.digits p (p ^ k)).sum = 1 := by
  induction k with
  | zero => simp [Nat.digits_of_lt p 1 Nat.one_ne_zero hp.one_lt]
  | succ i ih => rw [pow_succ,Weighted.digit_sum_mul_base hp,ih]

private lemma digit_pos (hp : p.Prime) {j : ℕ} (hj : 0 < j) :
    1 ≤ (Nat.digits p j).sum := by
  by_contra! h
  rcases Lower.small_digit hp j h.le with hz|⟨i,rfl⟩
  · omega
  · rw [single_digit hp] at h
    omega

private lemma before (hp : p.Prime) (hr : 0 < ρ) (hr1 : ρ < 1) (hba : b+2 ≤ a)
    {τ : ℝ} (ht : 0 < τ) (ht1 : τ < 1) (he : τ ^ e = ρ ^ (p-1))
    {j : ℕ} (hj : p ^ a - e * (a-b-2) ≤ j)
    (hs : (p-1) * (a-b) ≤ (Nat.digits p j).sum) :
    ρ ^ (Nat.digits p j).sum * τ ^ j < ρ * τ ^ (p ^ a) := by
  have hsub : (p-1) * (a-b) = (p-1)*2 + (p-1)*(a-b-2) := by
    rw [← Nat.left_distrib,show 2 + (a-b-2) = a-b by omega]
  have htau : τ ^ (e*(a-b-2)+j) ≤ τ ^ (p ^ a) :=
    pow_le_pow_of_le_one ht.le ht1.le (by omega)
  have hrho : ρ ^ ((p-1)*2) < ρ := by
    simpa using (pow_lt_pow_right_of_lt_one₀ hr hr1
      (show 1 < (p-1)*2 by have := hp.two_le; omega))
  calc
    _ ≤ ρ ^ ((p-1)*(a-b)) * τ ^ j :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr.le hr1.le hs) (pow_pos ht _).le
    _ = ρ ^ ((p-1)*2) * τ ^ (e*(a-b-2)+j) := by
      rw [hsub,pow_add,mul_assoc,pow_add, pow_mul ρ (p-1) (a-b-2),← he,← pow_mul]
    _ ≤ ρ ^ ((p-1)*2) * τ ^ (p ^ a) := mul_le_mul_of_nonneg_left htau (pow_pos hr _).le
    _ < _ := mul_lt_mul_of_pos_right hrho (pow_pos ht _)

theorem peak (hp : p.Prime) (hr : 0 < ρ) (hr1 : ρ < 1)
    (hba : b+2 ≤ a) (hf : 1 ≤ f)
    (hs : ∀ j : ℕ, p ^ a - e * (a-b-2) ≤ j → j < p ^ a →
      (p-1) * (a-b) ≤ (Nat.digits p j).sum)
    (t : K) (ht : 0 < ‖t‖) (ht1 : ‖t‖ < 1) (he : ‖t‖ ^ e = ρ ^ (p-1))
    (A B : ℕ → K) (hA : ∀ j, A j = if j < p ^ a - e * (a-b-2) then 0
      else t ^ (p ^ a) * B j - B (p ^ a) * t ^ j)
    (hB : ∀ j, ‖B j‖ ≤ 1)
    (hz : ∀ i : ℕ, a < i → i < a+f → B (p ^ i) = 0)
    (hM : ‖B (p ^ (a+f))‖ = 1) : Wins p ρ A (p ^ (a+f)) := by
  let L := p ^ a
  let M := p ^ (a+f)
  have hlt : L < M := (pow_lt_pow_iff_right₀ hp.one_lt).mpr (by omega)
  have hL : 0 < L := Nat.pow_pos hp.pos
  have hsmall (j : ℕ) :
      ‖A j‖ ≤ max (‖t‖ ^ L) (‖t‖ ^ j) := by
    rw [hA]
    split
    · rw [norm_zero]
      exact (pow_pos ht _).le.trans (le_max_left _ _)
    rw [sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_neg,norm_mul,norm_mul,norm_pow,norm_pow]
    exact max_le_max (mul_le_of_le_one_right (pow_pos ht _).le (hB j))
      (mul_le_of_le_one_left (pow_pos ht _).le (hB _))
  have hlarge (j : ℕ) (hj : L < j) : ‖A j‖ ≤ ‖t‖ ^ L := by
    exact (hsmall j).trans (max_le le_rfl (pow_le_pow_of_le_one ht.le ht1.le hj.le))
  have hu : ‖A M‖ = ‖t‖ ^ L := by
    have h1 : ‖t ^ L * B M‖ = ‖t‖ ^ L := by rw [norm_mul,norm_pow,hM,mul_one]
    have h2 : ‖-(B L * t ^ M)‖ < ‖t ^ L * B M‖ := by
      rw [norm_neg,norm_mul,norm_pow,h1]
      exact (mul_le_of_le_one_left (pow_pos ht _).le (hB _)).trans_lt
        (pow_lt_pow_right_of_lt_one₀ ht ht1 hlt)
    rw [hA,ite_eq_right (not_lt_of_ge ((Nat.sub_le _ _).trans hlt.le)),sub_eq_add_neg,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h2.ne',max_eq_left h2.le,h1]
  have hw : weight p ρ A M = ρ * ‖t‖ ^ L := by
    rw [weight,hu,show (Nat.digits p M).sum = 1 from single_digit hp _,pow_one]
  have hpos : 0 < ρ * ‖t‖ ^ L := mul_pos hr (pow_pos ht L)
  have hlow (j : ℕ) (hj : j < M) : weight p ρ A j < weight p ρ A M := by
    rw [hw,weight]
    rcases lt_trichotomy j L with h | rfl | h
    · by_cases hk : j < L - e*(a-b-2)
      · rw [hA,ite_eq_left hk,norm_zero,mul_zero]
        exact hpos
      have hn : ‖A j‖ ≤ ‖t‖ ^ j :=
        (hsmall j).trans (max_le (pow_le_pow_of_le_one ht.le ht1.le h.le) le_rfl)
      exact (mul_le_mul_of_nonneg_left hn (pow_pos hr _).le).trans_lt
        (before hp hr hr1 hba ht ht1 he (le_of_not_gt hk) (hs j (le_of_not_gt hk) h))
    · rw [hA,ite_eq_right (not_lt_of_ge (Nat.sub_le _ _)),mul_comm (t ^ (p ^ a)),sub_self,norm_zero,mul_zero]
      exact hpos
    · by_cases hd : (Nat.digits p j).sum ≤ 1
      · rcases Lower.small_digit hp j hd with h0|⟨i,rfl⟩
        · omega
        have hi := (pow_lt_pow_iff_right₀ hp.one_lt).mp h
        have hi' := (pow_lt_pow_iff_right₀ hp.one_lt).mp hj
        rw [hA,ite_eq_right (not_lt_of_ge ((Nat.sub_le _ _).trans h.le)),hz i hi hi',mul_zero,
          zero_sub,norm_neg,norm_mul,norm_pow,single_digit hp,pow_one]
        exact mul_lt_mul_of_pos_left
          ((mul_le_of_le_one_left (pow_pos ht _).le (hB _)).trans_lt
            (pow_lt_pow_right_of_lt_one₀ ht ht1 h)) hr
      have hρ : ρ ^ (Nat.digits p j).sum < ρ := by
        simpa using pow_lt_pow_right_of_lt_one₀ hr hr1 (lt_of_not_ge hd)
      exact (mul_le_mul_of_nonneg_left (hlarge j h) (pow_pos hr _).le).trans_lt
        (mul_lt_mul_of_pos_right hρ (pow_pos ht _))
  refine ⟨norm_pos_iff.mp (by rw [hu];exact pow_pos ht _), hlow, fun j => ?_⟩
  rcases lt_or_ge j M with h | h
  · exact (hlow j h).le
  · change weight p ρ A j ≤ weight p ρ A M
    rw [hw,weight]
    have hρ : ρ ^ (Nat.digits p j).sum ≤ ρ := by
      simpa using pow_le_pow_of_le_one hr.le hr1.le (digit_pos hp (hL.trans_le (hlt.le.trans h)))
    exact mul_le_mul hρ (hlarge j (hlt.trans_le h)) (norm_nonneg _) hr.le

end Expo.Envelope

end
