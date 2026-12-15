module

public import FieldBound

@[expose] public section

/-!
# A lower bound from an exact digit condition

We use the prescribed rows of the fixed-field example. The comparison below
the cancelled row uses the digit sum of the distance from that row.
Raising both weights to the ramification index keeps the exponents integral.
-/

noncomputable section

namespace Expo.Third

open Winner PadicDisk

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    {p a k e f : ℕ} {ρ : ℝ}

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

private lemma full_digits (hp : p.Prime) (k : ℕ) : (Nat.digits p (p ^ k - 1)).sum = (p - 1) * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp' := hp.one_lt
    have hstep : p ^ (k + 1) - 1 = (p - 1) + p * (p ^ k - 1) := by
      rw [pow_succ', Nat.mul_sub, mul_one]
      have := Nat.le_mul_of_pos_right p (pow_pos hp.pos k)
      omega
    rw [hstep, Nat.digits_add p hp' _ _ (by omega) (Or.inl (by omega)),
      List.sum_cons, ih, Nat.mul_succ, add_comm]

private lemma before (hp : p.Prime) (hr : 0 < ρ) (hr1 : ρ < 1)
    {τ : ℝ} (ht : 0 < τ) (he : τ ^ e = ρ ^ (p-1))
    (hk : k < p ^ a)
    (hs : ∀ h : ℕ, 1 ≤ h → h ≤ k →
      (p-1)*h + e*(1+(Nat.digits p (h-1)).sum) < e*(p-1)*a)
    {j : ℕ} (hlo : p ^ a - k ≤ j) (hhi : j < p ^ a) :
    ρ ^ (Nat.digits p j).sum * τ ^ j < ρ * τ ^ (p ^ a) := by
  let h := p ^ a - j
  have hh : 1 ≤ h := Nat.sub_pos_of_lt hhi
  have hjk : p ^ a ≤ j + k :=
    (Nat.sub_add_cancel hk.le).symm.le.trans (Nat.add_le_add hlo (Nat.le_refl k))
  have hcost := hs h hh (by omega)
  have hd := Weighted.digit_sum_add_le hp j (h-1)
  rw [show j + (h-1) = p ^ a - 1 by omega, full_digits hp] at hd
  have hmul := Nat.mul_le_mul_left e hd
  rw [Nat.mul_add] at hmul
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc e (p-1) a] at hcost
  have hstrict : e + (p-1)*h < e * (Nat.digits p j).sum := by omega
  have hcomp : ρ ^ (Nat.digits p j).sum < ρ * τ ^ h := by
    by_contra! hn
    have hc := pow_le_pow_left₀ (mul_nonneg hr.le (pow_pos ht h).le) hn e
    rw [mul_pow, pow_right_comm τ h e, he, ← pow_mul, ← pow_add, ← pow_mul,
      Nat.mul_comm (Nat.digits p j).sum e] at hc
    exact (not_le_of_gt (pow_lt_pow_right_of_lt_one₀ hr hr1 hstrict)) hc
  calc
    _ < (ρ * τ ^ h) * τ ^ j := mul_lt_mul_of_pos_right hcomp (pow_pos ht j)
    _ = _ := by rw [mul_assoc, ← pow_add, show h + j = p ^ a by omega]

private theorem peak (hp : p.Prime) (hr : 0 < ρ) (hr1 : ρ < 1)
    (hk : k < p ^ a) (hf : 1 ≤ f)
    (hs : ∀ h : ℕ, 1 ≤ h → h ≤ k →
      (p-1)*h + e*(1+(Nat.digits p (h-1)).sum) < e*(p-1)*a)
    (t : K) (ht : 0 < ‖t‖) (ht1 : ‖t‖ < 1) (he : ‖t‖ ^ e = ρ ^ (p-1))
    (A B : ℕ → K) (hA : ∀ j, A j = if j < p ^ a - k then 0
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
    · by_cases hcut : j < L - k
      · rw [hA,ite_eq_left hcut,norm_zero,mul_zero]
        exact hpos
      have hn : ‖A j‖ ≤ ‖t‖ ^ j :=
        (hsmall j).trans (max_le (pow_le_pow_of_le_one ht.le ht1.le h.le) le_rfl)
      exact (mul_le_mul_of_nonneg_left hn (pow_pos hr _).le).trans_lt
        (before hp hr hr1 ht he hk hs (le_of_not_gt hcut) h)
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

/-- The prescribed residue orbit gives a count at the next residue-field power
whenever the strict digit inequalities hold through the requested saving. -/
theorem example_lower {p e f : ℕ} [Fact p.Prime] (E : IntermediateField ℚ_[p] ℂ_[p])
    (hf : 1 ≤ f) (t u : ℂ_[p]) (ht : t ∈ E) (ht1 : ‖t‖ < 1)
    (hpow : ‖t‖ ^ e = ‖(p : ℂ_[p])‖) (he : 1 ≤ e)
    (hu : u ∈ E) (hi : ‖u‖ ≤ 1)
    (horb : ∀ i < f-1, ‖u ^ (p ^ (f-1)) - u ^ (p ^ i)‖ = 1)
    (a k : ℕ) (hk : k < p ^ a)
    (hs : ∀ h : ℕ, 1 ≤ h → h ≤ k →
      (p-1)*h + e*(1+(Nat.digits p (h-1)).sum) < e*(p-1)*a) :
    p ^ (a+f) ∈ counts ℂ_[p] (radius p) (p ^ a - k + f + 1) (fun x => x ∈ E) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hr,hr1,hrad⟩ := radius_spec p
  have ht0 : 0 < ‖t‖ := by
    have hv : 0 < ‖t‖ ^ e := by rw [hpow, ← hrad]; exact pow_pos hr _
    exact lt_of_le_of_ne (norm_nonneg _) (by
      intro hh
      rw [← hh,zero_pow (show e ≠ 0 by omega)] at hv
      exact lt_irrefl _ hv)
  obtain ⟨U,d,x,w,B,hd,hx,hA,hB,hz,hM⟩ :=
    Envelope.example_rows p f a (p ^ a - k) hf E t u ht ht1 hu hi horb
  have h := peak hp hr hr1 hk hf hs t ht0 ht1 (hpow.trans hrad.symm) _ B hA hB hz hM
  exact ⟨U,d,x,w,hd,hx,⟨_,h.1⟩,(h.count hp hr hr1 hrad).1⟩

end Expo.Third

end
