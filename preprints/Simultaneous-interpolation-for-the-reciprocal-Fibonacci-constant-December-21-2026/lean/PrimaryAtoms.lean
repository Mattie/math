module

public import PrimaryQuotient
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

noncomputable section
namespace FibonacciPrimary
open Finset Filter Topology MeasureScout MeasureScout.Density

private theorem fib_pre_pos (n : ℕ) : 0 < pre Nat.fib n :=
  pre_pos (fun _ h => Nat.fib_pos.mpr h) n

theorem pre_factorization_exists {n p : ℕ} :
    ∃ j ≤ n, (pre Nat.fib n).factorization p = (Nat.fib j).factorization p := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simp [pre]⟩
  | succ n ih =>
    obtain ⟨j,hj,he⟩ := ih
    rw [pre, Nat.factorization_lcm (fib_pre_pos _).ne' (Nat.fib_pos.mpr (Nat.succ_pos _)).ne',
      Finsupp.sup_apply]
    rcases le_total ((pre Nat.fib n).factorization p) ((Nat.fib (n+1)).factorization p) with h | h
    · exact ⟨n+1,le_rfl,max_eq_right h⟩
    · exact ⟨j, Nat.le_succ_of_le hj, (max_eq_left h).trans he⟩

theorem step_factorization {d p : ℕ} (hd : 0 < d) :
    (step Nat.fib d).factorization p =
      (Nat.fib d).factorization p - (pre Nat.fib (d-1)).factorization p := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  unfold step
  change (pre Nat.fib (d+1) / pre Nat.fib d).factorization p = _ - (pre Nat.fib d).factorization p
  rw [Nat.factorization_div, pre, Nat.factorization_lcm
    (fib_pre_pos _).ne' (Nat.fib_pos.mpr (Nat.succ_pos _)).ne']
  · simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.sup_apply]
    omega
  · exact Nat.dvd_lcm_left _ _

theorem old_prime_le {d p : ℕ} (hd : 0 < d)
    (hp : p ∈ (step Nat.fib d).primeFactors) (hold : p ∣ pre Nat.fib (d-1)) :
    p ≤ d := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  have he : (step Nat.fib d).factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp (by simpa using hp)
  by_contra! hbig
  have hf : p ∣ Nat.fib d := by
    apply Nat.dvd_of_factorization_pos
    rw [step_factorization hd] at he
    omega
  obtain ⟨j,hj,heq⟩ := pre_factorization_exists (n:=d-1) (p:=p)
  have hjp : 0 < j := by
    have hh := hp'.factorization_pos_of_dvd (fib_pre_pos (d-1)).ne' hold
    rw [heq] at hh
    by_contra! hzero
    have : j = 0 := by omega
    simp [this] at hh
  have hjf := hp'.factorization_pos_of_dvd (fib_pre_pos (d-1)).ne' hold
  rw [heq] at hjf
  have hpj : p ∣ Nat.fib j := Nat.dvd_of_factorization_pos hjf.ne'
  let k := Nat.gcd d j
  have hk : 0 < k := Nat.gcd_pos_of_pos_left _ hd
  have hkle : k ≤ d-1 := (Nat.gcd_le_right _ hjp).trans hj
  have hkd : k ∣ d := Nat.gcd_dvd_left _ _
  have hpk : p ∣ Nat.fib k := by
    dsimp [k]
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd hf hpj
  obtain ⟨m,hm⟩ := hkd
  have hmp : 0 < m := by
    by_contra! hh
    have : m = 0 := by omega
    simp [this] at hm
    omega
  have hmd : m ≤ d := by
    rw [hm]
    exact Nat.le_mul_of_pos_left m hk
  have hpm : ¬ p ∣ m := fun h => (not_le_of_gt hbig) ((Nat.le_of_dvd hmp h).trans hmd)
  have hsame : (Nat.fib d).factorization p = (Nat.fib k).factorization p := by
    rw [hm, Nat.mul_comm]
    exact fib_factorization_mul_index hp' hk hmp hpk hpm
  have hle := (Nat.factorization_le_iff_dvd (Nat.fib_pos.mpr hk).ne' (fib_pre_pos _).ne').mpr
    (pre_dvd Nat.fib hk hkle) p
  rw [step_factorization hd, hsame, Nat.sub_eq_zero_of_le hle] at he
  exact he rfl

def logWeight (p : ℕ) : ℝ := Real.log p / Real.log Real.goldenRatio

def weight (d p : ℕ) : ℝ := ((step Nat.fib d).factorization p : ℝ)*logWeight p

def newPrimes (d : ℕ) : Finset ℕ :=
  (step Nat.fib d).primeFactors.filter fun p => ¬ p ∣ pre Nat.fib (d-1)

def oldPrimes (d : ℕ) : Finset ℕ :=
  (step Nat.fib d).primeFactors.filter fun p => p ∣ pre Nat.fib (d-1)

def primaryPower (d : ℕ) : ℕ :=
  ∏ p ∈ newPrimes d, p^((step Nat.fib d).factorization p)

def primaryAtom (d : ℕ) : ℝ := ∑ p ∈ newPrimes d, weight d p
def oldAtom (d : ℕ) : ℝ := ∑ p ∈ oldPrimes d, weight d p

theorem weight_nonneg (d p : ℕ) : 0 ≤ weight d p := by
  by_cases hp : p = 0
  · simp [weight, logWeight,hp]
  unfold weight logWeight
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
  exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.log_nonneg hp')
    (Real.log_pos Real.one_lt_goldenRatio).le)

theorem atom_split (d : ℕ) : primaryAtom d + oldAtom d = atom d := by
  unfold primaryAtom oldAtom newPrimes oldPrimes atom lg weight logWeight
  rw [Rat.cast_natCast, Real.log_nat_eq_sum_factorization, Finsupp.sum, sum_div]
  simp only [Nat.support_factorization, mul_div_assoc]
  simpa only [not_not] using sum_filter_add_sum_filter_not (s := (step Nat.fib d).primeFactors)
    (fun p => ¬ p ∣ pre Nat.fib (d-1))
    (fun p => (↑((step Nat.fib d).factorization p):ℝ) * (Real.log p / Real.log Real.goldenRatio))

theorem primaryAtom_eq_log (d : ℕ) : primaryAtom d = lg (primaryPower d) := by
  unfold primaryAtom primaryPower lg weight logWeight
  push_cast
  rw [Real.log_prod, sum_div]
  · exact sum_congr rfl fun p _ => by rw [Real.log_pow, mul_div_assoc]
  · intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    exact pow_ne_zero _ (by exact_mod_cast hprime.ne_zero)

theorem new_exponent {d p : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d) :
    p.Prime ∧ p ∣ Nat.fib d ∧ (∀ j : ℕ, 0 < j → j < d → ¬ p ∣ Nat.fib j) ∧
      (step Nat.fib d).factorization p = (Nat.fib d).factorization p := by
  have hp' := mem_filter.mp hp
  have he : (step Nat.fib d).factorization p = (Nat.fib d).factorization p := by
    rw [step_factorization hd, Nat.factorization_eq_zero_of_not_dvd hp'.2, Nat.sub_zero]
  refine ⟨Nat.prime_of_mem_primeFactors hp'.1, ?_, ?_, he⟩
  · apply Nat.dvd_of_factorization_pos
    rw [← he]
    have hm : p ∈ (step Nat.fib d).factorization.support := hp'.1
    exact Finsupp.mem_support_iff.mp hm
  · intro j hj hjd hpj
    exact hp'.2 (hpj.trans (pre_dvd Nat.fib hj (by omega)))

end FibonacciPrimary
