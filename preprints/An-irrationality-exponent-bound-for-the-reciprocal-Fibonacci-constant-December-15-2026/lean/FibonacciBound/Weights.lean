module

public import FibonacciBound.Chart
public import FibonacciBound.Divisor

@[expose] public section

/- Connecting the rational interpolation coefficients to the lcm savings. -/
set_option autoImplicit false
open Finset
namespace MeasureScout

def factU (u : ℕ → ℕ) (m : ℕ) := ∏ i ∈ range m, u (i+1)

theorem factU_steps (u : ℕ → ℕ) (hp : ∀ i, 0 < i → 0 < u i)
    (hg : ∀ i j, 0 < i → 0 < j → Nat.gcd (u i) (u j) = u (Nat.gcd i j))
    {m N : ℕ} (hm : m ≤ N) :
    factU u m = ∏ d ∈ Ioc 0 N, (step u d)^(m/d) := by
  unfold factU
  have he (i : ℕ) (hi : i ∈ range m) :
      u (i+1) = ∏ d ∈ Ioc 0 N, if d ∣ (i+1) then step u d else 1 := by
    have he' : (Ioc 0 N).filter (· ∣ i+1) = (i+1).divisors := by
      ext d
      simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
      have hi' := mem_range.mp hi
      exact ⟨fun h => ⟨h.2,by omega⟩, fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega), (Nat.le_of_dvd (by omega) h.1).trans (by omega)⟩,h.1⟩⟩
    rw [reconstruction u hp hg (i+1) (by omega), ← he', prod_filter]
  rw [Finset.prod_congr rfl he, Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro d _
  rw [← Finset.prod_filter, prod_const, Nat.card_multiples]

def ff := factU Nat.fib

theorem ff_pos (m : ℕ) : 0 < ff m := by
  unfold ff factU
  exact Finset.prod_pos (fun i _ => Nat.fib_pos.mpr (Nat.succ_pos _))

theorem ff_steps {m N : ℕ} (hm : m ≤ N) :
    ff m = ∏ d ∈ Ioc 0 N, (step Nat.fib d)^(m/d) :=
  factU_steps Nat.fib (fun _ h => Nat.fib_pos.mpr h) (fun i j _ _ => (Nat.fib_gcd i j).symm) hm

instance (n d : ℕ) : Decidable (good n d) := by unfold good; infer_instance

def gain (n : ℕ) := ∏ d ∈ Ioc 0 (14*n), step Nat.fib d ^ (if good n d then 1 else 0 : ℕ)

private theorem gain_filter (n : ℕ) : gain n = ∏ d ∈ (Ioc 0 (14*n)).filter (good n), step Nat.fib d := by
  rw [gain, prod_filter]
  exact Finset.prod_congr rfl (fun d _ => by by_cases h : good n d <;> simp [h])

theorem gain_dvd (n : ℕ) : gain n ∣ pre Nat.fib (8*n) := by
  have he : (Ioc 0 (14*n)).filter (good n) = (Ioc 0 (8*n)).filter (good n) := by
    ext d
    simp only [mem_filter, mem_Ioc, good]
    omega
  rw [gain_filter, he, ← step_product]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

theorem gain_pos (n : ℕ) : 0 < gain n :=
  Nat.pos_of_dvd_of_pos (gain_dvd n) (pre_pos (fun _ h => Nat.fib_pos.mpr h) _)


/-- Only four prefix lcm values enter this saving. -/
theorem gain_panels (n : ℕ) :
    pre Nat.fib (6*n) * pre Nat.fib (3*n) * gain n =
      pre Nat.fib (7*n) * pre Nat.fib (7*n/2) := by
  have he : (Ioc 0 (14*n)).filter (good n) = Ioc (6*n) (7*n) ∪ Ioc (3*n) (7*n/2) := by
    ext d
    simp only [mem_filter, mem_Ioc, good, mem_union]
    omega
  have hd : Disjoint (Ioc (6*n) (7*n)) (Ioc (3*n) (7*n/2)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨a,b⟩ := mem_Ioc.mp hi
    obtain ⟨c,d⟩ := mem_Ioc.mp hj
    omega
  rw [gain_filter, he, Finset.prod_union hd, ← step_product, ← step_product, ← step_product,
      ← step_product, mul_mul_mul_comm, Finset.prod_Ioc_consecutive _ (by omega) (by omega),
      Finset.prod_Ioc_consecutive _ (by omega) (by omega)]


def top (n k : ℕ) := ff (14*n-k)*ff (7*n)
def bot (n k : ℕ) := ff (6*n)*ff (8*n-k)*ff k*ff (7*n-k)

theorem bot_pos (n k : ℕ) : 0 < bot n k := by
  unfold bot
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (ff_pos _) (ff_pos _)) (ff_pos _)) (ff_pos _)

theorem gain_divides {n k : ℕ} (hk : k ≤ 7*n) : bot n k * gain n ∣ top n k := by
  unfold bot top gain
  rw [ff_steps (m := 6*n) (N := 14*n) (by omega),
      ff_steps (m := 8*n-k) (N := 14*n) (by omega),
      ff_steps (m := k) (N := 14*n) (by omega),
      ff_steps (m := 7*n-k) (N := 14*n) (by omega),
      ff_steps (m := 14*n-k) (N := 14*n) (by omega),
      ff_steps (m := 7*n) (N := 14*n) (by omega)]
  simp only [← prod_mul_distrib, ← pow_add]
  refine Finset.prod_dvd_prod_of_dvd _ _ ?_
  intro d _
  apply Nat.pow_dvd_pow
  by_cases h : good n d
  · simpa [h] using weight_carry h hk
  · have h₁ : 6*n/d + (8*n-k)/d ≤ (14*n-k)/d := by
      rw [show 14*n-k = 6*n+(8*n-k) by omega]
      exact Nat.div_add_div_le_add_div
    have h₂ : k/d + (7*n-k)/d ≤ (7*n)/d := by
      have h' := Nat.div_add_div_le_add_div (x := k) (y := 7*n-k) (z := d)
      rwa [Nat.add_sub_of_le hk] at h'
    rw [ite_eq_right h]
    omega

theorem cast_ff (m : ℕ) : (ff m : ℚ) = ∏ i ∈ range m, F (i+1) := by
  simp [ff, factU, F, Nat.cast_prod]

theorem det_abs {i j : ℕ} (h : i < j) : |det i j| = F (j-i) := by
  rw [det_pos_gap h.le, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (Fpos (by omega))]

theorem dets_lt (k : ℕ) :
    ∏ i ∈ range k, |det i k| = (ff k : ℚ) := by
  rw [cast_ff, ← Finset.prod_range_reflect (fun i => F (i+1)) k]
  refine Finset.prod_congr rfl ?_
  intro i hi
  have his := mem_range.mp hi
  rw [det_abs his, show k - 1 - i + 1 = k-i by omega]

theorem dets_gt (k b : ℕ) :
    ∏ i ∈ Ioc k b, |det i k| = (ff (b-k) : ℚ) := by
  rw [cast_ff]
  refine Finset.prod_bij (fun i _ => i-k-1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_range]
    obtain ⟨l,r⟩ := mem_Ioc.mp hi
    omega
  · intro i hi j hj he
    obtain ⟨l,r⟩ := mem_Ioc.mp hi
    obtain ⟨s,t⟩ := mem_Ioc.mp hj
    omega
  · intro i hi
    have := mem_range.mp hi
    exact ⟨i+k+1, mem_Ioc.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro i hi
    have hk := (mem_Ioc.mp hi).1
    rw [det_rev, abs_neg, det_abs hk, show i-k-1+1=i-k by omega]

theorem dets_erase {k c : ℕ} (hk : k ≤ c) :
    |∏ i ∈ (range (c+1)).erase k, det i k| = (ff k : ℚ) * ff (c-k) := by
  have hu : (range (c+1)).erase k = range k ∪ Ioc k c := by
    ext i
    simp only [mem_erase, mem_range, mem_union, mem_Ioc]
    omega
  have hd : Disjoint (range k) (Ioc k c) := Finset.disjoint_left.mpr (by
    intro i hi hi'
    exact (mem_range.mp hi).asymm (mem_Ioc.mp hi').1)
  rw [abs_prod, hu, Finset.prod_union hd, dets_lt, dets_gt]

theorem hom_abs (h a : ℕ) {k L : ℕ} (hk : k ≤ L) :
    |hom h (Ioc L (L+a)) k| = (ff (L+a-k) : ℚ) / ff (L-k) := by
  have hn : (ff (L-k) : ℚ) ≠ 0 := by exact_mod_cast (ff_pos _).ne'
  simp only [hom, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_prod]
  rw [eq_div_iff hn, ← dets_gt, ← dets_gt, mul_comm,
      Finset.prod_Ioc_consecutive _ hk (by omega)]

/-- Include the Cassini sign from 1/det(k,m) in the weight. -/
def weight (n k : ℕ) : ℚ :=
  (ff (7*n) : ℚ) / ff (6*n) *
    (hom (n/2) (Ioc (8*n) (14*n)) k / ∏ i ∈ (range (7*n+1)).erase k, det i k) *
    (-1 : ℚ)^k

theorem weight_abs {n k : ℕ} (hk : k ≤ 7*n) :
    |weight n k| = (top n k : ℚ) / bot n k := by
  have H := hom_abs (n/2) (6*n) (show k ≤ 8*n by omega)
  rw [show 8*n+6*n=14*n by omega] at H
  rw [weight, abs_mul, abs_mul, abs_div, abs_div, H, dets_erase hk, abs_pow, abs_neg, abs_one,
    one_pow, mul_one, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
  simp only [top, bot, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
  ring

theorem reduced_integer {n k : ℕ} (hk : k ≤ 7*n) :
    ∃ w : ℤ, weight n k = (gain n : ℚ) * w := by
  obtain ⟨d,he⟩ := gain_divides hk
  have hd : |weight n k| = (gain n : ℚ) * d := by
    rw [weight_abs hk, he, Nat.cast_mul, Nat.cast_mul]
    have hb : (bot n k : ℚ) ≠ 0 := by exact_mod_cast (bot_pos n k).ne'
    field_simp
  rcases le_total 0 (weight n k) with h|h
  · exact ⟨d,by simpa [abs_of_nonneg h] using hd⟩
  · refine ⟨-(d:ℤ), ?_⟩
    rw [abs_of_nonpos h] at hd
    push_cast
    rw [mul_neg, ← hd, neg_neg]

theorem reduced_tail {n k j : ℕ} (hk : k ≤ 7*n) (hj : 0 < j) (hjk : j ≤ 8*n-k) :
    ∃ z : ℤ, (pre Nat.fib (8*n) : ℚ) / gain n * weight n k / F j = z := by
  obtain ⟨w,hw⟩ := reduced_integer hk
  obtain ⟨t,ht⟩ := pre_dvd Nat.fib hj (show j ≤ 8*n by omega)
  refine ⟨t*w, ?_⟩
  have hg : (gain n : ℚ) ≠ 0 := by exact_mod_cast (gain_pos _).ne'
  have hi := (Fpos hj).ne'
  rw [ht, hw, Nat.cast_mul, ← show F j = (Nat.fib j : ℚ) from rfl]
  push_cast
  field_simp

/-- This is the centered rational sum before clearing the finite tails.
    Its numerator vanishes on all 6n consecutive prescribed points. -/
theorem weight_sum {n m : ℕ} (hn : 2 ∣ n) (hm : 8*n < m) :
    (∑ k ∈ range (7*n+1), weight n k / F (m-k)) =
      (ff (7*n) : ℚ) / ff (6*n) *
      (hom (n/2) (Ioc (8*n) (14*n)) m / ∏ i ∈ range (7*n+1), det i m) := by
  have H := range_expansion (n/2) (6*n) (8*n) (7*n) m (by omega) (by omega) hm
  rw [show 8*n+6*n=14*n by omega] at H
  rw [H, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hl := mem_range.mp hk
  have he : ((-1 : ℚ)^k)⁻¹ = (-1 : ℚ)^k := by rw [← inv_pow]; norm_num
  rw [weight, det_pos_gap (show k ≤ m by omega)]
  simp only [div_eq_mul_inv, mul_inv_rev, he]
  ring

theorem weight_zeros {n m : ℕ} (hn : 2 ∣ n) (hm : 8*n < m) (ht : m ≤ 14*n) :
    (∑ k ∈ range (7*n+1), weight n k / F (m-k)) = 0 := by
  have hz : ∏ i ∈ Ioc (8*n) (14*n), det i m = 0 :=
    Finset.prod_eq_zero (mem_Ioc.mpr ⟨hm,ht⟩) (by unfold det; ring)
  rw [weight_sum hn hm, hom, hz, mul_zero, zero_div, mul_zero]

/-- Every evaluation beyond the zero interval is nonzero. -/
theorem weight_nonzero {n m : ℕ} (hn : 2 ∣ n) (hm : 14*n < m) :
    (∑ k ∈ range (7*n+1), weight n k / F (m-k)) ≠ 0 := by
  have h1 : (ff (7*n) : ℚ) ≠ 0 := by exact_mod_cast (ff_pos _).ne'
  have h2 : (ff (6*n) : ℚ) ≠ 0 := by exact_mod_cast (ff_pos _).ne'
  rw [weight_sum hn (by omega)]
  refine mul_ne_zero (div_ne_zero h1 h2)
    (div_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (by norm_num))) ?_) ?_)
  · apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have := (mem_Ioc.mp hi).2
    exact det_ne (by omega)
  · apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have := mem_range.mp hi
    exact det_ne (by omega)

private theorem sign_four (j : ℕ) :
    (∏ i ∈ range (4*j+1), (-1:ℚ)^i) = 1 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [show 4*(j+1)+1 = 4*j+1+1+1+1+1 by omega, prod_range_succ,
      prod_range_succ, prod_range_succ, prod_range_succ, ih]
    simp only [pow_succ, pow_mul, show (-1:ℚ)^4=1 by norm_num, one_pow]
    norm_num

private theorem det_prod_pos {m t : ℕ} (hm : 4*t < m) :
    0 < ∏ i ∈ range (4*t+1), det i m := by
  have hd : ∀ i ∈ range (4*t+1), det i m = (-1:ℚ)^i * F (m-i) :=
    fun i hi => det_pos_gap (by have := mem_range.mp hi; omega)
  rw [prod_congr rfl hd, prod_mul_distrib, sign_four, one_mul]
  apply prod_pos
  intro i hi
  apply Fpos
  have := mem_range.mp hi
  omega

/-- All individual terms after the prescribed zero block have the same strict sign. -/
theorem weight_positive {n m : ℕ} (hn : 4 ∣ n) (hm : 14*n < m) :
    0 < ∑ k ∈ range (7*n+1), weight n k / F (m-k) := by
  have hp (b : ℕ) (hb : b ≤ 14) : 0 < ∏ i ∈ range (b*n+1), det i m := by
    obtain ⟨t,rfl⟩ := hn
    rw [show b*(4*t) = 4*(b*t) by ring]
    apply det_prod_pos
    have hle := Nat.mul_le_mul_right (4*t) hb
    rw [show 4*(b*t)=b*(4*t) by ring]
    exact lt_of_le_of_lt hle hm
  have hsign : ((-1:ℚ)^m)^(n/2) = 1 := by
    obtain ⟨t,rfl⟩ := hn
    rw [show 4*t/2 = 2*t by omega, ← pow_mul, ← mul_assoc, mul_comm m 2, mul_assoc,
        pow_mul, show (-1:ℚ)^2 = 1 by norm_num, one_pow]
  have hint : 0 < ∏ i ∈ Ioc (8*n) (14*n), det i m := by
    have hh := hp 14 le_rfl
    rw [← prod_range_mul_prod_Ico _ (show 8*n+1 ≤ 14*n+1 by omega)] at hh
    have hiff : Ico (8*n+1) (14*n+1) = Ioc (8*n) (14*n) := by
      ext i
      simp only [mem_Ico, mem_Ioc]
      omega
    rw [hiff] at hh
    exact pos_of_mul_pos_right hh (hp 8 (by decide)).le
  rw [weight_sum (by omega) (by omega), hom, hsign, one_mul]
  exact mul_pos (div_pos (by exact_mod_cast ff_pos _) (by exact_mod_cast ff_pos _))
    (div_pos hint (hp 7 (by decide)))

def clearDen (n : ℕ) : ℚ := (pre Nat.fib (8*n) : ℚ) / gain n

theorem int_sum (s : Finset ℕ) (f : ℕ → ℚ) (h : ∀ k ∈ s, ∃ z : ℤ, f k = z) :
    ∃ z : ℤ, ∑ k ∈ s, f k = z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert k s hk ih =>
    obtain ⟨x,hx⟩ := h k (mem_insert_self _ _)
    obtain ⟨y,hy⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    exact ⟨x+y,by rw [sum_insert hk, hx, hy, Int.cast_add]⟩

theorem both_integer (n : ℕ) :
    ∃ A B : ℤ, clearDen n * (∑ k ∈ range (7*n+1), weight n k) = A ∧
      clearDen n * (∑ k ∈ range (7*n+1), weight n k *
        (∑ j ∈ Ioc 0 (8*n-k), 1 / F j)) = B := by
  rw [mul_sum, mul_sum]
  suffices (∃ A : ℤ, ∑ k ∈ range (7*n+1), clearDen n * weight n k = A) ∧
      (∃ B : ℤ, ∑ k ∈ range (7*n+1), clearDen n *
        (weight n k * ∑ j ∈ Ioc 0 (8*n-k), 1 / F j) = B) by
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := this
    exact ⟨a,b,ha,hb⟩
  constructor
  · apply int_sum
    intro k hk
    obtain ⟨w,hw⟩ := reduced_integer (Nat.le_of_lt_succ (mem_range.mp hk))
    have hg : (gain n : ℚ) ≠ 0 := by exact_mod_cast (gain_pos _).ne'
    refine ⟨(pre Nat.fib (8*n) : ℤ) * w,?_⟩
    rw [clearDen, hw]
    push_cast
    field_simp
  · apply int_sum
    intro k hk
    rw [← mul_assoc, mul_sum]
    apply int_sum
    intro j hj
    rw [← mul_div_assoc, mul_one]
    exact reduced_tail (Nat.le_of_lt_succ (mem_range.mp hk)) (mem_Ioc.mp hj).1 (mem_Ioc.mp hj).2


end MeasureScout
