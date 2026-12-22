module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

open Finset
namespace PiWallis

def m : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | j+2 => ((j+1 : ℕ) : ℚ) / ((j+2 : ℕ) : ℚ) * m j

def W (a b i : ℕ) : ℚ :=
  ∑ k ∈ range (b+1), if (a+k)%2 = i then (b.choose k : ℚ) * m (a+k) else 0

def r (a b : ℕ) := 2 * W a b 1 / W a b 0

theorem m_bounds (j : ℕ) : 1 / ((j : ℚ)+1) ≤ m j ∧ m j ≤ 1 := by
  induction j using m.induct with
  | case1 => norm_num [m]
  | case2 => norm_num [m]
  | case3 j ih =>
    rw [m]
    push_cast
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left ih.1 (by positivity))
      field_simp
      linarith
    · refine le_trans (mul_le_of_le_one_left (le_trans (by positivity) ih.1) ?_) ih.2
      rw [div_le_iff₀ (by positivity)]
      linarith

theorem m_pos (j : ℕ) : 0 < m j := lt_of_lt_of_le (by positivity) (m_bounds j).1

noncomputable def t (j : ℕ) := multiplicity 2 j.factorial

theorem ts (j : ℕ) : t (j+1) = multiplicity 2 (j+1) + t j := by
  unfold t
  rw [Nat.factorial_succ, Nat.multiplicity_mul (by omega) (Nat.factorial_ne_zero _)]

theorem te {j : ℕ} (h : j%2 = 0) : t (j+1) = t j := by
  rw [ts, multiplicity_eq_zero_of_not_dvd (by omega), zero_add]

theorem vm (j : ℕ) :
    padicValRat 2 (m j) = if j%2 = 0 then -(t j : ℤ) else (t j : ℤ) := by
  induction j using m.induct with
  | case1 => simp [m,t]
  | case2 => simp [m,t]
  | case3 j ih =>
    rw [m, padicValRat.mul (by positivity) (m_pos _).ne',
      padicValRat.div (by positivity) (by positivity), padicValRat.of_nat, padicValRat.of_nat,
      ih, show j+2 = j+1+1 by rfl, ts, ts j]
    by_cases h : j%2 = 0
    · rw [multiplicity_eq_zero_of_not_dvd (show ¬ 2 ∣ j+1 by omega)]
      split_ifs <;> omega
    · rw [multiplicity_eq_zero_of_not_dvd (show ¬ 2 ∣ j+1+1 by omega)]
      split_ifs <;> omega

theorem t_bound (j : ℕ) : 2^j ≤ (j+1)*2^t j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j = 0
    · simp [hj,t]
    have h : t j = t (j/2) + j/2 := by
      unfold t
      rw [← multiplicity_factorial_mul, multiplicity_mul_div_factorial]
    have hh := ih (j/2) (by omega)
    rw [h, pow_add]
    calc
      _ = 2^(j/2) * 2^(j%2) * 2^(j/2) := by rw [← pow_add, ← pow_add, show j/2+j%2+j/2=j by omega]
      _ ≤ _ := by
        rw [← Nat.mul_assoc]
        apply Nat.mul_le_mul_right
        have u : (j/2+1)*2^(j%2) ≤ j+1 := by
          rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with h'|h' <;> rw [h'] <;> norm_num <;> omega
        exact (Nat.mul_le_mul_right _ hh).trans (by rw [Nat.mul_right_comm]; exact Nat.mul_le_mul_right _ u)

end PiWallis

open Finset
namespace PiWallis

def AtLeast (t : ℤ) (x : ℚ) : Prop := x ≠ 0 → t ≤ padicValRat 2 x

private theorem zero_bound (t : ℤ) : AtLeast t 0 := fun h => (h rfl).elim

private theorem AtLeast.weaken {x : ℚ} {u v : ℤ} (hx : AtLeast u x) (h : v ≤ u) :
    AtLeast v x := fun hn => h.trans (hx hn)

private theorem AtLeast.add {x y : ℚ} {u : ℤ} (hx : AtLeast u x) (hy : AtLeast u y) :
    AtLeast u (x+y) := by
  by_cases h : x = 0
  · simpa only [h, zero_add] using hy
  by_cases k : y = 0
  · simpa only [k, add_zero] using hx
  intro hn
  exact (le_min (hx h) (hy k)).trans (padicValRat.min_le_padicValRat_add hn)

private theorem bound_sum {u : ℤ} (s : Finset ℕ) (f : ℕ → ℚ)
    (h : ∀ j ∈ s, AtLeast u (f j)) : AtLeast u (∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero_bound u
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih (fun i hi => h i (by simp [hi])))

private theorem dominant {x y : ℚ} (hx : x ≠ 0) (hy : AtLeast (padicValRat 2 x+1) y) :
    x+y ≠ 0 ∧ padicValRat 2 (x+y) = padicValRat 2 x := by
  by_cases h : y = 0
  · simp [h,hx]
  have hv := hy h
  have hn : x+y ≠ 0 := by
    intro he
    have hyx : y = -x := by rw [eq_neg_iff_add_eq_zero, add_comm, he]
    rw [hyx, padicValRat.neg] at hv
    omega
  exact ⟨hn, padicValRat.add_eq_of_lt hn hx h (by omega)⟩

theorem mono_t : Monotone t := monotone_nat_of_le_succ fun j => by rw [ts]; omega

theorem strict_t {j l : ℕ} (h : j%2 = 0) (hl : j+2 ≤ l) : t j < t l := by
  apply lt_of_lt_of_le _ (mono_t hl)
  have : 1 ≤ multiplicity 2 (j+1+1) := one_le_multiplicity_of_dvd (by omega) (by omega)
  rw [ts, te h]
  omega

theorem vo (a b : ℕ) : AtLeast (t a) (W a b 1) := by
  apply bound_sum
  intro j _
  split
  next h =>
    intro hn
    obtain ⟨hc,hm⟩ := mul_ne_zero_iff.mp hn
    have ht := mono_t (Nat.le_add_right a j)
    rw [padicValRat.mul hc hm, vm, ite_eq_right (by omega), padicValRat.of_nat]
    omega
  exact zero_bound _

theorem vchoose {b k : ℕ} (hk : k ≤ b) (ho : k%2 = 1) :
    multiplicity 2 b ≤ multiplicity 2 (b.choose k) := by
  obtain _|b := b
  · omega
  obtain _|k := k
  · omega
  have h := congrArg (multiplicity 2) (Nat.add_one_mul_choose_eq b k)
  rw [Nat.multiplicity_mul (by omega) (Nat.choose_pos (by omega)).ne',
    Nat.multiplicity_mul (Nat.choose_pos hk).ne' (by omega),
    multiplicity_eq_zero_of_not_dvd (show ¬ 2 ∣ k+1 by omega)] at h
  omega

theorem ve (a b : ℕ) (hb : 0 < b) :
    W a b 0 ≠ 0 ∧ padicValRat 2 (W a b 0) ≤ (multiplicity 2 b : ℤ) - t (a+b) := by
  let i := b - (a+b)%2
  have hi : i ≤ b := by unfold i; omega
  have he : (a+i)%2 = 0 := by unfold i; omega
  have ht : t (a+i) = t (a+b) := by
    rcases (show i = b ∨ a+b = a+i+1 by unfold i; omega) with h|h
    · rw [h]
    rw [h, te he]
  have hc : b.choose i = if (a+b)%2 = 0 then 1 else b := by
    unfold i
    split
    next h => simp [h]
    next h => rw [show (a+b)%2 = 1 by omega, Nat.choose_symm hb, Nat.choose_one_right]
  have hv : padicValRat 2 ((b.choose i : ℚ) * m (a+i)) =
      (if (a+b)%2 = 0 then (0 : ℤ) else (multiplicity 2 b : ℤ)) - t (a+b) := by
    rw [padicValRat.mul (by exact_mod_cast (Nat.choose_pos hi).ne') (m_pos _).ne',
      padicValRat.of_nat, vm, ite_eq_left he, ht, hc, sub_eq_add_neg]
    split <;> simp
  unfold W
  rw [← add_sum_erase _ _ (show i ∈ range (b+1) from mem_range.mpr (by omega)), ite_eq_left he]
  have hd : AtLeast (padicValRat 2 ((b.choose i : ℚ) * m (a+i)) + 1)
      (∑ k ∈ (range (b+1)).erase i,
        if (a+k)%2 = 0 then (b.choose k : ℚ) * m (a+k) else 0) := by
    rw [hv]
    apply bound_sum
    intro k hk
    simp only [mem_erase, mem_range] at hk
    by_cases h : (a+k)%2 = 0
    · rw [ite_eq_left h]
      intro hn
      obtain ⟨hn₁,hn₂⟩ := mul_ne_zero_iff.mp hn
      rw [padicValRat.mul hn₁ hn₂, padicValRat.of_nat, vm, ite_eq_left h]
      have hs := strict_t h (show a+k+2 ≤ a+b by unfold i at hk; omega)
      split
      · omega
      next hn =>
        have v := vchoose (show b-k ≤ b by omega) (by omega)
        rw [Nat.choose_symm (by omega)] at v
        omega
    rw [ite_eq_right h]
    exact zero_bound _
  obtain ⟨hn,h⟩ := dominant (mul_ne_zero (by exact_mod_cast (Nat.choose_pos hi).ne')
    (m_pos _).ne') hd
  exact ⟨hn, by rw [h,hv]; split <;> omega⟩

end PiWallis

open Finset
namespace PiWallis

theorem mass (a b i : ℕ) (hb : 0 < b) (hi : i ≤ 1) :
    (∑ k ∈ range (b+1), if (a+k)%2 = i then (b.choose k : ℚ) else 0) = 2^b/2 := by
  have h : (∑ k ∈ range (b+1), (b.choose k : ℚ)) = 2^b := by
    simpa [show (1:ℚ) + 1 = 2 by norm_num] using (add_pow (1 : ℚ) 1 b).symm
  have g : (∑ k ∈ range (b+1), (-1 : ℚ)^k * b.choose k) = 0 := by
    simpa [zero_pow hb.ne'] using (add_pow (-1 : ℚ) 1 b).symm
  rw [eq_div_iff (by norm_num : (2 : ℚ) ≠ 0), ← h]
  conv => rhs; rw [← add_zero (∑ k ∈ range (b+1), (b.choose k : ℚ)), ← mul_zero ((-1 : ℚ)^(a+i)), ← g]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← pow_add]
  split
  next hh =>
    rw [Even.neg_one_pow (show Even (a+i+k) from Nat.even_iff.mpr (by omega))]
    ring
  next hh =>
    rw [Odd.neg_one_pow (show Odd (a+i+k) from Nat.odd_iff.mpr (by omega))]
    ring

theorem W_bounds (a b i : ℕ) (hb : 0 < b) (hi : i ≤ 1) :
    2^b / 2 / ((a : ℚ)+b+1) ≤ W a b i ∧ W a b i ≤ 2^b/2 := by
  rw [← mass a b i hb hi, div_eq_mul_inv, Finset.sum_mul]
  constructor
  · refine sum_le_sum fun k hk => ?_
    have h : k ≤ b := Nat.le_of_lt_succ (mem_range.mp hk)
    split
    · rw [← div_eq_mul_inv, div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans ?_ (m_bounds _).1
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
      exact_mod_cast (by omega : a+k+1 ≤ a+b+1)
    · simp
  · refine sum_le_sum fun k _ => ?_
    split
    · exact mul_le_of_le_one_right (by positivity) (m_bounds _).2
    · exact le_rfl

theorem W_pos (a b i : ℕ) (hb : 0 < b) (hi : i ≤ 1) :
    0 < W a b i := lt_of_lt_of_le (by positivity) (W_bounds a b i hb hi).1

theorem r_pos (a b : ℕ) (hb : 0 < b) : 0 < r a b :=
  div_pos (mul_pos (by norm_num) (W_pos a b 1 hb le_rfl)) (W_pos a b 0 hb (by decide))

end PiWallis

open Finset
namespace PiWallis

def p (a b : ℕ) := (r a b).num.natAbs
def q (a b : ℕ) := (r a b).den

theorem val_num (a b : ℕ) (hb : 0 < b) :
    2 * 2^t a * 2^t (a+b) ≤ p a b * 2^(multiplicity 2 b) := by
  have hv : 1 + (t a : ℤ) + t (a+b) - multiplicity 2 b ≤ padicValRat 2 (r a b) := by
    have he := ve a b hb
    have ho := W_pos a b 1 hb le_rfl
    have hu := vo a b ho.ne'
    unfold r
    rw [padicValRat.div (by positivity) he.1, padicValRat.mul (by norm_num) ho.ne',
      show padicValRat 2 2 = 1 by simpa using (padicValRat.self (p:=2) (by decide))]
    omega
  change _ ≤ (multiplicity 2 (p a b) : ℤ) - multiplicity 2 (q a b) at hv
  have hp : 0 < p a b := Nat.pos_of_ne_zero
    (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr (r_pos a b hb).ne'))
  calc
    _ = 2^(1+t a+t (a+b)) := by rw [pow_add,pow_add,pow_one]
    _ ≤ 2^(multiplicity 2 (p a b)+multiplicity 2 b) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (Nat.le_of_dvd hp (pow_multiplicity_dvd _ _))

theorem num_le (a b : ℕ) (hb : 0 < b) :
    p a b ≤ 2*(a+b+1)*q a b := by
  have h : r a b ≤ 2*((a:ℚ)+b+1) := by
    have he := W_pos a b 0 hb (by decide)
    apply (div_le_iff₀ he).mpr
    have h₀ := (div_le_iff₀ (show 0 < (a:ℚ)+b+1 by positivity)).mp
      (W_bounds a b 0 hb (by decide)).1
    have h₁ := (W_bounds a b 1 hb le_rfl).2
    linarith
  have hd : 0 < (q a b : ℚ) := by exact_mod_cast (r a b).den_pos
  have hq : (p a b : ℚ) = r a b * (q a b : ℚ) := by
    unfold p q
    rw [Nat.cast_natAbs, Rat.mul_den_eq_num]
    have hpos : (0:ℚ) < (r a b).num := by
      rw [← Rat.mul_den_eq_num]
      exact mul_pos (r_pos a b hb) hd
    rw [abs_of_pos (show 0 < (r a b).num by exact_mod_cast hpos)]
  have hx := mul_le_mul_of_nonneg_right h hd.le
  rw [← hq] at hx
  exact_mod_cast hx

theorem q_lower (a b : ℕ) (hb : 0 < b) :
    2^(a+b+a) ≤ (a+b+1)^4 * q a b := by
  have hv := val_num a b hb
  have hbm := Nat.le_of_dvd hb (pow_multiplicity_dvd 2 b)
  have hv' : 2^t a * 2^t (a+b) ≤ (a+b+1)*q a b*b := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc
      _ = 2 * 2^t a * 2^t (a+b) := by ring
      _ ≤ _ := hv
      _ ≤ 2*(a+b+1)*q a b*b := Nat.mul_le_mul (num_le a b hb) hbm
      _ = _ := by ring
  calc
    _ = 2^a * 2^(a+b) := by rw [pow_add, mul_comm]
    _ ≤ (a+1)*2^t a * ((a+b+1)*2^t (a+b)) := Nat.mul_le_mul (t_bound _) (t_bound _)
    _ = (a+1)*(a+b+1)*(2^t a*2^t (a+b)) := by ring
    _ ≤ (a+b+1)*(a+b+1)*((a+b+1)*q a b*(a+b+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega))
        (hv'.trans (Nat.mul_le_mul_left _ (by omega)))
    _ = _ := by ring

theorem choose_le (a b : ℕ) : 8^b * (a+b).choose b ≤ 9^(a+b) := by
  have h := single_le_sum (f := fun k => 8^k * (1:ℕ)^(a+b-k) * (a+b).choose k)
    (fun k _ => Nat.zero_le _) (show b ∈ range (a+b+1) from mem_range.mpr (by omega))
  rw [show (9:ℕ) = 8 + 1 by decide, add_pow]
  simpa using h

theorem nat_lower (a b : ℕ) (hb : 0 < b) :
    16^(a+b) * 2^b * (a+b).choose b ≤ 9^(a+b)*(a+b+1)^8*(q a b)^2 := by
  calc
    _ = (8^b * (a+b).choose b) * (2^(a+b+a))^2 := by
      rw [show (16:ℕ) = 2^4 by decide, show (8:ℕ) = 2^3 by decide, ← pow_mul, ← pow_mul, ← pow_mul, mul_right_comm _ ((a+b).choose b), ← pow_add, ← pow_add, show 4*(a+b)+b = 3*b+(a+b+a)*2 by omega]
    _ ≤ 9^(a+b) * ((a+b+1)^4*q a b)^2 :=
      Nat.mul_le_mul (choose_le _ _) (Nat.pow_le_pow_left (q_lower a b hb) _)
    _ = _ := by ring

end PiWallis
