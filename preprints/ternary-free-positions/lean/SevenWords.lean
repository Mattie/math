module

public import PairFormula

@[expose] public section

/-! The same seven clean integers at every precision. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Paired
open Erdos406Runs.Witness Erdos406Runs.Restart Finset

def value (f : Bits) (m : ℕ) : ℤ :=
  ∑ i ∈ range m, 9^i * digit (f i)

def total (n : ℕ) (u : ℤ → ℤ) : ℤ :=
  ∑ k ∈ range n, 3^k * u k

variable {m n : ℕ} {f : Bits}

def Padded (f : Bits) (m : ℕ) := ∀ i : ℤ, i < 0 ∨ m ≤ i → f i = false

lemma total_word (u : ℤ → ℤ) (hu : ∀ k, 0 ≤ u k ∧ u k ≤ 1) (n : ℕ) :
    Word n (total n u) := by
  induction n with
  | zero => simpa [total] using Word.zero 0
  | succ n ih =>
    unfold total
    rw [sum_range_succ]
    exact ih.join (single (hu n).1 (hu n).2)

lemma total_shift (u : ℤ → ℤ) (l d n : ℕ) (room : d+l ≤ n)
    (zero : ∀ k : ℤ, k < 0 ∨ l ≤ k → u k = 0) :
    total n (fun k => u (k-d)) = 3^d * total l u := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le room
  unfold total
  rw [sum_range_add, sum_range_add]
  have a : ∑ k ∈ range d, 3^k * u (k-d) = 0 := by
    apply sum_eq_zero
    intro k hk
    have := mem_range.mp hk
    rw [zero _ (by omega), mul_zero]
  have b : ∑ k ∈ range r, 3^(d+l+k) * u ((↑(d+l+k):ℤ)-d) = 0 := by
    apply sum_eq_zero
    intro k _
    rw [zero _ (by omega), mul_zero]
  rw [a, b, zero_add, add_zero, mul_sum]
  apply sum_congr rfl
  intro k _
  dsimp only
  rw [pow_add, Nat.cast_add, add_sub_cancel_left, mul_assoc]

lemma total_double (f : Bits) (m : ℕ) :
    total (2*m) (double f) = 4 * value f m := by
  unfold total value
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, double, double,
      show (↑(2*m):ℤ)/2 = m by omega, show (↑(2*m+1):ℤ)/2 = m by omega,
      pow_succ, pow_mul]
    ring

lemma diff (hf : Padded f m) (b : ℤ → ℤ) (j : ℕ) (hj : j < 6) :
    total (2*m+12) (fun k => walk f k (b k) (j+1)) =
    total (2*m+12) (fun k => walk f k (b k) j) +
      (4*9^j*value f m - 3^j * total (2*m+6) (mask f)) := by
  have d := total_shift (double f) (2*m) (2*j) (2*m+12) (by omega) (by
    intro k hk
    rw [double,hf _ (by omega)]
    rfl)
  have g := total_shift (mask f) (2*m+6) j (2*m+12) (by omega) (by
    intro k hk
    unfold mask
    dsimp only
    rw [hf _ (by omega),hf _ (by omega),hf _ (by omega),hf _ (by omega)]
    split <;> rfl)
  rw [total_double, pow_mul] at d
  have eq : total (2*m+12) (fun k => walk f k (b k) (j+1)) =
      total (2*m+12) (fun k => walk f k (b k) j) +
      (total (2*m+12) (fun k => double f (k-↑(2*j))) -
      total (2*m+12) (fun k => mask f (k-j))) := by
    simp only [total, walk, change, mul_add, mul_sub, sum_add_distrib,
      sum_sub_distrib, Nat.cast_mul, Nat.cast_ofNat]
  rw [eq, d, g]
  ring

/-- Seven rows have one exact integer lift for every paired coefficient. -/
theorem seven (hf : Padded f m) :
    ∃ w y : ℤ, ∀ j ≤ 6, Word (2*m+12) (w + aa j*y + cc j*(8*value f m)) := by
  choose b hb using column f
  let G := total (2*m+6) (mask f)
  let w := total (2*m+12) b
  refine ⟨w,4*value f m-G,?_⟩
  have eq : ∀ j ≤ 6, total (2*m+12) (fun k => walk f k (b k) j) =
      w + aa j*(4*value f m-G) + cc j*(8*value f m) := by
    intro j hj
    induction j with
    | zero => simp [walk, aa, cc, Erdos406Runs.FirstZeroLow.A, curve, w]
    | succ j ih =>
      rw [diff hf b j hj, ih (by omega)]
      have e : 2 * aa j + 1 = 3^j := by
        unfold aa
        exact_mod_cast twice j
      have a : aa (j+1) = aa j + 3^j := by
        unfold aa
        exact_mod_cast up j
      have c : cc (j+1) = cc j + 3^j*aa j := rfl
      rw [a,c,show (9:ℤ)^j=(3^j)^2 by rw [←pow_mul, mul_comm j, pow_mul]; norm_num,
        ← e]
      unfold G
      ring
  intro j hj
  rw [← eq j hj]
  exact total_word _ (fun k => hb k j hj) _

end Erdos406Runs.Intervals.Paired
