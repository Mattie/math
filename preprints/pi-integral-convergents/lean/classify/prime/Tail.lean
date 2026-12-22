module

public import classify.prime.Certificate

@[expose] public section

namespace PiPrime

theorem row_estimate (p : Rows) (hp : ∀ r ∈ p, 0 < r.1) (i : Nat) :
    Frow p i ≤ slope p * i ∧ slope p * i ≤ Frow p i + height p := by
  induction p with
  | nil => simp [Frow, slope, height, dot]
  | cons a p ih =>
    obtain ⟨h1,h2⟩ := ih (fun r hr => hp r (by simp [hr]))
    have h := Nat.mul_le_mul_left a.2.1 (Nat.mul_div_le i a.1)
    have h' := Nat.mul_le_mul_left a.2.1 (Nat.le_of_lt
      (Nat.lt_mul_div_succ i (hp a (by simp))))
    rw [← Nat.mul_assoc, Nat.mul_comm a.2.1 a.1] at h
    rw [← Nat.mul_assoc, Nat.mul_comm a.2.1 a.1, Nat.mul_add, Nat.mul_one] at h'
    change a.1 * a.2.1 * (i/a.1) + Frow p i ≤ (a.2.1 + slope p) * i ∧
      (a.2.1 + slope p) * i ≤ a.1 * a.2.1 * (i/a.1) + Frow p i + (a.1 * a.2.1 + height p)
    rw [Nat.add_mul]
    omega

theorem weight_bound (i : Nat) :
    Frow pRows i + scale * (if 65 ≤ i then 1 else 0) ≤
      Frow nRows i + scale + Cstep cuts i + height nRows * (if K ≤ i then 1 else 0) := by
  by_cases h : i < K
  · rw [ite_eq_right (Nat.not_le_of_lt h), Nat.mul_zero, Nat.add_zero]
    exact finite_ok i h
  · rw [ite_eq_left (Nat.le_of_not_lt h), Nat.mul_one]
    have h1 := (row_estimate pRows (fun r hr => (p_ok r hr).1) i).1
    have h2 := (row_estimate nRows (fun r hr => (n_ok r hr).1) i).2
    rw [slope_ok] at h1
    split <;> omega
