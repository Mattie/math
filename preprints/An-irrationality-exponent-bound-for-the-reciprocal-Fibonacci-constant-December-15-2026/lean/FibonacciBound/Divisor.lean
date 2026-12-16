module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Ring

@[expose] public section

/- Prefix increments of a positive strong divisibility sequence. -/
set_option autoImplicit false
open Finset
namespace MeasureScout

def pre (u : ℕ → ℕ) : ℕ → ℕ
| 0 => 1
| k+1 => Nat.lcm (pre u k) (u (k+1))

def step (u : ℕ → ℕ) (i : ℕ) := pre u i / pre u (i-1)

theorem pre_pos {u : ℕ → ℕ} (hp : ∀ i, 0 < i → 0 < u i) (k : ℕ) : 0 < pre u k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.lcm_pos ih (hp _ (Nat.succ_pos _))

theorem pre_dvd (u : ℕ → ℕ) {i k : ℕ} (hi : 0 < i) (h : i ≤ k) : u i ∣ pre u k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases h.eq_or_lt with h|h
    · subst i; exact Nat.dvd_lcm_right _ _
    · exact (ih (by omega)).trans (Nat.dvd_lcm_left _ _)

theorem step_mul (u : ℕ → ℕ) (k : ℕ) : step u (k+1) * pre u k = pre u (k+1) := by
  unfold step
  rw [Nat.add_sub_cancel]
  exact Nat.div_mul_cancel (Nat.dvd_lcm_left _ _)

theorem step_product (u : ℕ → ℕ) (k : ℕ) :
    ∏ i ∈ Ioc 0 k, step u i = pre u k := by
  induction k with
  | zero => simp [pre]
  | succ k ih =>
    rw [show Ioc 0 (k+1) = insert (k+1) (Ioc 0 k) by ext; simp; omega,
        prod_insert (by simp), ih, step_mul]

theorem gcdLcm (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Nat.gcd a (Nat.lcm b c) = Nat.lcm (Nat.gcd a b) (Nat.gcd a c) := by
  have h1 := (Nat.gcd_pos_of_pos_left b ha)
  have h2 := (Nat.gcd_pos_of_pos_left c ha)
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ ha).ne' (Nat.lcm_pos h1 h2).ne'
  intro p
  rw [Nat.factorization_gcd ha.ne' (Nat.lcm_pos hb hc).ne',
      Nat.factorization_lcm hb.ne' hc.ne', Nat.factorization_lcm h1.ne' h2.ne',
      Nat.factorization_gcd ha.ne' hb.ne', Nat.factorization_gcd ha.ne' hc.ne']
  simp only [Finsupp.inf_apply, Finsupp.sup_apply, min_max_distrib_left]

theorem lcm_update (a b x : ℕ) (ha : 0 < a) (hx : 0 < x) (hd : b ∣ x) :
    Nat.lcm (Nat.gcd x a) b = Nat.gcd x a * (Nat.lcm a b / a) := by
  have eq : Nat.gcd (Nat.gcd x a) b = Nat.gcd a b := by
    rw [Nat.gcd_comm x a, Nat.gcd_assoc, Nat.gcd_eq_right hd]
  have hv : Nat.gcd a b * (Nat.lcm a b / a) = b := by
    apply Nat.eq_of_mul_eq_mul_left ha
    rw [mul_left_comm, Nat.mul_div_cancel' (Nat.dvd_lcm_left a b), Nat.gcd_mul_lcm]
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left b (Nat.gcd_pos_of_pos_left a hx))
  rw [Nat.gcd_mul_lcm, eq, mul_left_comm (Nat.gcd a b), hv]

theorem partial_reconstruction (u : ℕ → ℕ) (hp : ∀ i, 0 < i → 0 < u i)
    (hg : ∀ i j, 0 < i → 0 < j → Nat.gcd (u i) (u j) = u (Nat.gcd i j))
    (m k : ℕ) (hm : 0 < m) :
    Nat.gcd (u m) (pre u k) = ∏ i ∈ Ioc 0 k, if i ∣ m then step u i else 1 := by
  induction k with
  | zero => simp [pre]
  | succ k ih =>
    have hk : 0 < k+1 := by omega
    rw [show Ioc 0 (k+1) = insert (k+1) (Ioc 0 k) by ext; simp; omega,
        prod_insert (by simp), ← ih, mul_comm, pre,
        gcdLcm (u m) (pre u k) (u (k+1)) (hp m hm) (pre_pos hp k) (hp _ hk)]
    by_cases hd : k+1 ∣ m
    · have hd' : u (k+1) ∣ u m := Nat.gcd_eq_right_iff_dvd.mp (by
        rw [hg m _ hm hk, Nat.gcd_eq_right hd])
      rw [ite_eq_left hd, Nat.gcd_eq_right hd', lcm_update _ _ _ (pre_pos hp k) (hp m hm) hd']
      rfl
    · have hlt : Nat.gcd m (k+1) ≤ k := by
        have hne := mt Nat.gcd_eq_right_iff_dvd.mp hd
        have := Nat.gcd_le_right m hk
        omega
      have hv : Nat.gcd (u m) (u (k+1)) ∣ Nat.gcd (u m) (pre u k) := by
        refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
        rw [hg m _ hm hk]
        exact pre_dvd u (Nat.gcd_pos_of_pos_left _ hm) hlt
      rw [ite_eq_right hd, mul_one]
      exact Nat.dvd_antisymm (Nat.lcm_dvd (dvd_refl _) hv) (Nat.dvd_lcm_left _ _)

theorem reconstruction (u : ℕ → ℕ) (hp : ∀ i, 0 < i → 0 < u i)
    (hg : ∀ i j, 0 < i → 0 < j → Nat.gcd (u i) (u j) = u (Nat.gcd i j))
    (m : ℕ) (hm : 0 < m) : u m = ∏ i ∈ m.divisors, step u i := by
  have he : (Ioc 0 m).filter (· ∣ m) = m.divisors := by
    ext i
    simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hm.ne'⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hm, Nat.le_of_dvd hm h.1⟩,h.1⟩⟩
  rw [← he, prod_filter, ← partial_reconstruction u hp hg m m hm,
      Nat.gcd_eq_left (pre_dvd u hm le_rfl)]

theorem fib_reconstruction (m : ℕ) (hm : 0 < m) :
    Nat.fib m = ∏ i ∈ m.divisors, step Nat.fib i :=
  reconstruction Nat.fib (fun _ h => Nat.fib_pos.mpr h)
    (fun i j _ _ => (Nat.fib_gcd i j).symm) m hm

end MeasureScout
