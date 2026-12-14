module

public import Annihilator
public import Mathlib.RingTheory.Ideal.BigOperators
public import Mathlib.RingTheory.Ideal.Lattice
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The first dominant coefficient of a recurrence

A linear form on the polynomial ring records the values A_j on X^j.  A monic
annihilator f means that the form kills all multiples of f.  The hypothesis
on a leading index is expressed by divisibility in a proper ideal. In a
valuation ring this says that π^(σ m) A_m strictly dominates the earlier
weighted values, when the ideal is the maximal ideal.
-/

open Polynomial Finset

namespace Expo.Endpoint

variable {R : Type*} [CommRing R] {p m : ℕ}
  {π : R} {I : Ideal R} {L : R[X] →ₗ[R] R}

/-- Earlier terms are strictly smaller after weighting by digit sum. -/
def First (p : ℕ) (π : R) (I : Ideal R) (L : R[X] →ₗ[R] R) (m : ℕ) : Prop :=
  L (X ^ m) ≠ 0 ∧ ∀ j < m, ∃ z ∈ I,
    π ^ (Nat.digits p j).sum * L (X ^ j) =
    π ^ (Nat.digits p m).sum * L (X ^ m) * z

/-- The sequence of monomial values satisfies the recurrence with polynomial f. -/
def Recurs (L : R[X] →ₗ[R] R) (f : R[X]) : Prop :=
  ∀ P, f ∣ P → L P = 0

theorem apply_eq_sum (L : R[X] →ₗ[R] R) (P : R[X]) :
    L P = ∑ i ∈ range (P.natDegree + 1), P.coeff i * L (X ^ i) := by
  conv => lhs; rw [P.as_sum_range_C_mul_X_pow]
  simp only [map_sum, ← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- The annihilation hypothesis can equivalently be checked one shift at a time. -/
theorem recurs_iff (L : R[X] →ₗ[R] R) (f : R[X]) :
    Recurs L f ↔ ∀ i : ℕ, L (f * X ^ i) = 0 := by
  refine ⟨fun h i ↦ h _ (dvd_mul_right _ _), ?_⟩
  rintro h _ ⟨P, rfl⟩
  rw [P.as_sum_range_C_mul_X_pow, Finset.mul_sum, map_sum]
  refine sum_eq_zero fun i _ ↦ ?_
  rw [mul_left_comm, ← smul_eq_C_mul, map_smul, h, smul_zero]

variable [IsDomain R]

theorem First.ratio (h : First p π I L m) (hπ : π ≠ 0)
    {H : R[X]} (hm : H.Monic) (hd : H.natDegree = m)
    (hg : Weighted.good p π (Nat.digits p m).sum H) :
    ∃ z ∈ I, L H = L (X ^ m) * (1 + z) := by
  classical
  have step : ∀ j ∈ range m, ∃ b ∈ I,
      H.coeff j * L (X ^ j) = L (X ^ m) * b := by
    intro j hj
    obtain ⟨z, hz, eq⟩ := h.2 j (mem_range.mp hj)
    obtain ⟨a, ha⟩ := hg j
    refine ⟨a * z, I.mul_mem_left a hz, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero (Nat.digits p m).sum hπ)
    calc
      _ = (π ^ (Nat.digits p m).sum * H.coeff j) * L (X ^ j) := by ring
      _ = a * (π ^ (Nat.digits p j).sum * L (X ^ j)) := by rw [ha]; ring
      _ = _ := by rw [eq]; ring
  choose! b hb heq using step
  refine ⟨∑ j ∈ range m, b j, I.sum_mem hb, ?_⟩
  have hc : H.coeff m = 1 := hd ▸ hm.coeff_natDegree
  rw [apply_eq_sum, hd, sum_range_succ, hc, one_mul, sum_congr rfl heq, ← mul_sum]
  ring

theorem First.nonzero (h : First p π I L m) (hπ : π ≠ 0) (hI : I ≠ ⊤)
    {H : R[X]} (hm : H.Monic) (hd : H.natDegree = m)
    (hg : Weighted.good p π (Nat.digits p m).sum H) : L H ≠ 0 := by
  obtain ⟨z, hz, eq⟩ := h.ratio hπ hm hd hg
  rw [eq]
  refine mul_ne_zero h.1 fun he ↦ I.ne_top_iff_one.mp hI ?_
  rw [show (1 : R) = -z from eq_neg_of_add_eq_zero_left he]
  exact I.neg_mem hz

/-- A sharp digital obstruction, valid also for repeated roots. -/
theorem weight_lt (hp : p.Prime) (hπ : π ≠ 0) (hdiv : π ^ (p - 1) ∣ (p : R))
    (hI : I ≠ ⊤) (roots : List R)
    (hr : Recurs L (roots.map (fun x => X - C x)).prod)
    (h : First p π I L m) : Capacity.weight (Capacity.blocks p m) < roots.length := by
  by_contra! hlen
  obtain ⟨H, hm, hd, dvd, hg⟩ := Annihilator.exists_good hp hdiv m roots hlen
  exact h.nonzero hπ hI hm hd hg (hr _ dvd)

/-- The degree bound follows from the stronger digital obstruction. -/
theorem bound (hp : p.Prime) (hπ : π ≠ 0) (hdiv : π ^ (p - 1) ∣ (p : R))
    (hI : I ≠ ⊤) (roots : List R) {n : ℕ} (hn : 2 ≤ n) (hlen : roots.length ≤ n)
    (hr : Recurs L (roots.map (fun x => X - C x)).prod)
    (h : First p π I L m) : m ≤ p ^ (n - 2) :=
  Capacity.le_pow_of_weight_lt hp.two_le hn
    (lt_of_lt_of_le (weight_lt hp hπ hdiv hI roots hr h) hlen)

end Expo.Endpoint
