module

public import Padic
public import Orbit
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace

@[expose] public section

/-!
# Frobenius periods in a fixed finite extension

The closed unit ball of a finite extension of `ℚ_[p]` is compact, so the quotient
by its open unit ball is finite. If the quotient has cardinality `p ^ f`, its
Frobenius fixes every element after `f` iterations. A lift of a multiplicative
generator distinguishes the last of the first `f` iterations from its predecessors.
-/

noncomputable section

namespace Expo.Envelope

/-- A finite cover by radius-one open balls gives representatives of all
residue classes. -/
private theorem finite_residues (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [ProperSpace K] : Finite (Ball.integers K ⧸ Ball.cut K zero_lt_one) := by
  let I := Ball.cut K zero_lt_one
  obtain ⟨t, ht, hfin, hcov⟩ :=
    (isCompact_closedBall (0 : K) 1).finite_cover_balls (e := 1) zero_lt_one
  have : Finite t := hfin
  let lift : t → Ball.integers K := fun y => ⟨y, by
    change ‖(y : K)‖ ≤ 1
    simpa only [Metric.mem_closedBall, dist_zero_right] using ht y.property⟩
  apply Finite.of_surjective (fun y : t => Ideal.Quotient.mk I (lift y))
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hx : (x : K) ∈ Metric.closedBall (0 : K) 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using Ball.le_one x
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ t, ‖(x : K) - y‖ < 1 := by
    simpa only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm, exists_prop] using hcov hx
  exact ⟨⟨y, hy⟩, (Ideal.Quotient.eq.mpr hxy).symm⟩

/-- The order of a multiplicative generator is `p ^ f - 1`. For any
`i < f - 1`, the two exponents under comparison are distinct and smaller
than that order. -/
private theorem finite_frobenius (p : ℕ) (R : Type*) [CommRing R] [IsDomain R]
    [Finite R] [CharP R p] :
    ∃ (f : ℕ) (v : R), 1 ≤ f ∧ (∀ y : R, y ^ (p ^ f) = y) ∧
      ∀ i < f - 1, v ^ (p ^ (f - 1)) ≠ v ^ (p ^ i) := by
  let : Field R := (Finite.isField_of_domain R).toField
  let : Fintype R := Fintype.ofFinite R
  obtain ⟨f, hp, hcard⟩ := FiniteField.card R p
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Rˣ)
  let v := (u : R)
  have ho : orderOf v = p ^ (f : ℕ) - 1 := by
    unfold v
    rw [orderOf_units, hu, Nat.card_units, Nat.card_eq_fintype_card, hcard]
  refine ⟨f, v, f.pos, ?_, ?_⟩
  · intro y
    rw [← hcard, FiniteField.pow_card]
  · intro i hi h
    have hm : p ^ i < p ^ ((f : ℕ) - 1) := Nat.pow_lt_pow_right hp.one_lt hi
    have hs : p ^ ((f : ℕ) - 1) * 2 ≤ p ^ (f : ℕ) := by
      calc
        _ ≤ p ^ ((f : ℕ) - 1) * p := Nat.mul_le_mul_left _ hp.two_le
        _ = p ^ (f : ℕ) := by rw [← pow_succ, Nat.sub_add_cancel f.pos]
    have hl : p ^ ((f : ℕ) - 1) < orderOf v := by
      have : 0 < p ^ i := pow_pos hp.pos _
      omega
    exact hm.ne' (pow_injOn_Iio_orderOf (x := v) hl (hm.trans hl) h)

private theorem residue_aux (p : ℕ) [Fact p.Prime]
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K]
    (hp : ‖(p : K)‖ < 1) :
    ∃ (f : ℕ) (u : K), 1 ≤ f ∧ (∀ y : K, ‖y‖ ≤ 1 → ‖y ^ (p ^ f) - y‖ < 1) ∧
      ‖u‖ ≤ 1 ∧ ∀ i < f - 1, ‖u ^ (p ^ (f - 1)) - u ^ (p ^ i)‖ = 1 := by
  let I := Ball.cut K zero_lt_one
  let φ := Ideal.Quotient.mk I
  have hprime : I.IsPrime := Orbit.cut_prime
  have hfin : Finite (Ball.integers K ⧸ I) := finite_residues K
  have hchar : CharP (Ball.integers K ⧸ I) p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    rw [← map_natCast φ]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact hp
  obtain ⟨f, v, hf, hall, hv⟩ := finite_frobenius p (Ball.integers K ⧸ I)
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective v
  refine ⟨f, u, hf, ?_, Ball.le_one u, ?_⟩
  · intro y hy
    let x : Ball.integers K := ⟨y, hy⟩
    have h : φ (x ^ (p ^ f) - x) = 0 := by
      rw [map_sub, map_pow, hall, sub_self]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h
  · intro i hi
    apply Orbit.norm_eq_one (x := u ^ (p ^ (f - 1)) - u ^ (p ^ i))
    rw [map_sub, map_pow, map_pow, sub_ne_zero]
    exact hv i hi

/-- There is a common Frobenius period for the residues of all integral
elements of `E`, attained by the reduction of some integral element of `E`. -/
theorem residue (p : ℕ) [Fact p.Prime] (E : IntermediateField ℚ_[p] ℂ_[p])
    [FiniteDimensional ℚ_[p] E] :
    ∃ (f : ℕ) (u : ℂ_[p]), 1 ≤ f ∧
      (∀ y : ℂ_[p], y ∈ E → ‖y‖ ≤ 1 → ‖y ^ (p ^ f) - y‖ < 1) ∧
      u ∈ E ∧ ‖u‖ ≤ 1 ∧ ∀ i < f - 1, ‖u ^ (p ^ (f - 1)) - u ^ (p ^ i)‖ = 1 := by
  have : ProperSpace E := FiniteDimensional.proper ℚ_[p] E
  have hp : ‖(p : E)‖ < 1 := by
    change ‖(p : ℂ_[p])‖ < 1
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p])]
    exact (PadicComplex.norm_extends' p (p : ℚ_[p])).trans_lt Padic.norm_p_lt_one
  obtain ⟨f, u, hf, hall, hu, hsep⟩ := residue_aux p E hp
  exact ⟨f, u, hf, fun y hy hy' => hall ⟨y, hy⟩ hy', u.property, hu, hsep⟩

end Expo.Envelope

end
