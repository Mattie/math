module

public import Padic
public import Orbit
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Finite

@[expose] public section

/-!
# A separated Frobenius orbit in a finite extension

Lift the minimal polynomial of a generator of the multiplicative group of the
field with `p ^ d` elements. Any root in the completed algebraic closure has
norm at most one. Its reduction has the same minimal polynomial as the original
generator, so it satisfies exactly the same relations between Frobenius powers.
-/

noncomputable section

namespace Expo.Degree

open Polynomial

/-- A multiplicative generator has distinct Frobenius powers up to index
`d - 1`. The assertion for `d = 1` has an empty range. -/
private theorem separated_generator (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d) :
    ∃ b : GaloisField p d, ∀ i < d - 1, b ^ (p ^ (d - 1)) ≠ b ^ (p ^ i) := by
  have hp : p.Prime := Fact.out
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField p d)ˣ)
  let b := (u : GaloisField p d)
  have ho : orderOf b = p ^ d - 1 := by
    unfold b
    rw [orderOf_units, hu, Nat.card_units, GaloisField.card p d (Nat.ne_of_gt hd)]
  refine ⟨b, fun i hi h => ?_⟩
  have hm : p ^ i < p ^ (d - 1) := Nat.pow_lt_pow_right hp.one_lt hi
  have hs : p ^ (d - 1) * 2 ≤ p ^ d := by
    calc
      _ ≤ p ^ (d - 1) * p := Nat.mul_le_mul_left _ hp.two_le
      _ = p ^ d := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have hl : p ^ (d - 1) < orderOf b := by
    have : 0 < p ^ i := pow_pos hp.pos _
    omega
  exact hm.ne' (pow_injOn_Iio_orderOf (x := b) hl (hm.trans hl) h)

/-- Equal minimal polynomials transport all polynomial relations, in
particular equalities between two powers. -/
private theorem separated_reduction {p d : ℕ} [Fact p.Prime]
    {R : Type*} [CommRing R] [Nontrivial R] [Algebra (ZMod p) R]
    (b : GaloisField p d) (hb : ∀ i < d - 1, b ^ (p ^ (d - 1)) ≠ b ^ (p ^ i))
    (a : R) (ha : aeval a (minpoly (ZMod p) b) = 0) :
    ∀ i < d - 1, a ^ (p ^ (d - 1)) ≠ a ^ (p ^ i) := by
  have h := IsIntegral.of_finite (ZMod p) b
  have he := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible h) ha (minpoly.monic h)
  intro i hi hi'
  let P : (ZMod p)[X] := X ^ (p ^ (d - 1)) - X ^ (p ^ i)
  have hz : aeval a P = 0 := by
    simp only [P, map_sub, map_pow, aeval_X, sub_eq_zero]
    exact hi'
  have hd : minpoly (ZMod p) b ∣ P := he.symm ▸ minpoly.dvd _ a hz
  have hz' : aeval b P = 0 := minpoly.dvd_iff.mp hd
  simp only [P, map_sub, map_pow, aeval_X, sub_eq_zero] at hz'
  exact hb i hi hz'

/-- Identify the integer algebra map inherited from completion with the
canonical integer cast before applying the norm and reduction lemmas. -/
private theorem eval_int_zero {p : ℕ} [Fact p.Prime] {f : ℤ[X]} {x : ℂ_[p]}
    (hx : aeval x f = 0) : eval₂ (Int.castRingHom ℂ_[p]) x f = 0 := by
  rw [aeval_def] at hx
  rwa [Subsingleton.elim (Int.castRingHom ℂ_[p]) (algebraMap ℤ ℂ_[p])]

/-- The leading term of a monic integer polynomial would dominate all the
other terms at any point outside the unit ball. -/
private theorem norm_root_le {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    {f : ℤ[X]} (hf : f.Monic) (hd : 0 < f.natDegree) {x : K}
    (hx : eval₂ (Int.castRingHom K) x f = 0) : ‖x‖ ≤ 1 := by
  by_contra! hn
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, hf.coeff_natDegree,
    map_one, one_mul, add_eq_zero_iff_eq_neg] at hx
  obtain ⟨i, hi, hs⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (show (Finset.range f.natDegree).Nonempty from ⟨0, Finset.mem_range.mpr hd⟩)
    (fun i => Int.castRingHom K (f.coeff i) * x ^ i)
  rw [hx, norm_neg, norm_pow, norm_mul, norm_pow] at hs
  have hc : ‖Int.castRingHom K (f.coeff i)‖ ≤ 1 :=
    IsUltrametricDist.norm_intCast_le_one K _
  exact (pow_lt_pow_right₀ hn (Finset.mem_range.mp hi)).not_ge
    (hs.trans (mul_le_of_le_one_left (pow_nonneg (norm_nonneg x) i) hc))

private theorem map_aeval_int {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : ℤ[X]) (x : R) : φ (aeval x f) = aeval (φ x) f := by
  simp [aeval_def, eval₂_eq_sum_range]

private theorem reduction_zero {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    {R : Type*} [CommRing R] (φ : Ball.integers K →+* R)
    (p : ℕ) [Algebra (ZMod p) R] (f : ℤ[X]) (x : Ball.integers K)
    (hx : eval₂ (Int.castRingHom K) (x : K) f = 0) :
    aeval (φ x) (f.map (algebraMap ℤ (ZMod p))) = 0 := by
  have hx' : aeval x f = 0 := by
    apply (Ball.integers K).subtype_injective
    rw [map_aeval_int, map_zero]
    exact hx
  rw [aeval_map_algebraMap, ← map_aeval_int, hx', map_zero]

private theorem orbit_norm (p d : ℕ) [Fact p.Prime]
    (b : GaloisField p d) (hb : ∀ i < d - 1, b ^ (p ^ (d - 1)) ≠ b ^ (p ^ i))
    (f : ℤ[X]) (hf : f.map (algebraMap ℤ (ZMod p)) = minpoly (ZMod p) b)
    (x : Ball.integers ℂ_[p]) (hx : aeval (x : ℂ_[p]) f = 0) :
    ∀ i < d - 1, ‖(x : ℂ_[p]) ^ (p ^ (d - 1)) - (x : ℂ_[p]) ^ (p ^ i)‖ = 1 := by
  let I := Ball.cut ℂ_[p] zero_lt_one
  let φ := Ideal.Quotient.mk I
  have hprime : I.IsPrime := Orbit.cut_prime
  have hp : p.Prime := Fact.out
  have hchar : CharP (↥(Ball.integers ℂ_[p]) ⧸ I) p := by
    apply (CharP.charP_iff_prime_eq_zero hp).mpr
    rw [← map_natCast φ]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [Ball.cut_mem]
    change ‖(p : ℂ_[p])‖ < 1
    rw [← map_natCast (PadicDisk.inclusion p), PadicDisk.norm_inclusion, PadicInt.norm_def,
      PadicInt.coe_natCast, Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  let := ZMod.algebra (↥(Ball.integers ℂ_[p]) ⧸ I) p
  have hz := reduction_zero φ p f x (eval_int_zero hx)
  rw [hf] at hz
  intro i hi
  apply Orbit.norm_eq_one (x := x ^ (p ^ (d - 1)) - x ^ (p ^ i))
  rw [map_sub, map_pow, map_pow, sub_ne_zero]
  exact separated_reduction b hb (φ x) hz i hi

/-- Some extension of degree at most `d` contains an integral element whose
`(d - 1)`-st Frobenius iterate differs modulo the maximal ideal from all earlier ones. -/
theorem orbit (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d) :
    ∃ (E : IntermediateField ℚ_[p] ℂ_[p]) (_ : FiniteDimensional ℚ_[p] E)
      (a : Ball.integers ℂ_[p]), Module.finrank ℚ_[p] E ≤ d ∧ (a : ℂ_[p]) ∈ E ∧
      ∀ i < d - 1, ‖(a : ℂ_[p]) ^ (p ^ (d - 1)) - (a : ℂ_[p]) ^ (p ^ i)‖ = 1 := by
  obtain ⟨b, hb⟩ := separated_generator p d hd
  have hbi := IsIntegral.of_finite (ZMod p) b
  obtain ⟨f, hf, hn, hm⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_surjective (ZMod.ringHom_surjective (algebraMap ℤ (ZMod p))) _)
    (minpoly.monic hbi)
  have hpos : 0 < f.natDegree := hn.symm ▸ minpoly.natDegree_pos hbi
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ_[p] f
    (fun he => hpos.ne' (natDegree_eq_zero_iff_degree_le_zero.mpr he.le))
  let a : Ball.integers ℂ_[p] := ⟨x, norm_root_le hm hpos (eval_int_zero hx)⟩
  have hq : aeval x (f.map (algebraMap ℤ ℚ_[p])) = 0 := by
    rw [aeval_map_algebraMap]
    exact hx
  have hi : IsIntegral ℚ_[p] x := ⟨_, hm.map (algebraMap ℤ ℚ_[p]), hq⟩
  refine ⟨IntermediateField.adjoin ℚ_[p] {x}, IntermediateField.adjoin.finiteDimensional hi,
    a, ?_, IntermediateField.mem_adjoin_simple_self _ _, orbit_norm p d b hb f hf a hx⟩
  rw [IntermediateField.adjoin.finrank hi]
  calc
    _ ≤ (f.map (algebraMap ℤ ℚ_[p])).natDegree :=
      natDegree_le_of_dvd (minpoly.dvd _ _ hq) (hm.map _).ne_zero
    _ ≤ f.natDegree := natDegree_map_le
    _ = (minpoly (ZMod p) b).natDegree := hn
    _ ≤ Module.finrank (ZMod p) (GaloisField p d) := minpoly.natDegree_le b
    _ = d := GaloisField.finrank p (Nat.ne_of_gt hd)

end Expo.Degree

end
