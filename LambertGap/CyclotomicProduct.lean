module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

/-! Multiplicity and divisibility for products of cyclotomic powers. -/

open Polynomial

namespace LambertGap.RootLocal

noncomputable def cyclotomicProduct (R : Type*) [CommRing R] (L : ℕ) (a : ℕ → ℕ) : R[X] :=
  ∏ i ∈ Finset.range L, cyclotomic (i + 1) R ^ a (i + 1)

theorem cyclotomicProduct_monic (R : Type*) [CommRing R] (L : ℕ) (a : ℕ → ℕ) :
    (cyclotomicProduct R L a).Monic := by
  apply monic_prod_of_monic
  intro i hi
  exact (cyclotomic.monic _ R).pow _

theorem map_cyclotomicProduct {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (L : ℕ) (a : ℕ → ℕ) :
    (cyclotomicProduct R L a).map f = cyclotomicProduct S L a := by
  simp only [cyclotomicProduct, Polynomial.map_prod, Polynomial.map_pow, map_cyclotomic]

theorem cyclotomic_distinct_roots {K : Type*} [Field K] [CharZero K]
    {e d : ℕ} (he : 0 < e) (hd : 0 < d) (hne : e ≠ d) {ζ : K}
    (hζ : (cyclotomic e K).IsRoot ζ) : ¬ (cyclotomic d K).IsRoot ζ := by
  intro h
  exact hne (((isRoot_cyclotomic_iff_charZero he).mp hζ).eq_orderOf.trans
    ((isRoot_cyclotomic_iff_charZero hd).mp h).eq_orderOf.symm)

private theorem multiplicity_cyclotomic {K : Type*} [Field K] [CharZero K]
    {e d : ℕ} (he : 0 < e) (hd : 0 < d) {ζ : K} (hζ : IsPrimitiveRoot ζ e) :
    (cyclotomic d K).rootMultiplicity ζ = if d = e then 1 else 0 := by
  classical
  by_cases hde : d = e
  · subst d
    let : NeZero (e : K) := ⟨Nat.cast_ne_zero.mpr he.ne'⟩
    rw [ite_eq_left rfl, ← count_roots]
    exact Multiset.count_eq_one_of_mem (roots_cyclotomic_nodup (n := e) (R := K))
      ((mem_roots (cyclotomic.monic e K).ne_zero).mpr
        ((isRoot_cyclotomic_iff_charZero he).mpr hζ))
  · rw [ite_eq_right hde]
    apply rootMultiplicity_eq_zero
    exact cyclotomic_distinct_roots he hd (Ne.symm hde)
      ((isRoot_cyclotomic_iff_charZero he).mpr hζ)

private theorem multiplicity_product_sum {K : Type*} [Field K]
    (L : ℕ) (a : ℕ → ℕ) (ζ : K) :
    (cyclotomicProduct K L a).rootMultiplicity ζ =
      ∑ i ∈ Finset.range L, a (i+1) * (cyclotomic (i+1) K).rootMultiplicity ζ := by
  classical
  induction L with
  | zero => simp [cyclotomicProduct]
  | succ L ih =>
    simp only [cyclotomicProduct, Finset.prod_range_succ] at *
    have hn : (∏ i ∈ Finset.range L, cyclotomic (i+1) K ^ a (i+1)) *
        cyclotomic (L+1) K ^ a (L+1) ≠ 0 :=
      mul_ne_zero (cyclotomicProduct_monic K L a).ne_zero
        (pow_ne_zero _ (cyclotomic.monic (L+1) K).ne_zero)
    rw [rootMultiplicity_mul hn, ih, Finset.sum_range_succ]
    congr 1
    rw [← count_roots, roots_pow, Multiset.count_nsmul, count_roots]

theorem rootMultiplicity_cyclotomicProduct {K : Type*} [Field K] [CharZero K]
    {e L : ℕ} (he : 0 < e) (heL : e ≤ L) {ζ : K} (hζ : IsPrimitiveRoot ζ e)
    (a : ℕ → ℕ) : (cyclotomicProduct K L a).rootMultiplicity ζ = a e := by
  classical
  rw [multiplicity_product_sum]
  rw [Finset.sum_eq_single (e-1)]
  · rw [Nat.sub_add_cancel he, multiplicity_cyclotomic he he hζ, ite_eq_left rfl, mul_one]
  · intro b hb hbe
    rw [multiplicity_cyclotomic he (Nat.succ_pos b) hζ, ite_eq_right (by omega), mul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

/-- Simultaneous multiplicity bounds at the primitive roots of all orders in
range give divisibility by the whole cyclotomic product. -/
theorem cyclotomicProduct_dvd_of_rootMultiplicity {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] (L : ℕ) (a : ℕ → ℕ) (P : K[X])
    (h : ∀ e, 0 < e → e ≤ L → ∀ ζ : K, IsPrimitiveRoot ζ e →
      a e ≤ P.rootMultiplicity ζ) : cyclotomicProduct K L a ∣ P := by
  classical
  by_cases hP : P = 0
  · simp [hP]
  have hC := (cyclotomicProduct_monic K L a).ne_zero
  apply (IsAlgClosed.dvd_iff_roots_le_roots hC hP).mpr
  rw [Multiset.le_iff_count]
  intro ζ
  rw [count_roots, count_roots]
  by_cases hζ : (cyclotomicProduct K L a).IsRoot ζ
  · have hm := (mem_roots hC).mpr hζ
    rw [cyclotomicProduct, roots_prod _ _ hC, Multiset.mem_bind] at hm
    obtain ⟨i, hi, hri⟩ := hm
    rw [roots_pow, Multiset.mem_nsmul] at hri
    have hp := (isRoot_cyclotomic_iff_charZero (Nat.succ_pos i)).mp
      ((mem_roots (cyclotomic.monic _ K).ne_zero).mp hri.2)
    have hiL : i+1 ≤ L := by have := Finset.mem_range.mp hi; omega
    rw [rootMultiplicity_cyclotomicProduct (Nat.succ_pos i) hiL hp]
    exact h (i+1) (Nat.succ_pos i) hiL ζ hp
  · rw [rootMultiplicity_eq_zero hζ]
    exact Nat.zero_le _

end LambertGap.RootLocal
