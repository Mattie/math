module

public import IndexPlusNegCredit
public import IndexLiftCharge

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciPrimary FibonacciSpacing FibonacciSample Filter Topology
open scoped BigOperators goldenRatio
namespace FibFrame.Gates

private theorem indexLiftScopedParameters {p d : ℕ} (hd : 400 < d) (hp : p ∈ newPrimes d) :
    IndexRootParameters p (Nat.fib d |>.factorization p) d := by
  obtain ⟨hprime,hFib,hmin,_⟩ := new_exponent (by omega) hp
  have h₂ : ¬p ∣ 2 := hmin 3 (by decide) (by omega)
  have h₅ : ¬p ∣ 5 := hmin 5 (by decide) (by omega)
  have h₇ : ¬p ∣ 7 := fun h₇ => hmin 8 (by decide) (by omega)
    (h₇.trans (by decide : 7 ∣ Nat.fib 8))
  have hfib : Nat.fib d ≠ 0 := (Nat.fib_pos.mpr (by omega)).ne'
  exact ⟨by omega,hp,h₂,h₅,hprime.not_dvd_mul h₂ h₇,
    hprime.factorization_pos_of_dvd hfib hFib,le_rfl⟩

theorem indexLift_eightNeg_degree {p e d : ℕ} (h : IndexRootParameters p e d) (r : ℕ) :
    ¬ p ∣ indexParentDegree Mode.eightNeg r := by
  change ¬ p ∣ 16 / (if 4 ∣ r then 4 else 2)
  split
  · change ¬ p ∣ 2^2
    exact fun hp => h.prime_two (h.prime_nat.dvd_of_dvd_pow hp)
  · change ¬ p ∣ 2^3
    exact fun hp => h.prime_two (h.prime_nat.dvd_of_dvd_pow hp)

/-- A label in C contributes one additional copy of its ordinary charge. -/
def indexLiftScopedCredit (n : ℕ) (L C : ℕ → IndexCellNumber n → Finset IndexLabel) : Charges n :=
  fun i => indexScopedCredit n L i * indexScopedCredit n C i

theorem indexLiftScopedCredit_pos (n : ℕ) (L C : ℕ → IndexCellNumber n → Finset IndexLabel)
    (i : IndexCellNumber n) : 0 < indexLiftScopedCredit n L C i :=
  Nat.mul_pos (indexScopedCredit_pos n L i) (indexScopedCredit_pos n C i)

theorem indexLiftScopedCredit_eq (n : ℕ) (L C : ℕ → IndexCellNumber n → Finset IndexLabel)
    (i : IndexCellNumber n) :
    indexLiftScopedCredit n L C i =
      ∏ d ∈ indexChargeRanks n, primaryPower d^(2*((L d i).card+(C d i).card)) := by
  unfold indexLiftScopedCredit indexScopedCredit
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro d _
  rw [Nat.mul_add,pow_add]

theorem indexLiftScopedCredit_legal (n : ℕ) (L C : ℕ → IndexCellNumber n → Finset IndexLabel)
    (hA : ∀ {p e d}, IndexRootParameters p e d → ¬ p ∣ indexPivotData.c.natAbs →
      400 < d → ∀ i a, a ∈ L d i → IndexCharged (indexCells n) i p e d a)
    (hC : ∀ {p e d}, IndexRootParameters p e d → ¬ p ∣ indexPivotData.c.natAbs →
      400 < d → ∀ i a, a ∈ C d i → IndexDoubleCharged (indexCells n) i p e d a)
    (hSub : ∀ d i, C d i ⊆ L d i)
    (hNeg : ∀ d i, (C d i).Nonempty → (indexCells n i).1 = Mode.eightNeg)
    (hSep : ∀ d, 0 < d → ∀ i a b, a ∈ L d i → b ∈ L d i → a ≠ b → indexLabelSeparated d a b) :
    legal (indexLiftScopedCredit n L C) := by
  intro i
  rw [indexLiftScopedCredit_eq]
  apply indexProd_dvd_of_coprime
  · intro a ha b hb hab
    exact (primaryPower_coprime (by have := (Finset.mem_Ioc.mp ha).1; omega)
      (by have := (Finset.mem_Ioc.mp hb).1; omega) hab).pow _ _
  · intro d hd
    have hd₀ := (Finset.mem_Ioc.mp hd).1
    have hd₁ : 400 < d := (le_max_left _ _).trans_lt hd₀
    have hd₂ : indexPivotData.c.natAbs^2 < d := (le_max_right _ _).trans_lt hd₀
    unfold primaryPower
    rw [← Finset.prod_pow]
    apply indexProd_dvd_of_coprime
    · intro p hp q hq hn
      simp only [← pow_mul]
      exact ((Nat.coprime_primes (indexLiftScopedParameters hd₁ hp).prime_nat
        (indexLiftScopedParameters hd₁ hq).prime_nat).mpr hn).pow _ _
    · intro p hp
      have h := indexLiftScopedParameters hd₁ hp
      have hrank : ¬ p ∣ indexPivotData.c.natAbs := Nat.not_dvd_of_pos_of_lt
        (Int.natAbs_pos.mpr indexPivotData.nonzero) (indexRoot_large_prime h _ hd₂)
      have hcharge : p^(2*(Nat.fib d).factorization p*((L d i).card+(C d i).card)) ∣
          (indexDivided (indexCells n) i).index := by
        by_cases hEmpty : (C d i).Nonempty
        · exact indexDivided_charge_lift (indexCells_inj n) (indexCells_allowed n)
            (indexCells_height n) h i (L d i) (C d i) (hSub d i)
            (by rw [hNeg d i hEmpty]; exact indexLift_eightNeg_degree h _)
            (hA h hrank hd₁ i) (hC h hrank hd₁ i)
            (fun a ha b hb => hSep d h.d_pos i a b ha hb)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty,Finset.card_empty,add_zero]
          exact indexDivided_charge (indexCells_inj n) (indexCells_allowed n)
            (indexCells_height n) h i (L d i) (hA h hrank hd₁ i)
            (fun a ha b hb => hSep d h.d_pos i a b ha hb)
      rw [← pow_mul,(new_exponent h.d_pos hp).2.2.2]
      convert hcharge using 2
      ring

theorem indexLiftScopedCredit_ratio (n : ℕ) (L C : ℕ → IndexCellNumber n → Finset IndexLabel) :
    Real.log (((∏ i, indexLiftScopedCredit n L C i):ℕ):ℝ)/(2*(n:ℝ)^3*Real.log φ) =
      (∑ d ∈ indexChargeRanks n,
        primaryAtom d * (((∑ i, ((L d i).card+(C d i).card)):ℕ):ℝ))/(n:ℝ)^3 := by
  unfold indexLiftScopedCredit
  rw [Finset.prod_mul_distrib,Nat.cast_mul,Real.log_mul,add_div,indexScopedCredit_ratio,
    indexScopedCredit_ratio,← add_div,← Finset.sum_add_distrib]
  · apply congrArg (fun x : ℝ => x/(n:ℝ)^3)
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_add_distrib,Nat.cast_add,mul_add]
  · exact_mod_cast (Finset.prod_pos (fun i _ => indexScopedCredit_pos n L i)).ne'
  · exact_mod_cast (Finset.prod_pos (fun i _ => indexScopedCredit_pos n C i)).ne'

end FibFrame.Gates
