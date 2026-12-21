module

public import IndexFourCharge
public import IndexSharedScoped

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciPrimary FibonacciSpacing FibonacciSample Filter Topology
open scoped BigOperators goldenRatio
namespace FibFrame.Gates

private theorem indexFourScopedParameters {p d : ℕ} (hd : 400 < d) (hp : p ∈ newPrimes d) :
    IndexRootParameters p (Nat.fib d |>.factorization p) d := by
  obtain ⟨hprime,hFib,hmin,_⟩ := new_exponent (by omega) hp
  have h₂ : ¬p ∣ 2 := hmin 3 (by decide) (by omega)
  have h₅ : ¬p ∣ 5 := hmin 5 (by decide) (by omega)
  have h₇ : ¬p ∣ 7 := fun h₇ => hmin 8 (by decide) (by omega)
    (h₇.trans (by decide : 7 ∣ Nat.fib 8))
  have hfib : Nat.fib d ≠ 0 := (Nat.fib_pos.mpr (by omega)).ne'
  exact ⟨by omega,hp,h₂,h₅,hprime.not_dvd_mul h₂ h₇,
    hprime.factorization_pos_of_dvd hfib hFib,le_rfl⟩

def indexFourScopedCredit (n : ℕ) (L C T U : ℕ → IndexCellNumber n → Finset IndexLabel) : Charges n :=
  fun i => indexMoreScopedCredit n L C T i * indexScopedCredit n U i

theorem indexFourScopedCredit_pos (n : ℕ) (L C T U : ℕ → IndexCellNumber n → Finset IndexLabel)
    (i : IndexCellNumber n) : 0 < indexFourScopedCredit n L C T U i :=
  Nat.mul_pos (indexMoreScopedCredit_pos n L C T i) (indexScopedCredit_pos n U i)

theorem indexFourScopedCredit_eq (n : ℕ) (L C T U : ℕ → IndexCellNumber n → Finset IndexLabel)
    (i : IndexCellNumber n) :
    indexFourScopedCredit n L C T U i =
      ∏ d ∈ indexChargeRanks n, primaryPower d^(2*((L d i).card+(C d i).card+(T d i).card+(U d i).card)) := by
  unfold indexFourScopedCredit indexScopedCredit
  rw [indexMoreScopedCredit_eq,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro d _
  simp only [Nat.mul_add,pow_add]

theorem indexFourScopedCredit_legal (n : ℕ) (L C T U : ℕ → IndexCellNumber n → Finset IndexLabel)
    (hA : ∀ {p e d}, IndexRootParameters p e d → e = (Nat.fib d).factorization p → ¬ p ∣ indexPivotData.c.natAbs →
      400 < d → ∀ i a, a ∈ L d i → IndexCharged (indexCells n) i p e d a)
    (hC : ∀ {p e d}, IndexRootParameters p e d → e = (Nat.fib d).factorization p → ¬ p ∣ indexPivotData.c.natAbs →
      400 < d → ∀ i a, a ∈ C d i → IndexDoubleCharged (indexCells n) i p e d a ∨
        IndexEndDoubleCharged (indexCells n) i p e d a)
    (hT : ∀ {p e d}, IndexRootParameters p e d → e = (Nat.fib d).factorization p →
      ¬ p ∣ indexPivotData.c.natAbs → 400 < d → ∀ i a, a ∈ T d i →
      IndexTripleCharged (indexCells n) i p e d a)
    (hU : ∀ {p e d}, IndexRootParameters p e d → e = (Nat.fib d).factorization p →
      ¬ p ∣ indexPivotData.c.natAbs → 400 < d → ∀ i a, a ∈ U d i →
      IndexFourthCharged (indexCells n) i p e d a)
    (hSub : ∀ d i, C d i ⊆ L d i)
    (hSubT : ∀ d i, T d i ⊆ C d i)
    (hSubU : ∀ d i, U d i ⊆ T d i)
    (hSep : ∀ d, 0 < d → ∀ i a b, a ∈ L d i → b ∈ L d i → a ≠ b → indexLabelSeparated d a b) :
    legal (indexFourScopedCredit n L C T U) := by
  intro i
  rw [indexFourScopedCredit_eq]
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
      exact ((Nat.coprime_primes (indexFourScopedParameters hd₁ hp).prime_nat
        (indexFourScopedParameters hd₁ hq).prime_nat).mpr hn).pow _ _
    · intro p hp
      have h := indexFourScopedParameters hd₁ hp
      have hrank : ¬ p ∣ indexPivotData.c.natAbs := Nat.not_dvd_of_pos_of_lt
        (Int.natAbs_pos.mpr indexPivotData.nonzero) (indexRoot_large_prime h _ hd₂)
      have hcharge : p^(2*(Nat.fib d).factorization p*((L d i).card+(C d i).card+(T d i).card+(U d i).card)) ∣
          (indexDivided (indexCells n) i).index := by
        have hdeg := indexMore_parent_degree_bounds (indexCells n i).1 (indexCells n i).2
        have hprime := indexRoot_large_prime h 16 (by omega)
        have hcop := Nat.not_dvd_of_pos_of_lt hdeg.1 (hdeg.2.trans_lt hprime)
        exact indexFour_charge (indexCells_inj n) (indexCells_allowed n)
          (indexCells_height n) h i (L d i) (C d i) (T d i) (U d i) (hSub d i) (hSubT d i) (hSubU d i) hcop
          (hA h rfl hrank hd₁ i) (hC h rfl hrank hd₁ i) (hT h rfl hrank hd₁ i) (hU h rfl hrank hd₁ i)
          (fun a ha b hb => hSep d h.d_pos i a b ha hb)
      rw [← pow_mul,(new_exponent h.d_pos hp).2.2.2]
      convert hcharge using 2
      ring

theorem indexFourScopedCredit_ratio (n : ℕ) (L C T U : ℕ → IndexCellNumber n → Finset IndexLabel) :
    Real.log (((∏ i, indexFourScopedCredit n L C T U i):ℕ):ℝ)/(2*(n:ℝ)^3*Real.log φ) =
      (∑ d ∈ indexChargeRanks n,
        primaryAtom d * (((∑ i, ((L d i).card+(C d i).card+(T d i).card+(U d i).card)):ℕ):ℝ))/(n:ℝ)^3 := by
  unfold indexFourScopedCredit
  rw [Finset.prod_mul_distrib,Nat.cast_mul,Real.log_mul,add_div,indexMoreScopedCredit_ratio,
    indexScopedCredit_ratio,← add_div,← Finset.sum_add_distrib]
  · apply congrArg (fun x : ℝ => x/(n:ℝ)^3)
    apply Finset.sum_congr rfl
    intro d _
    simp only [Finset.sum_add_distrib,Nat.cast_add,mul_add]
  · exact_mod_cast (Finset.prod_pos (fun i _ => indexMoreScopedCredit_pos n L C T i)).ne'
  · exact_mod_cast (Finset.prod_pos (fun i _ => indexScopedCredit_pos n U i)).ne'

end FibFrame.Gates
