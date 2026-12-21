module

public import IndexPlusNegCount

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciPrimary FibonacciSpacing FibonacciSample Filter Topology
open scoped BigOperators goldenRatio
namespace FibFrame.Gates

private theorem indexScopedParameters {p d : ℕ} (hd : 400 < d) (hp : p ∈ newPrimes d) :
    IndexRootParameters p (Nat.fib d |>.factorization p) d := by
  obtain ⟨hprime,hFib,hmin,_⟩ := new_exponent (by omega) hp
  have h₂ : ¬p ∣ 2 := hmin 3 (by decide) (by omega)
  have h₅ : ¬p ∣ 5 := hmin 5 (by decide) (by omega)
  have h₇ : ¬p ∣ 7 := fun h₇ => hmin 8 (by decide) (by omega)
    (h₇.trans (by decide : 7 ∣ Nat.fib 8))
  have hfib : Nat.fib d ≠ 0 := (Nat.fib_pos.mpr (by omega)).ne'
  exact ⟨by omega,hp,h₂,h₅,hprime.not_dvd_mul h₂ h₇,
    hprime.factorization_pos_of_dvd hfib hFib,le_rfl⟩

def indexScopedCredit (n : ℕ) (L : ℕ → IndexCellNumber n → Finset IndexLabel) : Charges n := fun i =>
  ∏ d ∈ indexChargeRanks n, (primaryPower d)^(2*(L d i).card)

theorem indexScopedCredit_pos (n : ℕ) (L : ℕ → IndexCellNumber n → Finset IndexLabel)
    (i : IndexCellNumber n) : 0 < indexScopedCredit n L i :=
  Finset.prod_pos (fun d _ => Nat.pow_pos (primaryPower_pos d))

theorem indexScopedCredit_legal (n : ℕ) (L : ℕ → IndexCellNumber n → Finset IndexLabel)
    (hA : ∀ {p e d}, IndexRootParameters p e d → ¬ p ∣ indexPivotData.c.natAbs →
      400 < d → ∀ i a, a ∈ L d i → IndexCharged (indexCells n) i p e d a)
    (hSep : ∀ d, 0 < d → ∀ i a b, a ∈ L d i → b ∈ L d i → a ≠ b → indexLabelSeparated d a b) :
    legal (indexScopedCredit n L) := by
  intro i
  unfold indexScopedCredit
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
      exact ((Nat.coprime_primes (indexScopedParameters hd₁ hp).prime_nat
        (indexScopedParameters hd₁ hq).prime_nat).mpr hn).pow _ _
    · intro p hp
      have h := indexScopedParameters hd₁ hp
      have hrank : ¬ p ∣ indexPivotData.c.natAbs := Nat.not_dvd_of_pos_of_lt
        (Int.natAbs_pos.mpr indexPivotData.nonzero) (indexRoot_large_prime h _ hd₂)
      have hcharge := indexDivided_charge (indexCells_inj n) (indexCells_allowed n)
        (indexCells_height n) h i (L d i)
        (hA h hrank hd₁ i)
        (fun a ha b hb => hSep d h.d_pos i a b ha hb)
      rw [← pow_mul,(new_exponent h.d_pos hp).2.2.2]
      convert hcharge using 2
      ring

theorem indexScopedCredit_log (n : ℕ) (L : ℕ → IndexCellNumber n → Finset IndexLabel) :
    Real.log (((∏ i, indexScopedCredit n L i):ℕ):ℝ) =
      2*Real.log φ * (∑ d ∈ indexChargeRanks n, primaryAtom d * (((∑ i, (L d i).card):ℕ):ℝ)) := by
  have hLogφ : Real.log φ ≠ 0 := (Real.log_pos Real.one_lt_goldenRatio).ne'
  have hA (d : ℕ) : Real.log (primaryPower d:ℝ) = Real.log φ * primaryAtom d := by
    rw [primaryAtom_eq_log,MeasureScout.lg]
    push_cast
    field_simp
  have hInner (i : IndexCellNumber n) :
      Real.log (indexScopedCredit n L i:ℝ) =
        ∑ d ∈ indexChargeRanks n, (2*Real.log φ) *
          (primaryAtom d * ((L d i).card:ℝ)) := by
    unfold indexScopedCredit
    push_cast
    rw [Real.log_prod]
    · apply Finset.sum_congr rfl
      intro d _
      rw [Real.log_pow,hA]
      push_cast
      ring
    · intro d _
      exact pow_ne_zero _ (by exact_mod_cast (primaryPower_pos d).ne')
  push_cast
  rw [Real.log_prod]
  · simp_rw [hInner]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.mul_sum,← Finset.mul_sum]
  · intro i _
    exact_mod_cast (indexScopedCredit_pos n L i).ne'

theorem indexScopedCredit_ratio (n : ℕ) (L : ℕ → IndexCellNumber n → Finset IndexLabel) :
    Real.log (((∏ i, indexScopedCredit n L i):ℕ):ℝ)/(2*(n:ℝ)^3*Real.log φ) =
      (∑ d ∈ indexChargeRanks n, primaryAtom d * (((∑ i, (L d i).card):ℕ):ℝ))/(n:ℝ)^3 := by
  rw [indexScopedCredit_log]
  have hLogφ : Real.log φ ≠ 0 := (Real.log_pos Real.one_lt_goldenRatio).ne'
  rw [show 2*(n:ℝ)^3*Real.log φ = (2*Real.log φ)*(n:ℝ)^3 by ring]
  exact mul_div_mul_left _ _ (mul_ne_zero (by norm_num) hLogφ)

def indexExtendedCredit (n : ℕ) : Charges n := indexScopedCredit n (indexExtendedLabels n)

theorem indexExtendedCredit_legal (n : ℕ) : legal (indexExtendedCredit n) :=
  indexScopedCredit_legal n _ (fun h hp hd => indexExtendedLabels_charged h indexPivotData hp hd)
    (fun _ => indexExtendedLabels_separated)

theorem index_extended_prior {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ e : Charges n, legal e ∧
      0 < ∏ i, e i ∧
      (Numeric.prior:ℝ)+(Numeric.supplement:ℝ)+(Numeric.reverseBonus:ℝ)-ε ≤
        Real.log (((∏ i, e i):ℕ):ℝ)/(2*(n:ℝ)^3*Real.log φ) := by
  filter_upwards [FibonacciMassCross.extended_prior_from_counts indexRankCutoff 114 hε]
    with n hN
  refine ⟨indexExtendedCredit n,indexExtendedCredit_legal n,
    Finset.prod_pos (fun i _ => indexScopedCredit_pos n _ i),?_⟩
  rw [indexExtendedCredit,indexScopedCredit_ratio]
  apply hN (indexExtendedCount n)
  intro d hd
  have hd' := (Finset.mem_Ioc.mp hd).1
  exact indexExtendedCount_lower n d (by omega)

end FibFrame.Gates
