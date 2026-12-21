module

public import IndexLabelCount
public import PairedEstimate
public import PrimaryCoprime

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciPrimary FibonacciSpacing FibonacciSample Filter Topology
open scoped BigOperators goldenRatio
namespace FibFrame.Gates

theorem indexProd_dvd_of_coprime {I : Type*} (s : Finset I) (a : I → ℕ) (z : ℕ)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (a i) (a j))
    (hd : ∀ i ∈ s, a i ∣ z) : (∏ i ∈ s, a i) ∣ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · exact Nat.Coprime.prod_right (fun j hj => hc i (Finset.mem_insert_self _ _)
        j (Finset.mem_insert_of_mem hj) (fun he => hi (he ▸ hj)))
    · exact hd i (Finset.mem_insert_self _ _)
    · exact ih (fun j hj k hk hne => hc j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hne)
        (fun j hj => hd j (Finset.mem_insert_of_mem hj))

def indexRankCutoff : ℕ := max 400 (indexPivotData.c.natAbs^2)

def indexChargeRanks (n : ℕ) : Finset ℕ := Finset.Ioc indexRankCutoff (100*n)

private theorem indexParameters_of_large_rank {p d : ℕ} (hd : 400 < d) (hp : p ∈ newPrimes d) :
    IndexRootParameters p (Nat.fib d |>.factorization p) d := by
  obtain ⟨hprime,hFib,hmin,_⟩ := new_exponent (by omega) hp
  have h₂ : ¬p ∣ 2 := hmin 3 (by decide) (by omega)
  have h₅ : ¬p ∣ 5 := hmin 5 (by decide) (by omega)
  have h₇ : ¬p ∣ 7 := fun h₇ => hmin 8 (by decide) (by omega)
    (h₇.trans (by decide : 7 ∣ Nat.fib 8))
  have hfib : Nat.fib d ≠ 0 := (Nat.fib_pos.mpr (by omega)).ne'
  exact ⟨by omega,hp,h₂,h₅,hprime.not_dvd_mul h₂ h₇,
    hprime.factorization_pos_of_dvd hfib hFib,le_rfl⟩

def indexCrossCredit (n : ℕ) : Charges n := fun i =>
  ∏ d ∈ indexChargeRanks n, (primaryPower d)^(2*(indexLabels n d i).card)

theorem indexCrossCredit_pos (n : ℕ) (i : IndexCellNumber n) : 0 < indexCrossCredit n i :=
  Finset.prod_pos (fun d _ => Nat.pow_pos (primaryPower_pos d))

theorem indexCrossCredit_legal (n : ℕ) : legal (indexCrossCredit n) := by
  intro i
  unfold indexCrossCredit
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
      exact ((Nat.coprime_primes (indexParameters_of_large_rank hd₁ hp).prime_nat
        (indexParameters_of_large_rank hd₁ hq).prime_nat).mpr hn).pow _ _
    · intro p hp
      have h := indexParameters_of_large_rank hd₁ hp
      have hrank : ¬ p ∣ indexPivotData.c.natAbs := Nat.not_dvd_of_pos_of_lt
        (Int.natAbs_pos.mpr indexPivotData.nonzero) (indexRoot_large_prime h _ hd₂)
      have hcharge := indexDivided_charge (indexCells_inj n) (indexCells_allowed n)
        (indexCells_height n) h i (indexLabels n d i)
        (indexLabels_charged h indexPivotData hrank hd₁ i)
        (fun a ha b hb => indexLabels_separated h.d_pos i a b ha hb)
      rw [← pow_mul,(new_exponent h.d_pos hp).2.2.2]
      convert hcharge using 2; ring

theorem indexCrossCredit_log (n : ℕ) :
    Real.log (((∏ i, indexCrossCredit n i):ℕ):ℝ) =
      2*Real.log φ * (∑ d ∈ indexChargeRanks n, primaryAtom d * (indexLabelCount n d:ℝ)) := by
  have hLogφ : Real.log φ ≠ 0 := (Real.log_pos Real.one_lt_goldenRatio).ne'
  have hA (d : ℕ) : Real.log (primaryPower d:ℝ) = Real.log φ * primaryAtom d := by
    rw [primaryAtom_eq_log,MeasureScout.lg]
    push_cast
    field_simp
  have hInner (i : IndexCellNumber n) :
      Real.log (indexCrossCredit n i:ℝ) =
        ∑ d ∈ indexChargeRanks n, (2*Real.log φ) *
          (primaryAtom d * ((indexLabels n d i).card:ℝ)) := by
    unfold indexCrossCredit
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
    rw [← Finset.mul_sum,← Finset.mul_sum,indexLabelCount]
    push_cast
    rfl
  · intro i _
    exact_mod_cast (indexCrossCredit_pos n i).ne'

theorem indexCrossCredit_ratio (n : ℕ) :
    Real.log (((∏ i, indexCrossCredit n i):ℕ):ℝ)/(2*(n:ℝ)^3*Real.log φ) =
      (∑ d ∈ indexChargeRanks n, primaryAtom d * (indexLabelCount n d:ℝ))/(n:ℝ)^3 := by
  rw [indexCrossCredit_log]
  have hLogφ : Real.log φ ≠ 0 := (Real.log_pos Real.one_lt_goldenRatio).ne'
  rw [show 2*(n:ℝ)^3*Real.log φ = (2*Real.log φ)*(n:ℝ)^3 by ring]
  exact mul_div_mul_left _ _ (mul_ne_zero (by norm_num) hLogφ)

theorem index_crossing_prior {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ e : Charges n, legal e ∧
      0 < ∏ i, e i ∧
      (Numeric.prior:ℝ)-ε ≤
        Real.log (((∏ i, e i):ℕ):ℝ)/(2*(n:ℝ)^3*Real.log φ) := by
  filter_upwards [FibonacciMassCross.crossing_prior_from_counts indexRankCutoff 100 hε]
    with n hN
  refine ⟨indexCrossCredit n,indexCrossCredit_legal n,Finset.prod_pos (fun i _ => indexCrossCredit_pos n i),?_⟩
  rw [indexCrossCredit_ratio]
  apply hN (indexLabelCount n)
  intro d hd
  have hd' := (Finset.mem_Ioc.mp hd).1
  exact indexLabelCount_lower n d (by omega)


end FibFrame.Gates
