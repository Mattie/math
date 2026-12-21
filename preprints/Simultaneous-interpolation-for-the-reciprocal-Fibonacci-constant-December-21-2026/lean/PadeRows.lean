module

public import EntryCost
public import JetFibonacciPade

@[expose] public section

/- A unit triangular operation, with its own denominator on each row.
No bound on singular values is needed when expanding the determinant. -/
set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass Finset
open scoped goldenRatio
namespace FibFrame.Gates
open Packed
open FibonacciSpacing FibonacciPrimary
variable {n J N k : ℕ}

open scoped PowerSeries
abbrev Taylor (n : ℕ) := Fin (jetLength n)
abbrev Denominators (n : ℕ) := Taylor n → ℝ[X]

def cSeries (r : Bool) (l : ℕ) : ℝ⟦X⟧ :=
  if r then PowerSeries.X^l * PowerSeries.map goldenEmbPlus plusJet
  else PowerSeries.X^l

theorem cSeries_coeff (r : Bool) (l t : ℕ) :
    ((PowerSeries.coeff t (cSeries r l):ℝ):ℂ) = cEntry t r l := by
  cases r
  · simp only [cSeries,cEntry,flatJet,Bool.false_eq_true,ite_false,PowerSeries.coeff_X_pow]
    split <;> simp
  · simp only [cSeries,cEntry,flatJet,ite_true,PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_map]
    split
    · rfl
    · exact Complex.ofReal_zero

def lowerMix (Q : Denominators n) : Matrix (Taylor n) (Taylor n) ℂ :=
  Matrix.of (fun t k => if k ≤ t then ((Q t).coeff (t.val-k.val):ℂ) else 0)

theorem lowerMix_det (Q : Denominators n) (hq : ∀ t, (Q t).coeff 0 = 1) :
    (lowerMix Q).det = 1 := by
  have hl : (lowerMix Q).IsLowerTriangular := by
    intro i j hij
    exact ite_eq_right (not_le.mpr hij)
  rw [Matrix.det_of_isLowerTriangular _ hl]
  simp [lowerMix,hq]

def mixedEntry (Q : Denominators n) (t : Taylor n) (r : Bool) (l : ℕ) : ℂ :=
  ∑ k : Taylor n, lowerMix Q t k * cEntry k.val r l

theorem mixed_series (Q : Denominators n) (t : Taylor n) (r : Bool) (l : ℕ) :
    mixedEntry Q t r l =
      ((PowerSeries.coeff t.val (cSeries r l*(Q t:ℝ⟦X⟧)):ℝ):ℂ) := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Complex.ofReal_sum]
  let f := fun k : ℕ => if k ≤ t.val then
    ((Q t).coeff (t.val-k):ℂ) * cEntry k r l else 0
  have hh : mixedEntry Q t r l = ∑ k ∈ range (jetLength n), f k := by
    rw [mixedEntry,← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun k _ => by
      simp only [f,lowerMix,Matrix.of_apply,Fin.le_def,ite_mul,zero_mul]
  rw [hh,← sum_subset (range_mono t.isLt) (f:=f)]
  · refine sum_congr rfl fun k hk => ?_
    rw [show f k = _ from ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hk)),Complex.ofReal_mul,
      cSeries_coeff,mul_comm]
    simp
  · intro k _ hk
    exact ite_eq_right (fun h => hk (mem_range.mpr (Nat.lt_succ_of_le h)))

theorem mixed_right (Q : Denominators n) (t : Taylor n) (l : ℕ) (hl : l ≤ t.val) :
    mixedEntry Q t true l =
      ((PowerSeries.coeff (t.val-l) ((Q t:ℝ⟦X⟧)*PowerSeries.map goldenEmbPlus plusJet):ℝ):ℂ) := by
  rw [mixed_series,cSeries,ite_eq_left rfl,mul_assoc,mul_comm _ (Q t:ℝ⟦X⟧),
    PowerSeries.coeff_X_pow_mul',ite_eq_left hl]

theorem mixed_left (Q : Denominators n) (t : Taylor n) (l : ℕ) (hl : l ≤ t.val) :
    mixedEntry Q t false l = ((Q t).coeff (t.val-l):ℂ) := by
  rw [mixed_series,cSeries,ite_eq_right (by decide),PowerSeries.coeff_X_pow_mul',ite_eq_left hl]
  simp

end FibFrame.Gates
