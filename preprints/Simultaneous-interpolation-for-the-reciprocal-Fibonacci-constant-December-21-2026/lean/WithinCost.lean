module

public import RootResultant

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass Finset
open scoped goldenRatio
namespace FibFrame.Gates
open Packed

variable {N : ℕ}

def bandWeight (K : ℝ) (b c : Cell) : ℝ :=
  if b.1.positive = c.1.positive then pairCharge K b c else 0

theorem twice_charge {K : ℝ} (hK : 0 ≤ K) (b : Fin N → Cell) :
    (∑ i, ∑ j, bandWeight K (b i) (b j)) ≤ 2*(∑ i, singleCharge K b i) := by
  let w : Fin N → Fin N → ℝ := fun i j =>
    if j < i ∧ (b j).1.positive = (b i).1.positive then pairCharge K (b i) (b j) else 0
  have he : ∀ i, singleCharge K b i = ∑ j, w i j := fun i => by
    rw [singleCharge,indexEarlier,sum_filter]
  have hdiag (i : Fin N) : pairCharge K (b i) (b i) ≤ 0 := by
    apply sum_nonpos
    intro j _
    apply sum_nonpos
    intro k _
    simpa using neg_nonpos.mpr hK
  calc
    _ ≤ ∑ i, ∑ j, (w i j + w j i) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rcases lt_trichotomy i j with h|h|h
      · simp [w,bandWeight,h,not_lt_of_ge h.le,pairCharge_comm K (b i) (b j)]
      · subst j
        simpa [w,bandWeight] using hdiag i
      · simp [w,bandWeight,h,not_lt_of_ge h.le,eq_comm (a:=(b j).1.positive)]
    _ = _ := by
      simp_rw [sum_add_distrib,he]
      rw [two_mul,sum_comm (f:=fun i j => w j i)]

def familySpread (n : ℕ) (pos : Bool) (K : ℝ) : ℝ :=
  ∑ i ∈ band n pos, ∑ j ∈ band n pos, (jetPhiLog*|radial i-radial j| - K)

theorem band_decomp (n : ℕ) (K : ℝ) :
    familySpread n true K + familySpread n false K =
      ∑ i : RootIndex n, ∑ j : RootIndex n,
        if i.1.val.1.positive = j.1.val.1.positive then jetPhiLog*|radial i-radial j| - K else 0 := by
  unfold familySpread band
  simp only [sum_filter]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases hi : i.1.val.1.positive <;>
    simp only [Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,zero_add,add_zero] <;>
    exact sum_congr rfl fun j _ => by cases j.1.val.1.positive <;> rfl

theorem charge_per_root (n : ℕ) (K : ℝ) :
    familySpread n true K + familySpread n false K =
      ∑ i, ∑ j, bandWeight K (indexCells n i) (indexCells n j) := by
  rw [band_decomp,Fintype.sum_sigma]
  refine Fintype.sum_equiv (indexOrder n).symm _ _ ?_
  intro b
  have hb : indexCells n ((indexOrder n).symm b) = b.val := by simp [indexCells]
  rw [hb]
  simp_rw [Fintype.sum_sigma (α:=fun c : (cells n : Type) => Fiber c.val)]
  rw [sum_comm]
  refine Fintype.sum_equiv (indexOrder n).symm _ _ ?_
  intro c
  have hc : indexCells n ((indexOrder n).symm c) = c.val := by simp [indexCells]
  rw [hc]
  by_cases h : b.val.1.positive = c.val.1.positive <;> simp [radial,h,bandWeight,pairCharge]

theorem within_bound (n : ℕ) {K : ℝ} (hK : 0 ≤ K) (hs : Separated K) :
    familySpread n true K + familySpread n false K ≤ 2*Real.log (within n) := by
  rw [charge_per_root]
  apply (twice_charge hK (indexCells n)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hw : Real.exp (∑ i, singleCharge K (indexCells n) i) ≤ (within n:ℝ) := by
    rw [Real.exp_sum,within,Nat.cast_prod]
    exact prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
      (fun i _ => single_bound hs (indexCells_inj n) (indexCells_allowed n) i)
  simpa using Real.log_le_log (Real.exp_pos _) hw

end FibFrame.Gates
