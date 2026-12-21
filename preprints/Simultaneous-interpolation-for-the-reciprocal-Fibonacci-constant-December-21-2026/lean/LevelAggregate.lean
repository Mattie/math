module

public import DualTotal
public import EntryCost
public import LevelOverlap
public import LevelLowAggregate
public import LevelPositive

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset Filter Topology FibonacciPrimary FibonacciSort

theorem rightTax_nonneg (n : ℕ) (q : Col n) : 0 ≤ rightTax n q := by
  unfold rightTax
  split
  · exact sum_nonneg fun _ _ => le_max_left _ _
  · exact le_rfl

theorem aggregateTax_bound {n : ℕ} (hn : topDeg n ≤ n) (z : Pick n) :
    (∑ i ∈ divergentBand n, rightTax n (z (negRow i))) ≤
      ∑ j ∈ range (n+1), tax n j := by
  let e : DivergentIndex n ↪ Col n := (negRowEmb n).trans z
  have he : (∑ i ∈ divergentBand n, rightTax n (z (negRow i))) =
      ∑ q ∈ (divergentBand n).map e, rightTax n q := by rw [sum_map]; rfl
  have hS : (∑ q ∈ (divergentBand n).map e, rightTax n q) ≤
      ∑ q : Col n, rightTax n q :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun q _ _ => rightTax_nonneg n q)
  have hc : (∑ q : Col n, rightTax n q) = ∑ j ∈ range (topDeg n+1), tax n j := by
    change (∑ q : Fin (topDeg n+1) ⊕ Fin (topDeg n+1), rightTax n q) = _
    rw [Fintype.sum_sum_type]
    simp only [rightTax,side,exponent,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,
      ite_false,ite_true,sum_const_zero,zero_add]
    exact Fin.sum_univ_eq_sum_range (tax n) _
  exact he.le.trans (hS.trans (hc.le.trans
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hn)) (fun _ _ _ =>
       sum_nonneg fun _ _ => le_max_left _ _))))

theorem entry_positive_sum {n : ℕ} (s : Assignment n) (z : Pick n) :
    (∑ i ∈ band n true, entryCost s (.inl (.inl i)) (z (.inl (.inl i)))) =
      289/4*squareMass n true-(∑ i ∈ band n true,dualDepthCost i (s.d i)) := by
  have he (i : RootIndex n) (hi : i ∈ band n true) :
      entryCost s (.inl (.inl i)) (z (.inl (.inl i))) = starDualCost i (s.d i) := by
    simp only [entryCost,(mem_filter.mp hi).2,ite_true]
  rw [sum_congr rfl he]
  simp only [starDualCost_eq,squareMass]
  rw [sum_sub_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem entry_negative_sum {n : ℕ} (s : Assignment n) (z : Pick n) :
    (∑ i ∈ band n false, entryCost s (.inl (.inl i)) (z (.inl (.inl i)))) =
      289/4*squareMass n false + (∑ i ∈ band n false, rightTax n (z (negRow (.inl i)))) -
        (∑ i ∈ band n false, loss n (radialFloor i) (s.d i)) -
        (∑ i ∈ band n false, highGain n (radialFloor i) (negExponent z (.inl i))) := by
  have he (i : RootIndex n) (hi : i ∈ band n false) :
      entryCost s (.inl (.inl i)) (z (.inl (.inl i))) =
        289*(radial i)^2/4 + rightTax n (z (negRow (.inl i))) -
          loss n (radialFloor i) (s.d i) - highGain n (radialFloor i) (negExponent z (.inl i)) := by
    simp only [entryCost,(mem_filter.mp hi).2,Bool.false_eq_true,ite_false,negRow,negExponent,Sum.elim_inl]
  rw [sum_congr rfl he]
  unfold squareMass
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,mul_sum]
  have he : (∑ i ∈ band n false, 289*radial i^2/4) =
      ∑ i ∈ band n false, 289/4*radial i^2 := sum_congr rfl fun _ _ => by ring
  rw [he]

theorem entry_sample_sum {n : ℕ} (s : Assignment n) (z : Pick n) :
    (∑ i : Grid n, entryCost s (.inl (.inr i)) (z (.inl (.inr i)))) =
      (gridCount n:ℝ)*(targetScale/(FibonacciSpacing.Numeric.ν:ℝ))*(n:ℝ)^2 +
        (∑ i : Grid n, rawSampleScore n i (s.Q i) (s.a i)) := by
  simp only [entryCost,sampleCost,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem entry_negjet_sum {n : ℕ} (s : Assignment n) (z : Pick n) :
    (∑ i : Fin (jetLength n), entryCost s (.inr (.inl i)) (z (.inr (.inl i)))) =
      (∑ i ∈ range (jetLength n), fee n i) +
        (∑ i : Fin (jetLength n),rightTax n (z (negRow (.inr i)))) -
        (∑ i : Fin (jetLength n),highGain n n (negExponent z (.inr i))) := by
  simp only [entryCost,sum_add_distrib,sum_sub_distrib,negRow,negExponent,Sum.elim_inr,
    Fin.sum_univ_eq_sum_range (fee n)]

theorem entry_decomposition {n : ℕ} (s : Assignment n) (z : Pick n) :
    (∑ i, entryCost s i (z i)) =
      289/4*(squareMass n true+squareMass n false) +
      (gridCount n:ℝ)*(targetScale/(FibonacciSpacing.Numeric.ν:ℝ))*(n:ℝ)^2 +
        ((∑ k, rawSampleScore n k (s.Q k) (s.a k)) -
          (∑ i ∈ band n true,dualDepthCost i (s.d i))) +
        ((∑ i ∈ divergentBand n,rightTax n (z (negRow i))) +
          (∑ j ∈ range (jetLength n),fee n j) -
          (∑ i ∈ band n false,loss n (radialFloor i) (s.d i))) -
        ((∑ i ∈ divergentBand n,highGain n (life n i) (negExponent z i)) +
          (∑ t : Fin (jetLength n),tailGain n t.val (exponent (z (.inr (.inr t)))))) := by
  change (∑ i : (RootIndex n ⊕ Grid n) ⊕ (Fin (jetLength n) ⊕ Fin (jetLength n)),
    entryCost s i (z i)) = _
  rw [Fintype.sum_sum_type,
    Fintype.sum_sum_type (f:=fun i : RootIndex n ⊕ Grid n => entryCost s (.inl i) (z (.inl i))),
    Fintype.sum_sum_type (f:=fun i : Fin (jetLength n) ⊕ Fin (jetLength n) => entryCost s (.inr i) (z (.inr i))),
    band_sum,entry_positive_sum,entry_negative_sum,entry_sample_sum,entry_negjet_sum]
  simp only [entryCost,sum_neg_distrib,divergentBand,sum_disjSum,life,Sum.elim_inl,Sum.elim_inr]
  ring

end FibFrame.Gates
