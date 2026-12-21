module

public import DualTotal
public import StrongOverlapEntryCost
public import StrongOverlapTax
public import LevelAggregate

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset Filter Topology FibonacciPrimary FibonacciSort
theorem strong_entry_positive_sum {n : ℕ} (s : Assignment n) (z : Pick n) :
    (∑ i ∈ band n true, strongEntryCost s z (.inl (.inl i)) (z (.inl (.inl i)))) =
      289/4*squareMass n true-(∑ i ∈ band n true,dualDepthCost i (s.d i)) := by
  have he (i : RootIndex n) (hi : i ∈ band n true) :
      strongEntryCost s z (.inl (.inl i)) (z (.inl (.inl i))) = starDualCost i (s.d i) := by
    simp only [strongEntryCost,(mem_filter.mp hi).2,ite_true]
  rw [sum_congr rfl he]
  simp only [starDualCost_eq,squareMass]
  rw [sum_sub_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem strong_entry_negative_sum {n : ℕ} (s : Assignment n) (z : Pick n) :
    (∑ i ∈ band n false, strongEntryCost s z (.inl (.inl i)) (z (.inl (.inl i)))) =
      289/4*squareMass n false + (∑ i ∈ band n false, rightTax n (z (negRow (.inl i)))) -
        (∑ i ∈ band n false, loss n (radialFloor i) (s.d i)) -
        (∑ i ∈ band n false, strongHighGain n (radialFloor i) (negExponent z (.inl i))) := by
  have he (i : RootIndex n) (hi : i ∈ band n false) :
      strongEntryCost s z (.inl (.inl i)) (z (.inl (.inl i))) =
        289*(radial i)^2/4 + rightTax n (z (negRow (.inl i))) -
          loss n (radialFloor i) (s.d i) - strongHighGain n (radialFloor i) (negExponent z (.inl i)) := by
    simp only [strongEntryCost,(mem_filter.mp hi).2,Bool.false_eq_true,ite_false,negRow,negExponent,Sum.elim_inl]
  rw [sum_congr rfl he]
  unfold squareMass
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,mul_sum]
  have he : (∑ i ∈ band n false, 289*radial i^2/4) =
      ∑ i ∈ band n false, 289/4*radial i^2 := sum_congr rfl fun _ _ => by ring
  rw [he]

theorem strong_entry_sample_sum {n : ℕ} (s : Assignment n) (z : Pick n) :
    (∑ i : Grid n, strongEntryCost s z (.inl (.inr i)) (z (.inl (.inr i)))) =
      (gridCount n:ℝ)*(targetScale/(FibonacciSpacing.Numeric.ν:ℝ))*(n:ℝ)^2 +
        (∑ i : Grid n, rawSampleScore n i (s.Q i) (s.a i)) := by
  simp only [strongEntryCost,sampleCost,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem strong_entry_negjet_sum {n : ℕ} (s : Assignment n) (z : Pick n) :
    (∑ i : Fin (jetLength n), strongEntryCost s z (.inr (.inl i)) (z (.inr (.inl i)))) =
      (∑ i ∈ range (jetLength n), fee n i) +
        (∑ i : Fin (jetLength n),rightTax n (z (negRow (.inr i)))) -
        (∑ i : Fin (jetLength n),strongHighGain n n (negExponent z (.inr i))) - (∑ i : Fin (jetLength n), omittedLeftDebit z i) := by
  simp only [strongEntryCost,sum_add_distrib,sum_sub_distrib,negRow,negExponent,Sum.elim_inr,
    Fin.sum_univ_eq_sum_range (fee n)]

theorem strong_entry_decomposition {n : ℕ} (s : Assignment n) (z : Pick n) :
    (∑ i, strongEntryCost s z i (z i)) =
      289/4*(squareMass n true+squareMass n false) +
      (gridCount n:ℝ)*(targetScale/(FibonacciSpacing.Numeric.ν:ℝ))*(n:ℝ)^2 +
        ((∑ k, rawSampleScore n k (s.Q k) (s.a k)) -
          (∑ i ∈ band n true,dualDepthCost i (s.d i))) +
        ((∑ i ∈ divergentBand n,rightTax n (z (negRow i))) +
          (∑ j ∈ range (jetLength n),fee n j) -
          (∑ i ∈ band n false,loss n (radialFloor i) (s.d i))) -
        ((∑ i ∈ divergentBand n,strongHighGain n (life n i) (negExponent z i)) +
          (∑ i : Fin (jetLength n), omittedLeftDebit z i) +
          (∑ t : Fin (jetLength n),tailGain n t.val (exponent (z (.inr (.inr t)))))) := by
  change (∑ i : (RootIndex n ⊕ Grid n) ⊕ (Fin (jetLength n) ⊕ Fin (jetLength n)),
    strongEntryCost s z i (z i)) = _
  rw [Fintype.sum_sum_type,
    Fintype.sum_sum_type (f:=fun i : RootIndex n ⊕ Grid n => strongEntryCost s z (.inl i) (z (.inl i))),
    Fintype.sum_sum_type (f:=fun i : Fin (jetLength n) ⊕ Fin (jetLength n) => strongEntryCost s z (.inr i) (z (.inr i))),
    band_sum,strong_entry_positive_sum,strong_entry_negative_sum,strong_entry_sample_sum,strong_entry_negjet_sum]
  simp only [strongEntryCost,sum_neg_distrib,divergentBand,sum_disjSum,life,Sum.elim_inl,Sum.elim_inr]
  ring

end FibFrame.Gates
