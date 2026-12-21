module

public import PointGap
public import MinorGoal

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass Finset
open scoped goldenRatio
namespace FibFrame.Gates
open Packed

open FibonacciSpacing
variable {N : ℕ}

theorem place_index (dual : Bool) (b : Fin N → Cell) (ha : ∀ i, allowed (b i).1 (b i).2)
    (i : Fin N) :
    placeMap dual (goldenOrderIncl (resultant (indexGate (b i)) (indexPrior b i))) =
      ∏ j ∈ indexEarlier b i, ∏ x : Fiber (b i), ∏ y : Fiber (b j),
        (site dual (b i) x - site dual (b j) y) := by
  rw [← resultant_map_map, ← resultant_map_map]
  change resultant ((G (b i).1 (b i).2).map (placeMap dual))
      ((inclPoly (indexPrior b i)).map (placeMap dual)) (indexGate (b i)).natDegree
      (indexPrior b i).natDegree = _
  have hd : (indexGate (b i)).natDegree = ((G (b i).1 (b i).2).map (placeMap dual)).natDegree :=
    (degree_complex (b i) _).symm
  have hp : ((inclPoly (indexPrior b i)).map (placeMap dual)).natDegree ≤ (indexPrior b i).natDegree :=
    natDegree_map_le.trans natDegree_map_le
  rw [hd,resultant_eq_prod_eval _ _ _ hp
    (IsAlgClosed.splits _),((G_monic _ _).map _).leadingCoeff,one_pow,one_mul,
    site_prod _ (ha i),Finset.prod_comm (s:=indexEarlier b i)]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [indexPrior,map_prod,Polynomial.map_prod,eval_prod]
  exact prod_congr rfl fun j _ => site_value dual (ha j) _

theorem paired_index (b : Fin N → Cell) (ha : ∀ i, allowed (b i).1 (b i).2)
    (i : Fin N) :
    (indexNormResultant b i:ℝ) =
      ∏ j ∈ indexEarlier b i, ∏ x : Fiber (b i), ∏ y : Fiber (b j),
        ‖point (b i) x - point (b j) y‖ * ‖(point (b i) x)⁻¹ - (point (b j) y)⁻¹‖ := by
  rw [indexNormResultant,norm_abs_pair,← jetComplex_norm,← jetComplex_norm]
  change ‖placeMap false (goldenOrderIncl (resultant (indexGate (b i)) (indexPrior b i)))‖ *
    ‖placeMap true (goldenOrderIncl (resultant (indexGate (b i)) (indexPrior b i)))‖ = _
  rw [place_index _ _ ha,place_index _ _ ha]
  simp only [site,ite_true,Bool.false_eq_true,ite_false,norm_prod,prod_mul_distrib]

theorem point_disjoint {b c : Cell} (hb : allowed b.1 b.2) (hc : allowed c.1 c.2)
    (hne : b ≠ c) (i : Fiber b) (j : Fiber c) : point b i ≠ point c j := by
  intro h
  have hp := point_eval c j
  rw [← h] at hp
  exact hne (Prod.ext (common_root hb hc (point_eval _ i) hp).1
    (common_root hb hc (point_eval _ i) hp).2)

def pairCharge (K : ℝ) (b c : Cell) : ℝ :=
  ∑ _i : Fiber b, ∑ _j : Fiber c, (jetPhiLog * |radius b - radius c| - K)

theorem pairCharge_comm (K : ℝ) (b c : Cell) : pairCharge K b c = pairCharge K c b := by
  unfold pairCharge
  rw [sum_comm,abs_sub_comm]

def singleCharge (K : ℝ) (b : Fin N → Cell) (i : Fin N) : ℝ :=
  ∑ j ∈ indexEarlier b i, pairCharge K (b i) (b j)

theorem single_bound {K : ℝ} (hK : Separated K) {b : Fin N → Cell}
    (hinj : Function.Injective b) (ha : ∀ i, allowed (b i).1 (b i).2) (i : Fin N) :
    Real.exp (singleCharge K b i) ≤ (indexNormResultant b i:ℝ) := by
  rw [paired_index b ha,singleCharge,Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
  intro j hj
  obtain ⟨_,hj,hs⟩ := mem_filter.mp hj
  rw [pairCharge,Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
  intro x _
  rw [Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
  intro y _
  have h := hK (ha i) (ha j) x y (point_disjoint (ha i) (ha j) (hinj.ne hj.ne') x y)
  have he : |signedRadius (b i) - signedRadius (b j)| = |radius (b i) - radius (b j)| := by
    rw [signedRadius,signedRadius,hs]
    split
    · rfl
    · rw [neg_sub_neg,abs_sub_comm]
  rwa [he] at h

end FibFrame.Gates
