module

public import Points
public import LevelDefs
public import JetGateReverseColumn

@[expose] public section

open Polynomial
open scoped PowerSeries

namespace FibFrame.Gates

open Packed Thin

noncomputable def divergentEntry (t : ℕ) (right : Bool) (j : ℕ) : ℂ :=
  if right then (if j ≤ t then plusComplex (PowerSeries.coeff (t-j) minusJet) else 0)
  else (if t = j then 1 else 0)

noncomputable def divergentGate {n : ℕ} (i : RootIndex n) :=
  jetGateColumn plusOrderComplex false (coordPoint i) (height i.1.val.1 i.1.val.2)
    (pick i.1.val.1 i.1.val.2)

noncomputable def divergentResidual {n : ℕ} (i : RootIndex n) (right : Bool) (j : ℕ) :=
  (coordPoint i)^j * (if right then (divergentGate i).2 else (divergentGate i).1) -
    ∑ t ∈ Finset.range (negCap n (radialFloor i)),
      (coordPoint i)^t * (divergentGate i).1 * divergentEntry t right j

theorem negative_coord_norm {n : ℕ} (i : RootIndex n) (hi : i.1.val.1.positive = false) :
    ‖coordPoint i‖ = Real.exp (-jetPhiLog*radial i) := by
  rw [coordPoint, point_norm (rootAllowed i), signedRadius, hi]
  simp [radial, mul_neg, neg_mul]

theorem divergentResidual_left {n : ℕ} (i : RootIndex n) (j : ℕ) :
    divergentResidual i false j =
      if j < negCap n (radialFloor i) then 0 else (coordPoint i)^j*(divergentGate i).1 := by
  unfold divergentResidual divergentEntry
  simp only [Bool.false_eq_true, ite_false, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs <;> simp

theorem divergentResidual_right {n : ℕ} (i : RootIndex n) (j : ℕ) :
    divergentResidual i true j = (coordPoint i)^j *
      ((divergentGate i).2 - (divergentGate i).1 *
        ((PowerSeries.map plusComplex minusJet).trunc (negCap n (radialFloor i)-j)).eval (coordPoint i)) := by
  let cap := negCap n (radialFloor i)
  let x := coordPoint i
  let u := divergentGate i
  let w := PowerSeries.map plusComplex minusJet
  have hEval (k : ℕ) : (w.trunc k).eval x =
      ∑ l ∈ Finset.range k, plusComplex (PowerSeries.coeff l minusJet)*x^l := by
    by_cases hz : w.trunc k = 0
    · rw [hz, eval_zero]
      symm
      apply Finset.sum_eq_zero
      intro l hl
      have h := congrArg (fun p : ℂ[X] => p.coeff l) hz
      dsimp only [w] at h
      rw [PowerSeries.coeff_trunc, ite_eq_left (Finset.mem_range.mp hl),
        PowerSeries.coeff_map, coeff_zero] at h
      rw [h,zero_mul]
    rw [Polynomial.eval_eq_sum_range' ((natDegree_lt_iff_degree_lt hz).mpr (PowerSeries.degree_trunc_lt w k))]
    apply Finset.sum_congr rfl
    intro l hl
    dsimp only [w]
    rw [PowerSeries.coeff_trunc, ite_eq_left (Finset.mem_range.mp hl), PowerSeries.coeff_map]
  change x^j*u.2 - (∑ t ∈ Finset.range cap, x^t*u.1*divergentEntry t true j) = _
  rw [hEval, Finset.mul_sum, mul_sub, Finset.mul_sum]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range cap) (fun t => j ≤ t) (fun t => x^t*u.1*divergentEntry t true j)]
  have hz : ∑ t ∈ (Finset.range cap).filter (fun t => ¬ j ≤ t), x^t*u.1*divergentEntry t true j = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    simp [divergentEntry, (Finset.mem_filter.mp ht).2]
  rw [hz, add_zero]
  refine Finset.sum_bij (fun t ht => t-j) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht₀,ht₁⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp ht₀; omega)
  · intro t ht v hv h
    have ht' := (Finset.mem_filter.mp ht).2
    have hv' := (Finset.mem_filter.mp hv).2
    omega
  · intro l hl
    have hl' := Finset.mem_range.mp hl
    exact ⟨j+l, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
  · intro t ht
    have ht' := (Finset.mem_filter.mp ht).2
    simp only [divergentEntry, ite_true, ite_eq_left ht']
    rw [← Nat.add_sub_of_le ht', pow_add, Nat.add_sub_cancel_left]
    ring

end FibFrame.Gates
