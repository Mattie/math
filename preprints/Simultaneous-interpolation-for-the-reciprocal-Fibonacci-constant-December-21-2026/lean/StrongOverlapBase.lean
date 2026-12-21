module

public import StrongOverlapAggregate
public import IndividualEntries
public import ArchGoal

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass Finset
open scoped goldenRatio
namespace FibFrame.Gates
open Packed
open FibonacciSpacing FibonacciPrimary
open Filter
variable {n J N k : ℕ}
def StrongPriced (δ : ℝ) (e : Expansion n) : Prop :=
  ∀ t ∈ Fintype.piFinset (options n), Valid (assigned t) →
    ∀ z : Pick n, ∀ i : Row n,
      ‖pieceEntry e i (t i) (z i)‖ ≤
        Real.exp (jetPhiLog * (δ*(n:ℝ)^2 + strongEntryCost (assigned t) z i (z i)))

theorem strong_eventual_expansion {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (u v : ℤ), goodTest n u v →
      ∃ e : Expansion n, Realizes u v e ∧ StrongPriced δ e := by
  obtain ⟨A,_,hA⟩ := strong_divergent_single_entries
  obtain ⟨B,_,hB⟩ := mixed_estimate
  obtain ⟨C,_,hC⟩ := strong_taylor_selected
  filter_upwards [counts_all,hA,eventually_gt_atTop (0:ℕ),negligible_linear hδ A,negligible_linear hδ B,negligible_linear hδ C,
    verified_star_dual δ hδ,sampleGoal_proof δ hδ] with n hc hn hn0 h₁ h₂ h₃ hpos hs u v huv
  obtain ⟨Q,hQ,hM⟩ := hB n hc.1
  have hh : ∀ i : RootIndex n, ∃ c P, i ∈ band n true → StarDualData δ i c P := by
    intro i
    by_cases hi : i ∈ band n true
    · obtain ⟨c,P,h⟩ := hpos i hi
      exact ⟨c,P,fun _ => h⟩
    · exact ⟨0,⟨0,fun _ _ => 0⟩,fun h => (hi h).elim⟩
  choose c P hP using hh
  choose d U hU using hs u v huv
  let e : Expansion n := ⟨c,d,P,U,Q⟩
  refine ⟨e,⟨hQ,fun i hi => (hP i hi).1,fun i => (hU i).1⟩,?_⟩
  intro t ht hv z i
  let q := z i
  let s := assigned t
  have hq := Nat.le_of_lt_succ (exponent_lt q)
  have hd := hn (side q) (exponent q) (hq.trans hc.2.2.1)
  rcases i with (i|i)|(a|a)
  · cases hi : i.1.val.1.positive
    · have hi' : i ∈ band n false := mem_filter.mpr ⟨mem_univ _,hi⟩
      have he : s.d i ≤ negCap n (radialFloor i) := by
        simpa only [gateCap,hi,Bool.false_eq_true,ite_false] using gate_choice_le ht i
      rw [pieceEntry,strongEntryCost,hi,ite_eq_right (by decide),ite_eq_right (by decide)]
      apply (hd.2 i hi' (s.d i) he).trans
      rw [Real.exp_le_exp,mul_add]
      exact add_le_add_left h₁ _
    · have hi' : i ∈ band n true := mem_filter.mpr ⟨mem_univ _,hi⟩
      rw [pieceEntry,strongEntryCost,hi,ite_eq_left rfl,ite_eq_left rfl]
      exact (hP i hi').2 _ _ (Nat.sub_le ..) _ (hv.pos_le i hi')
  · rw [pieceEntry,strongEntryCost]
    exact (hU i).2 _ _ (Nat.sub_le ..) _ _ (hv.sample_le i)
  · rw [pieceEntry,strongEntryCost]
    apply (hC n hn0 z a).trans
    rw [Real.exp_le_exp,mul_add]
    exact add_le_add_left h₃ _
  · rw [pieceEntry,strongEntryCost]
    apply (hM a q).trans
    rw [Real.exp_le_exp,mul_add,mul_neg,← sub_eq_add_neg]
    linarith only [h₂]

end FibFrame.Gates
