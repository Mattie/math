module

public import StarDualGate
public import ExpansionCount
public import JetPositiveGate
public import JetPositiveSample

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass Finset
open scoped goldenRatio
namespace FibFrame.Gates
open Packed
open FibonacciSpacing FibonacciPrimary
variable {n J N k : ℕ}

open Filter

def Priced (δ : ℝ) (e : Expansion n) : Prop :=
  ∀ t ∈ Fintype.piFinset (options n), Valid (assigned t) →
    ∀ i : Row n, ∀ q : Col n,
      ‖pieceEntry e i (t i) q‖ ≤
        Real.exp (jetPhiLog * (δ*(n:ℝ)^2 + entryCost (assigned t) i q))

theorem negligible_linear {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ) ≤ jetPhiLog*(δ*(n:ℝ)^2) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (C/(jetPhiLog*δ))
  filter_upwards [eventually_ge_atTop N] with n hn
  have h : C < (n:ℝ)*(jetPhiLog*δ) := (div_lt_iff₀ (mul_pos jetPhiLog_pos hδ)).mp
    (hN.trans_le (by exact_mod_cast hn))
  linarith only [mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg n)]

theorem eventual_expansion {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (u v : ℤ), goodTest n u v →
      ∃ e : Expansion n, Realizes u v e ∧ Priced δ e := by
  obtain ⟨A,_,hA⟩ := divergent_single_entries
  obtain ⟨B,_,hB⟩ := mixed_estimate
  filter_upwards [counts_all,hA,negligible_linear hδ A,negligible_linear hδ B,
    verified_star_dual δ hδ,sampleGoal_proof δ hδ] with n hc hn h₁ h₂ hpos hs u v huv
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
  intro t ht hv i q
  let s := assigned t
  have hq := Nat.le_of_lt_succ (exponent_lt q)
  have hd := hn (side q) (exponent q) (hq.trans hc.2.2.1)
  rcases i with (i|i)|(a|a)
  · cases hi : i.1.val.1.positive
    · have hi' : i ∈ band n false := mem_filter.mpr ⟨mem_univ _,hi⟩
      have he : s.d i ≤ negCap n (radialFloor i) := by
        simpa only [gateCap,hi,Bool.false_eq_true,ite_false] using gate_choice_le ht i
      rw [pieceEntry,entryCost,hi,ite_eq_right (by decide),ite_eq_right (by decide)]
      apply (hd.2 i hi' (s.d i) he).trans
      rw [Real.exp_le_exp,mul_add]
      exact add_le_add_left h₁ _
    · have hi' : i ∈ band n true := mem_filter.mpr ⟨mem_univ _,hi⟩
      rw [pieceEntry,entryCost,hi,ite_eq_left rfl,ite_eq_left rfl]
      exact (hP i hi').2 _ _ (Nat.sub_le ..) _ (hv.pos_le i hi')
  · rw [pieceEntry,entryCost]
    exact (hU i).2 _ _ (Nat.sub_le ..) _ _ (hv.sample_le i)
  · rw [pieceEntry,entryCost]
    apply (hd.1 a.val a.isLt).trans
    rw [Real.exp_le_exp,mul_add]
    exact add_le_add_left h₁ _
  · rw [pieceEntry,entryCost]
    apply (hM a q).trans
    rw [Real.exp_le_exp,mul_add,mul_neg,← sub_eq_add_neg]
    linarith only [h₂]

end FibFrame.Gates
