module

public import DualTotal
public import StrongOverlapPairDense
public import StrongOverlapDenseBase

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset Filter Topology FibonacciPrimary FibonacciSort
open FibonacciSpacing.Numeric
variable {n : ℕ}

def jointEntryCost (s : Assignment n) (z : Pick n) (i : Row n) (q : Col n) : ℝ :=
  match i with
  | .inr (.inr t) => -wholeTailGain n t.val (exponent q)
  | _ => strongEntryCost s z i q

theorem joint_cost_decomposition (s : Assignment n) (z : Pick n) :
    (∑ i, jointEntryCost s z i (z i)) =
      (∑ i, strongEntryCost s z i (z i))+
        (∑ t : Fin (jetLength n), tailGain n t.val (convExponent z t))-
        (∑ t : Fin (jetLength n), wholeTailGain n t.val (convExponent z t)) := by
  change (∑ i : (RootIndex n ⊕ Grid n) ⊕ (Fin (jetLength n) ⊕ Fin (jetLength n)),
    jointEntryCost s z i (z i)) = _
  simp only [Fintype.sum_sum_type,dense_conv_exponent_eq,jointEntryCost,strongEntryCost,sum_neg_distrib]
  ring

theorem joint_verified_entry_cost (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ s : Assignment n, Valid s → ∀ z : Pick n,
      (∑ i, jointEntryCost s z i (z i)) ≤ baseCost n+ε*(n:ℝ)^3 := by
  obtain ⟨C,hC⟩ := negative_low_aggregate
  obtain ⟨K,hK⟩ := exists_nat_gt (C/(ε/2))
  have hε' : 0 < ε/2 := by positivity
  filter_upwards [hC,dual_positive_aggregate star_wide star_sample_bound hε',joint_dense_saving,topDeg_le,
    overlap_hiStart_le_jet_eventually,eventually_ge_atTop K,eventually_gt_atTop (0:ℕ)] with n hnLow hnPos hnOverlap hnTop hnJ hnK hn0 s hs z
  have hTax := strong_aggregateTax_bound hn0 hnTop (hnJ.trans ((jetLength_le n).trans (Nat.le_succ n))) z
  have hL := hnLow s.d hs.neg_lower hs.neg_disjoint
  have hP := hnPos s.d s.Q s.a hs.pos_le hs.pos_disjoint hs.sample_le hs.sample_disjoint hs.mixed
  have hd : dualLimit = (FibonacciSpacing.Numeric.starSaving:ℝ) := by
    unfold dualLimit FibonacciSpacing.Numeric.starSaving
    push_cast
    ring
  rw [hd] at hP
  have hO := hnOverlap z
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hP' := (div_le_iff₀ (pow_pos hn' 3)).mp hP
  have hK' : C ≤ ε/2*(n:ℝ) := by
    have hK'' : (K:ℝ) ≤ n := by exact_mod_cast hnK
    have h := (div_lt_iff₀ hε').mp (hK.trans_le hK'')
    linarith
  have hErr := mul_le_mul_of_nonneg_right hK' (sq_nonneg (n:ℝ))
  rw [joint_cost_decomposition,strong_entry_decomposition,omittedLeftDebit_sum z hnJ]
  unfold baseCost commonCost sortingConstant overlapConstant minMass linearMass
  simp only [dense_conv_exponent_eq]
  nlinarith only [hTax,hL,hP',hO,hErr]

def JointPriced (δ : ℝ) (e : Expansion n) : Prop :=
  ∀ t ∈ Fintype.piFinset (options n), Valid (assigned t) →
    ∀ z : Pick n, ∀ i : Row n,
      ‖pieceEntry e i (t i) (z i)‖ ≤
        Real.exp (jetPhiLog * (δ*(n:ℝ)^2 + jointEntryCost (assigned t) z i (z i)))

theorem joint_eventual_expansion {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (u v : ℤ), goodTest n u v →
       ∃ e : Expansion n, Realizes u v e ∧ JointPriced δ e := by
  obtain ⟨A,_,hA⟩ := whole_mixed_estimate
  filter_upwards [strong_eventual_expansion hδ,negligible_linear hδ A,
    eventually_gt_atTop (0:ℕ)] with n hn hA' hn' u v huv
  obtain ⟨e,he,hp⟩ := hn u v huv
  obtain ⟨Q,hQ,hM⟩ := hA n hn'
  let E := {e with mix := Q}
  refine ⟨E,⟨hQ,he.2,he.3⟩,?_⟩
  intro t ht hv z i
  rcases i with (i|i)|(i|i)
  · exact hp t ht hv z (.inl (.inl i))
  · exact hp t ht hv z (.inl (.inr i))
  · exact hp t ht hv z (.inr (.inl i))
  · rw [pieceEntry,jointEntryCost]
    refine (hM i (z (.inr (.inr i)))).trans ?_
    rw [Real.exp_le_exp,mul_add,mul_neg,← sub_eq_add_neg]
    linarith only [hA']

theorem joint_priced_term {δ : ℝ} (hc : Fintype.card (Row n) ≤ n)
    {e : Expansion n} (he : JointPriced δ e)
    (hs : ∀ s : Assignment n, Valid s → ∀ z : Pick n,
      (∑ i, jointEntryCost s z i (z i)) ≤ baseCost n + δ*(n:ℝ)^3)
    (p : Pick n) (t : Row n → Choice) (ht : t ∈ Fintype.piFinset (options n)) (hv : Valid (assigned t))
    (σ : Equiv.Perm (Row n)) (hδ : 0 < δ) :
    (∏ i, ‖pieceEntry e i (t i) (p (σ i))‖) ≤
      Real.exp (jetPhiLog*(baseCost n + 2*δ*(n:ℝ)^3)) := by
  let z : Pick n := σ.toEmbedding.trans p
  have hh := prod_le_prod₀ (s:=univ) (fun _ _ => norm_nonneg _)
    (fun i _ => he t ht hv z i)
  apply hh.trans
  rw [← Real.exp_sum,← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Real.exp_le_exp]
  have hc' : (Fintype.card (Row n):ℝ) ≤ n := by exact_mod_cast hc
  apply mul_le_mul_of_nonneg_left _ jetPhiLog_pos.le
  linarith only [hs _ hv z,mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ δ*(n:ℝ)^2)]

theorem joint_verified_base (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u v : ℤ, goodTest n u v →
      ∀ p : Pick n, ‖baseDet n u v p‖ ≤ Real.exp (jetPhiLog*(baseCost n+ε*(n:ℝ)^3)) := by
  let δ := ε/3
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [joint_eventual_expansion hd,joint_verified_entry_cost δ hd,counts_all,
    eventually_ge_atTop (100:ℕ),negligible_linear hd 122] with n h ht hc hn h₀ u v hv p
  obtain ⟨e,he,hp⟩ := h u v hv
  refine (expansion_bound he p hn hc.2.2.2.2.2 (jetPhiLog*(baseCost n+2*δ*(n:ℝ)^3))
    (fun t hh hv σ => joint_priced_term hc.2.2.2.2.2 hp ht p t hh hv σ hd)).trans ?_
  exact Real.exp_le_exp.mpr (by
    have h' := mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg n)
    unfold δ at *
    linarith only [h'])

end FibFrame.Gates
