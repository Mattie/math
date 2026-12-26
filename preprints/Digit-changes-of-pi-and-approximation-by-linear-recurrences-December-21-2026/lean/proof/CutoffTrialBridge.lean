import CutoffAssembly
import MeanTrialIndex

open Finset

namespace PiClose.Run

noncomputable section

variable {a d D : ℝ} {r : Run a d D}

def CutoffLattice.trialEquiv (lat : r.CutoffLattice) (hI : r.GrowthInterpolation)
    (b : ∀ H : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := r.W.K) r.growthDirection)
      r.growthV r.W.xCast H) (n : ℕ) :
    meanTrialIndex b r.W.κ (lat.cutoff n) ≃
      {p : MeanExp r.W.xCast × ℕ // cutoffOffset lat.order lat.k p < n} := by
  have hL : (0 : ℚ) < lat.L := by exact_mod_cast lat.L_pos
  have hv (i : Fin r.m) : 0 < r.growthV i := mul_pos (r.W.u_pos i) (r.W.xCast_pos i)
  have hiff (s : ℕ) (α : MeanExp r.W.xCast) :
      α ∈ (b (lat.cutoff n - (r.W.κ : ℚ)*s)).columns ↔
           cutoffOffset lat.order lat.k (α,s) < n := by
    rw [meanOrderIndex_columns_iff lat.L_pos lat.weights (fun i => (hv i).le)
      hI.K_pos r.W.xCast_pos]
    have hk := lat.k_eq
    change ((lat.order α : ℕ) : ℚ)/lat.L < (n : ℚ)/lat.L - (r.W.κ : ℚ)*s ↔
      lat.order α + lat.k*s < n
    rw [← hk, div_mul_eq_mul_div, lt_sub_iff_add_lt, ← add_div,
      div_lt_div_iff_of_pos_right hL]
    exact_mod_cast Iff.rfl
  exact
    { toFun := fun q => ⟨(q.2.val,q.1), (hiff q.1 q.2.val).1 q.2.property⟩
      invFun := fun p => ⟨p.val.2, ⟨p.val.1, (hiff p.val.2 p.val.1).2 p.property⟩⟩ }

theorem CutoffLattice.trial_sums (lat : r.CutoffLattice) (hI : r.GrowthInterpolation)
    (b : ∀ H : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := r.W.K) r.growthDirection)
      r.growthV r.W.xCast H) (n : ℕ) :
    let : Fintype (JetRows r.W.K (fun i => Fin.cases (r.W.κ : ℚ) r.growthV i) (lat.cutoff n)) :=
      meanJetRowsFintype (K := r.W.K) r.growthFullV hI.fullV_pos (lat.cutoff n)
    cutoffCount lat.order lat.k n =
      (Fintype.card (JetRows r.W.K (fun i => Fin.cases (r.W.κ : ℚ) r.growthV i) (lat.cutoff n)) : ℝ) ∧
    cutoffCost lat.order (fun i => (lat.L : ℝ)*r.cutoffOrdCost i) lat.k n =
      (lat.L : ℝ) * ∑ α ∈ meanTrialFinset b r.W.κ (lat.cutoff n),
        (jetWeight (r.growthFullW (r.W.κ : ℚ)) α.exponent : ℝ) := by
  classical
  let : Fintype (JetRows r.W.K (fun i => Fin.cases (r.W.κ : ℚ) r.growthV i) (lat.cutoff n)) :=
      meanJetRowsFintype (K := r.W.K) r.growthFullV hI.fullV_pos (lat.cutoff n)
  let e := lat.trialEquiv hI b n
  let ι := meanTrialIndex b r.W.κ (lat.cutoff n)
  let : Fintype ι := meanTrialIndexFintype b r.W.κ (lat.cutoff n)
  let emb : ι ↪ MeanExp r.W.xCast × ℕ :=
    e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let S := Finset.univ.map emb
  have hmem (p : MeanExp r.W.xCast × ℕ) : p ∈ S ↔ cutoffOffset lat.order lat.k p < n := by
    constructor
    · intro hp
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hp
      exact (e j).property
    · intro hp
      exact Finset.mem_map.2 ⟨e.symm ⟨p,hp⟩, Finset.mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨p,hp⟩)⟩
  have hsum (g : MeanExp r.W.xCast × ℕ → ℝ) :
      (∑' p, if cutoffOffset lat.order lat.k p < n then g p else 0) =
        ∑ j : ι, g (emb j) := by
    rw [tsum_eq_sum (s := S) (fun p hp => ite_eq_right (fun h => hp ((hmem p).2 h))), Finset.sum_map]
    exact Finset.sum_congr rfl (fun j _ => ite_eq_left (e j).property)
  constructor
  · unfold cutoffCount
    rw [hsum]
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_congr (meanTrialRowEquiv b r.W.κ (lat.cutoff n))
  · unfold cutoffCost meanTrialFinset
    rw [hsum, Finset.sum_map, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hkR : (lat.k : ℝ) = (lat.L : ℝ) * (r.W.κ : ℝ) := by
      simp [CutoffLattice.k]
    have hw : (jetWeight (r.growthFullW (r.W.κ : ℚ)) (meanTrialExp b _ _ j).exponent : ℝ) =
        (r.W.κ : ℝ) * j.1 + (jetWeight r.W.xCast j.2.val.exponent : ℝ) := by
      change (jetWeight (Fin.cases (r.W.κ : ℚ) r.W.xCast) (Finsupp.cons j.1 j.2.val.exponent) : ℝ) = _
      rw [meanWeight_cons]
      push_cast
      rfl
    rw [hw, hkR]
    change (lat.L : ℝ) * (jetWeight r.W.xCast j.2.val.exponent : ℝ) +
      ((lat.L : ℝ) * (r.W.κ : ℝ)) * j.1 = _
    ring

/-- Match the lattice trial bound with the finite trial cost supplied by the mean branch. -/
theorem CutoffLattice.trial_bound_of_finite (lat : r.CutoffLattice) (hI : r.GrowthInterpolation)
    (b : r.GrowthFamily)
    (bo : ∀ H : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := r.W.K) r.growthDirection)
      r.growthV r.W.xCast H)
    (hfinite : ∀ n : ℕ,
      let H := lat.cutoff n
      let : Fintype (JetRows r.W.K (fun i => Fin.cases (r.W.κ : ℚ) r.growthV i) H) :=
        meanJetRowsFintype (K := r.W.K) r.growthFullV hI.fullV_pos H
      ((H : ℝ) * (b.initial hI H).columns.card) * meanDegree (b.initial hI H) ≤
        ∑ α ∈ meanTrialFinset bo r.W.κ H, (jetWeight (r.growthFullW (r.W.κ : ℚ)) α.exponent : ℝ)) :
    CutoffTrialBound lat hI b := by
  intro n
  let H := lat.cutoff n
  let : Fintype (JetRows r.W.K (fun i => Fin.cases (r.W.κ : ℚ) r.growthV i) H) :=
        meanJetRowsFintype (K := r.W.K) r.growthFullV hI.fullV_pos H
  obtain ⟨hcount, hcost⟩ := lat.trial_sums hI bo n
  let : Fintype (JetRows r.W.K r.growthFullV H) := meanJetRowsFintype _ hI.fullV_pos H
  change cutoffCount lat.order lat.k n = (Fintype.card (JetRows r.W.K r.growthFullV H) : ℝ) at hcount
  have hc := (b.initial hI H).columns_card
  rw [← hc] at hcount
  rw [cutoffDen, hcount, hcost]
  have he : (lat.L : ℝ) * (H : ℝ) = n := by
    unfold H CutoffLattice.cutoff
    push_cast
    rw [mul_comm, div_mul_cancel₀ _ (by have := lat.L_pos; positivity)]
  have h := mul_le_mul_of_nonneg_left (hfinite n) (show 0 ≤ (lat.L : ℝ) by positivity)
  rw [← mul_assoc, ← mul_assoc, he] at h
  exact h

end

end PiClose.Run

#print axioms PiClose.Run.CutoffLattice.trial_bound_of_finite
