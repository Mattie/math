module

public import SortSample
public import LevelDefs

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset

section Ranking
variable {ι : Type*}

def beforeDepth (d tie : ι → ℕ) (i k : ι) : Prop :=
  d i < d k ∨ (d i = d k ∧ tie i < tie k)

instance (d tie : ι → ℕ) : DecidableRel (beforeDepth d tie) := fun _ _ => by
  unfold beforeDepth
  infer_instance

def depthRank (S : Finset ι) (d tie : ι → ℕ) (i : ι) : ℕ :=
  (S.filter (fun k => beforeDepth d tie k i)).card

theorem beforeDepth_irrefl (d tie : ι → ℕ) (i : ι) : ¬ beforeDepth d tie i i := by
  simp [beforeDepth]

theorem beforeDepth_trans {d tie : ι → ℕ} {i j k : ι} :
    beforeDepth d tie i j → beforeDepth d tie j k → beforeDepth d tie i k := by
  unfold beforeDepth
  omega

theorem beforeDepth_total {d tie : ι → ℕ} (ht : Function.Injective tie) {i k : ι} (hik : i ≠ k) :
    beforeDepth d tie i k ∨ beforeDepth d tie k i := by
  have hn : tie i ≠ tie k := fun h => hik (ht h)
  unfold beforeDepth
  omega

theorem depthRank_lt_card (S : Finset ι) (d tie : ι → ℕ) {i : ι} (hi : i ∈ S) :
    depthRank S d tie i < S.card := by
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨filter_subset _ _,fun he => ?_⟩
  have him : i ∈ S.filter (fun k => beforeDepth d tie k i) := he.symm ▸ hi
  exact beforeDepth_irrefl d tie i (mem_filter.mp him).2

theorem depthRank_strict {S : Finset ι} {d tie : ι → ℕ} {i k : ι}
    (hi : i ∈ S) (hik : beforeDepth d tie i k) : depthRank S d tie i < depthRank S d tie k := by
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  constructor
  · intro j hj
    obtain ⟨hj,hji⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,beforeDepth_trans hji hik⟩
  · intro he
    have him : i ∈ S.filter (fun j => beforeDepth d tie j k) := mem_filter.mpr ⟨hi,hik⟩
    have hSelf : i ∈ S.filter (fun j => beforeDepth d tie j i) := he.symm ▸ him
    exact beforeDepth_irrefl d tie i (mem_filter.mp hSelf).2

theorem depthRank_injOn {S : Finset ι} {d tie : ι → ℕ} (ht : Function.Injective tie) :
    Set.InjOn (depthRank S d tie) S := by
  intro i hi k hk hEq
  by_contra hi'
  rcases beforeDepth_total ht hi' with h|h
  · exact (depthRank_strict hi h).ne hEq
  · exact (depthRank_strict hk h).ne hEq.symm

theorem depthRank_le {S : Finset ι} {d tie : ι → ℕ} {cap : ℕ}
    (hCap : S.card ≤ cap) (_hd : ∀ i ∈ S, d i ≤ cap)
    (hDistinct : ∀ i ∈ S, ∀ k ∈ S, d i < cap → d i=d k → i=k)
    {i : ι} (hi : i ∈ S) : depthRank S d tie i ≤ d i := by
  by_cases hdi : d i < cap
  · rw [← card_range (d i)]
    apply card_le_card_of_injOn d
    · intro j hj
      obtain ⟨hj,hj'⟩ := mem_filter.mp hj
      apply mem_range.mpr
      rcases hj' with h|⟨h,h'⟩
      · exact h
      · have he := hDistinct i hi j hj hdi h.symm
        subst j
        exact False.elim (lt_irrefl _ h')
    · intro j hj k hk he
      obtain ⟨hj,hji⟩ := mem_filter.mp hj
      obtain ⟨hk,_⟩ := mem_filter.mp hk
      exact hDistinct j hj k hk
        (lt_of_le_of_lt (hji.elim le_of_lt (fun h => h.1.le)) hdi) he
  · exact (depthRank_lt_card S d tie hi).le.trans (hCap.trans (Nat.le_of_not_gt hdi))

variable [DecidableEq ι]

theorem depthRank_union {A B : Finset ι} (hAB : Disjoint A B) (d tie : ι → ℕ) (i : ι) :
    depthRank (A∪B) d tie i = depthRank A d tie i+depthRank B d tie i := by
  unfold depthRank
  rw [filter_union,card_union_of_disjoint]
  exact hAB.mono (filter_subset _ _) (filter_subset _ _)

omit [DecidableEq ι] in
theorem depthRank_mul (S : Finset ι) (d tie : ι → ℕ) (i : ι) (x : ℝ) :
    (depthRank S d tie i:ℝ)*x = ∑ k ∈ S, if beforeDepth d tie k i then x else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,depthRank]

theorem weighted_within_rank {S : Finset ι} {d tie : ι → ℕ} (ht : Function.Injective tie)
    (w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    (∑ i ∈ S, ∑ k ∈ S, min (w i) (w k))/2-(∑ i ∈ S,w i)/2 ≤
      ∑ i ∈ S, (depthRank S d tie i:ℝ)*w i := by
  have hsum := sum_le_sum (s:=S) fun i hi => sum_le_sum (s:=S) fun k hk =>
    show (if i=k then 0 else min (w i) (w k)) ≤
      (if beforeDepth d tie k i then w i else 0)+(if beforeDepth d tie i k then w k else 0) by
        by_cases hik : i=k
        · subst k
          simp [beforeDepth]
        · rw [ite_eq_right hik]
          rcases beforeDepth_total ht hik with h|h
          · rw [ite_eq_left h]
            have hh : (if beforeDepth d tie k i then w i else 0) ≥ 0 := by split <;> simp [hw i hi]
            linarith [min_le_right (w i) (w k)]
          · rw [ite_eq_left h]
            have hh : (if beforeDepth d tie i k then w k else 0) ≥ 0 := by split <;> simp [hw k hk]
            linarith [min_le_left (w i) (w k)]
  simp_rw [sum_add_distrib,← depthRank_mul] at hsum
  have hSwap : (∑ i ∈ S, ∑ k ∈ S, if beforeDepth d tie i k then w k else 0) =
      ∑ i ∈ S, (depthRank S d tie i:ℝ)*w i := by
    rw [sum_comm]
    simp_rw [← depthRank_mul]
  rw [hSwap] at hsum
  have hDiag : (∑ i ∈ S, ∑ k ∈ S, if i=k then (0:ℝ) else min (w i) (w k)) =
      (∑ i ∈ S, ∑ k ∈ S, min (w i) (w k))-(∑ i ∈ S,w i) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have he (k : ι) : (if i=k then (0:ℝ) else min (w i) (w k)) =
        min (w i) (w k)-(if i=k then w i else 0) := by by_cases h : i=k <;> simp [h]
    simp_rw [he,sum_sub_distrib]
    rw [sum_ite_eq_of_mem S i (fun _ => w i) hi]
  rw [hDiag] at hsum
  linarith

theorem weighted_cross_rank {A B : Finset ι} {d tie : ι → ℕ} (ht : Function.Injective tie)
    (hAB : Disjoint A B) (w : ι → ℝ) (hw : ∀ i ∈ A∪B, 0 ≤ w i)
    (horder : ∀ i ∈ A, ∀ k ∈ B, w i ≤ w k) :
    (B.card:ℝ)*(∑ i ∈ A,w i) ≤
      (∑ i ∈ A,(depthRank B d tie i:ℝ)*w i)+(∑ k ∈ B,(depthRank A d tie k:ℝ)*w k) := by
  rw [mul_sum]
  simp_rw [depthRank_mul]
  rw [sum_comm (s:=B) (t:=A),← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  apply sum_le_sum
  intro k hk
  have hiN := hw i (mem_union_left _ hi)
  have hkN := hw k (mem_union_right _ hk)
  have hik : i ≠ k := by
    rintro rfl
    exact (disjoint_left.mp hAB) hi hk
  rcases beforeDepth_total (d:=d) ht hik with h|h
  · rw [ite_eq_left h]
    have hh : 0 ≤ (if beforeDepth d tie k i then w i else 0) := by split <;> simp [hiN]
    linarith [horder i hi k hk]
  · rw [ite_eq_left h]
    have hh : 0 ≤ (if beforeDepth d tie i k then w k else 0) := by split <;> simp [hkN]
    linarith

end Ranking

theorem weighted_coupled_rank {ι : Type*} [DecidableEq ι] {A B : Finset ι}
    (hAB : Disjoint A B) {d tie : ι → ℕ} (ht : Function.Injective tie)
    (w : ι → ℝ) (hw : ∀ i ∈ A∪B, 0 ≤ w i)
    (horder : ∀ i ∈ A, ∀ k ∈ B, w i ≤ w k)
    {cap : ℕ} (hCap : A.card+B.card ≤ cap)
    (hd : ∀ i ∈ A∪B, d i ≤ cap)
    (hDistinct : ∀ i ∈ A∪B, ∀ k ∈ A∪B, d i < cap → d i=d k → i=k) :
    (∑ i ∈ A, ∑ k ∈ A, min (w i) (w k))/2+
      (B.card:ℝ)*(∑ i ∈ A,w i)+(∑ k ∈ B,(depthRank B d tie k:ℝ)*w k) ≤
      (∑ i ∈ A,(d i:ℝ)*w i)+(∑ k ∈ B,(d k:ℝ)*w k)+(∑ i ∈ A,w i)/2 := by
  have hC : (A∪B).card ≤ cap := by rwa [card_union_of_disjoint hAB]
  have hh (i : ι) (hi : i ∈ A∪B) :
      (depthRank A d tie i:ℝ)*w i+(depthRank B d tie i:ℝ)*w i ≤ (d i:ℝ)*w i := by
    have hr := depthRank_le (tie:=tie) hC hd hDistinct hi
    rw [depthRank_union hAB] at hr
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (hw i hi)
  have ha := sum_le_sum (s:=A) fun i hi => hh i (mem_union_left _ hi)
  have hb := sum_le_sum (s:=B) fun i hi => hh i (mem_union_right _ hi)
  have hc := weighted_within_rank (d:=d) ht w (fun i hi => hw i (mem_union_left _ hi))
  have he := weighted_cross_rank (d:=d) ht hAB w hw horder
  rw [sum_add_distrib] at ha hb
  linarith only [ha,hb,hc,he]

end FibFrame.Gates
