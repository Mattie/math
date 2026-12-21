module

public import StrongOverlapEntry

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset Filter Topology

def strongHighQuota (n : ℕ) (j : DivergentIndex n → ℕ) : ℝ :=
  min (highCount n j:ℝ) ((389/2:ℝ)*((jetLength n:ℝ)+negCount n)/negK)
def strongHighActive (n y : ℕ) (j : DivergentIndex n → ℕ) : Finset (DivergentIndex n) :=
  (divergentBand n).filter fun i => y < life n i ∧ ⌈iLevel n y⌉₊ ≤ j i

theorem strongHighActive_loss (n y : ℕ) (hy : y < n) (j : DivergentIndex n → ℕ)
    (hlin : negK*(y:ℝ) ≤ (jetLength n:ℝ)+negCount n)
    (hMult : ∀ z, ((divergentBand n).filter fun i => j i=z).card ≤ 2) :
    (highCount n j:ℝ)-(389/2:ℝ)*(y:ℝ)-102 ≤ ((strongHighActive n y j).card:ℝ) := by
  classical
  let S := divergentBand n
  let H := S.filter fun i => hiStart n ≤ j i
  let T := strongHighActive n y j
  let L := ⌈iLevel n y⌉₊
  let S₁ := S.filter fun i => life n i ≤ y
  let S₂ := S.filter fun i => hiStart n ≤ j i ∧ j i < L
  have hc : H ⊆ T ∪ (S₁ ∪ S₂) := by
    intro i hi
    obtain ⟨hiS,hiJ⟩ := mem_filter.mp hi
    by_cases ha : y < life n i
    · by_cases hL : L ≤ j i
      · exact mem_union_left _ (mem_filter.mpr ⟨hiS,ha,hL⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hiS,hiJ,lt_of_not_ge hL⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hiS,le_of_not_gt ha⟩))
  have hC := (card_le_card hc).trans (card_union_le _ _)
  have hC' : H.card ≤ T.card+(S₁.card+S₂.card) :=
    hC.trans (Nat.add_le_add_left (card_union_le S₁ S₂) _)
  have h₁ : (S₁.card:ℝ) ≤ 30*(y:ℝ)+100 := by
    unfold S₁ S
    rw [dead_card n y hy]
    exact negCount_upper n y
  have h₂' : S₂.card ≤ 2*(L-hiStart n) := by
    have hmap : (S₂ : Set (DivergentIndex n)).MapsTo j (Ico (hiStart n) L) := by
      intro i hi
      exact mem_Ico.mpr (mem_filter.mp hi).2
    rw [card_eq_sum_card_fiberwise hmap]
    have h (z : ℕ) : (S₂.filter fun i => j i=z).card ≤ 2 :=
      (card_le_card fun i hi => by
        obtain ⟨⟨hiS,_⟩,hiz⟩ := mem_filter.mp hi |>.imp_left mem_filter.mp
        exact mem_filter.mpr ⟨hiS,hiz⟩).trans (hMult z)
    exact (sum_le_sum (fun z _ => h z)).trans (by simp [Nat.card_Ico,mul_comm])
  have h₂ : (S₂.card:ℝ) ≤ (329/2:ℝ)*(y:ℝ)+2 := by
    have ht : bLevel n 0 ≤ iLevel n y := by
      simpa only [iLevel_zero] using iLevel_mono n (Nat.zero_le y)
    have h := ceil_diff_upper (bLevel_nonneg n 0) ht
    change ((L-hiStart n:ℕ):ℝ) ≤ iLevel n y-bLevel n 0+1 at h
    rw [iLevel_linear hlin] at h
    have hh : (S₂.card:ℝ) ≤ 2*((L-hiStart n:ℕ):ℝ) := by exact_mod_cast h₂'
    linarith
  have hTot : (highCount n j:ℝ) ≤ (T.card:ℝ)+(S₁.card:ℝ)+(S₂.card:ℝ) := by
    have hh : H.card ≤ T.card+S₁.card+S₂.card := by omega
    exact_mod_cast hh
  linarith

theorem strong_high_level_point {n y : ℕ} (hn : 0 < n) (hy : y < n) (j : DivergentIndex n → ℕ)
    (hMult : ∀ z, ((divergentBand n).filter fun i => j i=z).card ≤ 2) :
    ramp (strongHighQuota n j-(389/2:ℝ)*(y:ℝ))^2/4-10000*(n:ℝ) ≤
      ∑ i ∈ (divergentBand n).filter (fun i => y < life n i),
        ramp ((j i:ℝ)-iLevel n y) := by
  classical
  by_cases hlin : negK*(y:ℝ) ≤ (jetLength n:ℝ)+negCount n
  swap
  · have hx : strongHighQuota n j ≤ (389/2:ℝ)*y := by
      unfold strongHighQuota
      apply (min_le_right _ _).trans
      have hk : 0 < negK := by norm_num [negK]
      have h : ((jetLength n:ℝ)+negCount n)/negK ≤ y := by
        apply (div_le_iff₀ hk).2
        linarith
      calc
        _ = (389/2:ℝ)*(((jetLength n:ℝ)+negCount n)/negK) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)
    rw [ramp_of_nonpos (sub_nonpos.mpr hx)]
    have hh : 0 ≤ ∑ i ∈ (divergentBand n).filter (fun i => y < life n i),
        ramp ((j i:ℝ)-iLevel n y) := sum_nonneg fun i _ => ramp_nonneg _
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  let S := strongHighActive n y j
  let X := iLevel n y
  let T := ⌈X⌉₊
  have hS : S ⊆ (divergentBand n).filter (fun i => y < life n i) := by
    intro i hi
    obtain ⟨hiS,hiL,_⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiS,hiL⟩
  have hμ (z : ℕ) : (S.filter fun i => j i=z).card ≤ 2 :=
    (card_le_card fun i hi => by
      obtain ⟨⟨hiS,_⟩,hiz⟩ := mem_filter.mp hi |>.imp_left mem_filter.mp
      exact mem_filter.mpr ⟨hiS,hiz⟩).trans (hMult z)
  have h := ramp_mass_lower S j T X (Nat.le_ceil X) (fun i hi => (mem_filter.mp hi).2.2) hμ
  have hY (i : DivergentIndex n) : (j i:ℝ)-X = (j i:ℝ)-iLevel n y := by unfold X; ring
  simp_rw [hY] at h
  have hsum := h.trans (sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => ramp_nonneg _))
  have hCnt := strongHighActive_loss n y hy j hlin hMult
  have hq : strongHighQuota n j ≤ (highCount n j:ℝ) := min_le_left _ _
  have hCn' : ramp (strongHighQuota n j-(389/2:ℝ)*(y:ℝ)) ≤ (S.card:ℝ)+102 :=
    max_le (by positivity) (by linarith)
  have hSq := pow_le_pow_left₀ (ramp_nonneg _) hCn' 2
  have hSc : (S.card:ℝ) ≤ ((divergentBand n).card:ℝ) := by
    exact_mod_cast (card_filter_le (divergentBand n) (fun i => y < life n i ∧ T ≤ j i))
  have hm := hSc.trans (divergent_card_bound hn)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith only [hsum,hSq,hm,hn']

theorem negative_strong_high_aggregate :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ j : DivergentIndex n → ℕ,
      (∀ z, ((divergentBand n).filter fun i => j i=z).card ≤ 2) →
      (strongHighQuota n j)^3/(12*(389/2:ℝ))-C*(n:ℝ)^2 ≤
        ∑ i ∈ divergentBand n, strongHighGain n (life n i) (j i) := by
  refine ⟨10000,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn j hMult
  have hp := sum_le_sum (s:=range n) (fun y hy => strong_high_level_point hn (mem_range.mp hy) j hMult)
  rw [sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul,card_range] at hp
  unfold strongHighGain
  rw [sum_lifetime (divergentBand n) (life n) (fun i _ => life_le i)]
  let X := strongHighQuota n j
  change _ ≤ ∑ y ∈ range n, ∑ i ∈ (divergentBand n).filter (fun i => y < life n i),
    ramp ((j i:ℝ)-iLevel n y)
  have hh := (ramp_square_sum n X (389/2:ℝ) (by norm_num)).1
  have hx : X ≤ 131*(n:ℝ) :=
    (min_le_left _ _).trans (highCount_bound hn j)
  have hx₀ : 0 ≤ X := by unfold X strongHighQuota; norm_num [negK]; positivity
  have hs : X-(389/2:ℝ)*(n:ℝ) ≤ 0 := by unfold X; linarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [ramp_of_nonpos hs,ramp_of_nonneg hx₀] at hh
  dsimp only [X] at hh
  apply le_trans _ hp
  have hh' := div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 4)
  norm_num at hh' ⊢
  linarith only [hh']

end FibFrame.Gates
