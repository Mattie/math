module

public import LevelRamps
public import LevelCounting

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset Filter Topology

abbrev DivergentIndex (n : ℕ) := RootIndex n ⊕ Fin (jetLength n)
def divergentBand (n : ℕ) : Finset (DivergentIndex n) := (band n false).disjSum univ
def life (n : ℕ) (i : DivergentIndex n) : ℕ := Sum.elim radialFloor (fun _ => n) i

theorem life_le {n : ℕ} (i : DivergentIndex n) : life n i ≤ n := by
  cases i with
  | inl i => exact radialFloor_le i
  | inr i => exact le_rfl

theorem divergent_card (n : ℕ) : (divergentBand n).card = negCount n+jetLength n := by
  simp [divergentBand,negCount]

theorem divergent_card_bound {n : ℕ} (hn : 0 < n) :
    ((divergentBand n).card:ℝ) ≤ 131*(n:ℝ) := by
  have hJ : (jetLength n:ℝ) ≤ n := by exact_mod_cast jetLength_le n
  have hN := negCount_bound n
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [divergent_card,Nat.cast_add]
  linarith

theorem dead_card (n y : ℕ) (hy : y < n) :
    ((divergentBand n).filter fun i => life n i ≤ y).card = lowerCount n y := by
  unfold divergentBand
  have he : (((band n false).disjSum univ).filter fun i => life n i ≤ y) =
      ((band n false).filter fun i => radialFloor i ≤ y).disjSum ∅ := by
    ext i
    cases i with
    | inl i =>
      constructor
      · intro hi
        obtain ⟨hi,hv⟩ := mem_filter.mp hi
        exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨inl_mem_disjSum.mp hi,hv⟩)
      · intro hi
        obtain ⟨hi,hv⟩ := mem_filter.mp (inl_mem_disjSum.mp hi)
        exact mem_filter.mpr ⟨inl_mem_disjSum.mpr hi,hv⟩
    | inr i =>
      constructor
      · intro hi
        exact False.elim (hy.not_ge (mem_filter.mp hi).2)
      · intro hi
        exact False.elim (notMem_empty i (inr_mem_disjSum.mp hi))
  rw [he,card_disjSum,card_empty,add_zero]
  rfl

theorem ceil_diff_upper {X Y : ℝ} (hX : 0 ≤ X) (hY : X ≤ Y) :
    ((⌈Y⌉₊-⌈X⌉₊:ℕ):ℝ) ≤ Y-X+1 := by
  have h₁ : (⌈Y⌉₊:ℝ) ≤ Y+1 := by
    have h : (⌈Y⌉₊:ℝ) ≤ (⌊Y⌋₊:ℝ)+1 := by exact_mod_cast Nat.ceil_le_floor_add_one Y
    linarith [Nat.floor_le (hX.trans hY)]
  rw [Nat.cast_sub (Nat.ceil_mono hY)]
  linarith [Nat.le_ceil X]

theorem ramp_mass_lower {ι : Type*} (S : Finset ι) (t : ι → ℕ) (T : ℕ) (X : ℝ)
    (hX : X ≤ (T:ℝ)) (hT : ∀ i ∈ S, T ≤ t i)
    (hMult : ∀ z, (S.filter fun i => t i=z).card ≤ 2) :
    (S.card:ℝ)^2/4-(S.card:ℝ) ≤ ∑ i ∈ S, ramp ((t i:ℝ)-X) := by
  classical
  let A := (T:ℝ)+(S.card:ℝ)/2
  have hs (i : ι) : A-(T:ℝ)-ramp (A-(t i:ℝ)) ≤ ramp ((t i:ℝ)-X) := by
    have h₁ := le_ramp (A-(t i:ℝ))
    have h₂ := le_ramp ((t i:ℝ)-X)
    linarith
  have hp := sum_le_sum (s:=S) (fun i _ => hs i)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hp
  have hμ (z : ℕ) : ((S.filter fun i => (t i:ℝ) < A).filter fun i => t i=z).card ≤ 2 := by
    apply le_trans (card_le_card _) (hMult z)
    intro i hi
    obtain ⟨⟨hiS,_⟩,hiz⟩ := mem_filter.mp hi |>.imp_left mem_filter.mp
    exact mem_filter.mpr ⟨hiS,hiz⟩
  have hf := finite_ramp_deficit S t T 2 A (fun i hi _ => hT i hi) hμ
  have hA : A-(T:ℝ) = (S.card:ℝ)/2 := by unfold A; ring
  rw [hA] at hp hf
  rw [ramp_of_nonneg (by positivity : (0:ℝ) ≤ (S.card:ℝ)/2)] at hf
  unfold rampPrimitive at hf
  nlinarith only [hp,hf]

def highCount (n : ℕ) (j : DivergentIndex n → ℕ) : ℕ :=
  ((divergentBand n).filter fun i => hiStart n ≤ j i).card

theorem highCount_bound {n : ℕ} (hn : 0 < n) (j : DivergentIndex n → ℕ) :
    (highCount n j:ℝ) ≤ 131*(n:ℝ) :=
  (by exact_mod_cast card_filter_le (divergentBand n) (fun i => hiStart n ≤ j i)
    : (highCount n j:ℝ) ≤ ((divergentBand n).card:ℝ)).trans (divergent_card_bound hn)

def highActive (n y : ℕ) (j : DivergentIndex n → ℕ) : Finset (DivergentIndex n) :=
  (divergentBand n).filter fun i => y < life n i ∧ ⌈bLevel n 0+(389/2:ℝ)*y⌉₊ ≤ j i

theorem highActive_loss (n y : ℕ) (hy : y < n) (j : DivergentIndex n → ℕ)
    (hMult : ∀ z, ((divergentBand n).filter fun i => j i=z).card ≤ 2) :
    (highCount n j:ℝ)-419*(y:ℝ)-102 ≤ ((highActive n y j).card:ℝ) := by
  classical
  let S := divergentBand n
  let H := S.filter fun i => hiStart n ≤ j i
  let T := highActive n y j
  let L := ⌈bLevel n 0+(389/2:ℝ)*y⌉₊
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
  have h₂ : (S₂.card:ℝ) ≤ 389*(y:ℝ)+2 := by
    have h := ceil_diff_upper (bLevel_nonneg n 0)
      (le_add_of_nonneg_right (by positivity : 0 ≤ (389/2:ℝ)*y))
    change ((L-hiStart n:ℕ):ℝ) ≤ _ at h
    have hh : (S₂.card:ℝ) ≤ 2*((L-hiStart n:ℕ):ℝ) := by exact_mod_cast h₂'
    linarith
  have hTot : (highCount n j:ℝ) ≤ (T.card:ℝ)+(S₁.card:ℝ)+(S₂.card:ℝ) := by
    have hh : H.card ≤ T.card+S₁.card+S₂.card := by omega
    exact_mod_cast hh
  linarith

theorem high_level_point {n y : ℕ} (hn : 0 < n) (hy : y < n) (j : DivergentIndex n → ℕ)
    (hMult : ∀ z, ((divergentBand n).filter fun i => j i=z).card ≤ 2) :
    ramp ((highCount n j:ℝ)-419*(y:ℝ))^2/4-10000*(n:ℝ) ≤
      ∑ i ∈ (divergentBand n).filter (fun i => y < life n i),
        ramp ((j i:ℝ)-bLevel n 0-(389/2:ℝ)*y) := by
  classical
  let S := highActive n y j
  let X := bLevel n 0+(389/2:ℝ)*y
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
  have hY (i : DivergentIndex n) : (j i:ℝ)-X = (j i:ℝ)-bLevel n 0-(389/2:ℝ)*y := by unfold X; ring
  simp_rw [hY] at h
  have hsum := h.trans (sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => ramp_nonneg _))
  have hCnt := highActive_loss n y hy j hMult
  have hCn' : ramp ((highCount n j:ℝ)-419*(y:ℝ)) ≤ (S.card:ℝ)+102 :=
    max_le (by positivity) (by linarith)
  have hSq := pow_le_pow_left₀ (ramp_nonneg _) hCn' 2
  have hSc : (S.card:ℝ) ≤ ((divergentBand n).card:ℝ) := by
    exact_mod_cast (card_filter_le (divergentBand n) (fun i => y < life n i ∧ T ≤ j i))
  have hm := hSc.trans (divergent_card_bound hn)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith only [hsum,hSq,hm,hn']

theorem negative_high_aggregate :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ j : DivergentIndex n → ℕ,
      (∀ z, ((divergentBand n).filter fun i => j i=z).card ≤ 2) →
      (highCount n j:ℝ)^3/(12*419)-C*(n:ℝ)^2 ≤
        ∑ i ∈ divergentBand n, highGain n (life n i) (j i) := by
  refine ⟨10000,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn j hMult
  have hp := sum_le_sum (s:=range n) (fun y hy => high_level_point hn (mem_range.mp hy) j hMult)
  rw [sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul,card_range] at hp
  unfold highGain
  rw [sum_lifetime (divergentBand n) (life n) (fun i _ => life_le i)]
  let X := (highCount n j:ℝ)
  change _ ≤ ∑ y ∈ range n, ∑ i ∈ (divergentBand n).filter (fun i => y < life n i),
    ramp ((j i:ℝ)-bLevel n 0-(389/2:ℝ)*y)
  have hh := (ramp_square_sum n X 419 (by norm_num)).1
  have hx := highCount_bound hn j
  have hs : X-419*(n:ℝ) ≤ 0 := by unfold X; linarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [ramp_of_nonpos hs,ramp_of_nonneg (Nat.cast_nonneg _)] at hh
  linarith only [hh,hp]

end FibFrame.Gates
