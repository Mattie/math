module

public import LevelOverlapDefs
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset

theorem negRow_injective (n : ℕ) : Function.Injective (@negRow n) := by
  intro i k h
  cases i <;> cases k <;> simp [negRow] at h ⊢ <;> assumption

def negRowEmb (n : ℕ) : DivergentIndex n ↪ Row n := ⟨negRow,negRow_injective n⟩

def convRowEmb (n : ℕ) : Fin (jetLength n) ↪ Row n :=
  ⟨fun t => .inr (.inr t), fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩

def convExponent {n : ℕ} (z : Row n ↪ Col n) (i : Fin (jetLength n)) :=
  exponent (z (convRowEmb n i))

theorem depth_fiber_card {n : ℕ} {ι : Type*} (S : Finset ι) (F : ι ↪ Col n) (j : ℕ) :
    (S.filter fun i => exponent (F i) = j).card ≤ 2 := by
  classical
  have h : (S.filter fun i => exponent (F i) = j).card ≤ (univ : Finset Bool).card := by
    apply card_le_card_of_injOn (fun i => side (F i))
    · exact fun i _ => mem_univ _
    · intro i hi k hk hs
      have he := (mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm
      exact F.injective (source_ext _ _ hs he)
  simpa using h

theorem negative_exponent_fiber {n : ℕ} (z : Row n ↪ Col n) (j : ℕ) :
    ((divergentBand n).filter fun i => negExponent z i=j).card ≤ 2 :=
  depth_fiber_card (divergentBand n) ((negRowEmb n).trans z) j

theorem row_depth_count {n : ℕ} (z : Row n ↪ Col n) (J : ℕ) :
    ((univ : Finset (Row n)).filter fun i => exponent (z i)<J).card ≤ 2*J := by
  classical
  let S := (univ : Finset (Row n)).filter fun i => exponent (z i)<J
  change S.card ≤ 2*J
  have hmap : (S : Set (Row n)).MapsTo (fun i => exponent (z i)) (range J) :=
    fun i hi => mem_range.mpr (mem_filter.mp hi).2
  rw [card_eq_sum_card_fiberwise hmap]
  have h (k : ℕ) : (S.filter fun i => exponent (z i)=k).card ≤ 2 := by
    refine (card_le_card (s := S.filter _) (t := univ.filter fun i => exponent (z i)=k) ?_).trans
      (depth_fiber_card univ z k)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  exact (sum_le_sum (fun k _ => h k)).trans (by simp [mul_comm])

theorem hiStart_double (n : ℕ) : 2*hiStart n ≤ jetLength n+negCount n+2 := by
  have hb : bLevel n 0 = ((jetLength n:ℝ)+negCount n)/2 := by
    unfold bLevel
    simp only [Nat.cast_zero,mul_zero,sub_zero]
    exact max_eq_right (by positivity)
  have hc := Nat.ceil_le_floor_add_one (bLevel n 0)
  have hc' : (hiStart n:ℝ) ≤ (⌊bLevel n 0⌋₊:ℝ)+1 := by exact_mod_cast hc
  have hf := Nat.floor_le (bLevel_nonneg n 0)
  rw [hb] at hf hc'
  exact_mod_cast (show 2*(hiStart n:ℝ) ≤ (jetLength n:ℝ)+negCount n+2 by linarith)

theorem conv_low_card {n : ℕ} (z : Row n ↪ Col n) :
    ((univ : Finset (Fin (jetLength n))).filter fun i => convExponent z i < hiStart n).card ≤
      highCount n (negExponent z)+2 := by
  classical
  let A₀ := (divergentBand n).filter fun i => negExponent z i < hiStart n
  let B₀ := (univ : Finset (Fin (jetLength n))).filter fun i => convExponent z i < hiStart n
  let A := A₀.map (negRowEmb n)
  let B := B₀.map (convRowEmb n)
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    intro i hi hk
    obtain ⟨u,_,rfl⟩ := mem_map.mp hi
    obtain ⟨v,_,he⟩ := mem_map.mp hk
    cases u with
    | inl u =>
      change (.inr (.inr v) : Row n) = .inl (.inl u) at he
      cases he
    | inr u =>
      change (.inr (.inr v) : Row n) = .inr (.inl u) at he
      cases Sum.inr.inj he
  have hs : A∪B ⊆ (univ : Finset (Row n)).filter fun i => exponent (z i)<hiStart n := by
    intro i hi
    rcases mem_union.mp hi with ha|hb
    · obtain ⟨u,hu,rfl⟩ := mem_map.mp ha
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩
    · obtain ⟨u,hu,rfl⟩ := mem_map.mp hb
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩
  have hC := (card_le_card hs).trans (row_depth_count z (hiStart n))
  rw [card_union_of_disjoint hAB] at hC
  change (A₀.map (negRowEmb n)).card+(B₀.map (convRowEmb n)).card ≤ _ at hC
  rw [card_map,card_map] at hC
  have he : A₀.card + highCount n (negExponent z) = jetLength n+negCount n := by
    have h := card_filter_add_card_filter_not (s:=divergentBand n)
      (fun i => negExponent z i < hiStart n)
    simpa [A₀,highCount,not_lt,divergent_card,add_comm] using h
  change B₀.card ≤ _
  have hb := hiStart_double n
  omega

def convHigh {n : ℕ} (z : Row n ↪ Col n) : Finset (Fin (jetLength n)) :=
  univ.filter fun i => tailStart n ≤ (i:ℕ) ∧ hiStart n ≤ convExponent z i

theorem window_card (J L : ℕ) :
    ((univ : Finset (Fin J)).filter fun i : Fin J => L ≤ (i:ℕ)).card = J-L := by
  by_cases h : L < J
  · have he : ((univ : Finset (Fin J)).filter fun i : Fin J => L ≤ (i:ℕ)) = Ici (⟨L,h⟩ : Fin J) := by
      ext i
      simp [Fin.le_def]
    rw [he,Fin.card_Ici]
  · have he : ((univ : Finset (Fin J)).filter fun i : Fin J => L ≤ (i:ℕ)) = ∅ := by
      ext i
      have h' := i.isLt
      simp [show ¬L ≤ (i:ℕ) by omega]
    rw [he,card_empty]
    omega

theorem convHigh_count {n : ℕ} (z : Row n ↪ Col n) :
    jetLength n-tailStart n ≤ (convHigh z).card+highCount n (negExponent z)+2 := by
  classical
  let A := (univ : Finset (Fin (jetLength n))).filter fun i : Fin (jetLength n) => tailStart n ≤ (i:ℕ)
  let B := (univ : Finset (Fin (jetLength n))).filter fun i => convExponent z i < hiStart n
  have hS : A ⊆ convHigh z ∪ B := by
    intro i hi
    obtain ⟨_,hi⟩ := mem_filter.mp hi
    by_cases hj : hiStart n ≤ convExponent z i
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hi,hj⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge hj⟩)
  have h := (card_le_card hS).trans (card_union_le (convHigh z) B)
  have hA : A.card = jetLength n-tailStart n := window_card _ _
  have hB : B.card ≤ highCount n (negExponent z)+2 := conv_low_card z
  omega

end FibFrame.Gates
