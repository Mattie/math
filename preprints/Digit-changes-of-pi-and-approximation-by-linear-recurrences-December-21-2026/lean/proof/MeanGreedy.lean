import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Finset.Sort

namespace PiClose

open Set Submodule

variable {ι K V : Type*} [LinearOrder ι] [DivisionRing K]
  [AddCommGroup V] [Module K V]

/-- The column span on a finite set of indices. -/
def columnSpan (v : ι → V) (s : Finset ι) : Submodule K V :=
  span K (v '' (s : Set ι))

omit [LinearOrder ι] in
theorem columnSpan_mono (v : ι → V) {s t : Finset ι} (hst : s ⊆ t) :
    columnSpan (K := K) v s ≤ columnSpan v t :=
  span_mono (Set.image_mono hst)

omit [LinearOrder ι] in
theorem column_mem_columnSpan (v : ι → V) {s : Finset ι} {i : ι} (hi : i ∈ s) :
    v i ∈ columnSpan (K := K) v s :=
  subset_span ⟨i, hi, rfl⟩

/-- Every skipped column is already in the span of the strictly earlier selected columns. -/
structure IsGreedyBasis (v : ι → V) (s b : Finset ι) : Prop where
  subset : b ⊆ s
  indep : LinearIndepOn K v (b : Set ι)
  skip : ∀ i ∈ s, i ∉ b → v i ∈ columnSpan (K := K) v (b.filter (· < i))

theorem IsGreedyBasis.span_filter {v : ι → V} {s b : Finset ι}
    (h : IsGreedyBasis (K := K) v s b) (p : ι → Prop) [DecidablePred p]
    (hp : ∀ ⦃i j⦄, i < j → p j → p i) :
    columnSpan (K := K) v (b.filter p) = columnSpan v (s.filter p) := by
  apply le_antisymm
  · exact columnSpan_mono v (Finset.filter_subset_filter p h.subset)
  · rw [columnSpan, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hi' := Finset.mem_filter.mp hi
    by_cases hib : i ∈ b
    · exact column_mem_columnSpan v (Finset.mem_filter.mpr ⟨hib, hi'.2⟩)
    · apply columnSpan_mono v _ (h.skip i hi'.1 hib)
      intro j hj
      obtain ⟨hjb, hji⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hjb, hp hji hi'.2⟩

theorem IsGreedyBasis.span_eq {v : ι → V} {s b : Finset ι}
    (h : IsGreedyBasis (K := K) v s b) :
    columnSpan (K := K) v b = columnSpan v s := by
  simpa using h.span_filter (fun _ => True) (by intros; trivial)

theorem exists_greedyBasis (v : ι → V) (s : Finset ι) :
    ∃ b, IsGreedyBasis (K := K) v s b := by
  classical
  induction s using Finset.induction_on_max with
  | empty =>
    exact ⟨∅, ⟨by simp, by simp, by simp⟩⟩
  | insert a s ha ih =>
    obtain ⟨b, hb⟩ := ih
    by_cases h : v a ∈ columnSpan (K := K) v b
    · refine ⟨b, ⟨fun i hi => Finset.mem_insert_of_mem (hb.subset hi), hb.indep, ?_⟩⟩
      intro i hi hib
      rcases Finset.mem_insert.mp hi with rfl | his
      · convert h using 2
        exact Finset.filter_eq_self.mpr (fun j hj => ha j (hb.subset hj))
      · exact hb.skip i his hib
    · refine ⟨insert a b, ⟨?_, ?_, ?_⟩⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hib
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hb.subset hib)
      · simpa only [Finset.coe_insert] using hb.indep.insert h
      · intro i hi hib
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact (hib (Finset.mem_insert_self _ _)).elim
        · apply columnSpan_mono v _ (hb.skip i his (fun hi' => hib (Finset.mem_insert_of_mem hi')))
          exact Finset.filter_subset_filter _ (Finset.subset_insert _ _)

end PiClose
