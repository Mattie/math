import MeanGreedy
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Order.Interval.Finset.Fin

namespace PiClose

open Set Submodule

variable {ι K V : Type*} [LinearOrder ι] [DivisionRing K]
  [AddCommGroup V] [Module K V]

omit [LinearOrder ι] in
theorem finrank_columnSpan {v : ι → V} {s : Finset ι}
    (h : LinearIndepOn K v (s : Set ι)) :
    Module.finrank K (columnSpan (K := K) v s) = s.card := by
  classical
  have hr : Set.range (fun x : s => v x) = v '' (s : Set ι) := by
    ext y
    exact ⟨fun ⟨x, hx⟩ => ⟨x, x.property, hx⟩, fun ⟨x, hx, he⟩ => ⟨⟨x, hx⟩, he⟩⟩
  rw [columnSpan, ← hr]
  simpa using finrank_span_eq_card h

theorem IsGreedyBasis.card_filter_ge {v : ι → V} {s b t : Finset ι}
    (h : IsGreedyBasis (K := K) v s b) (ht : t ⊆ s)
    (hi : LinearIndepOn K v (t : Set ι))
    (p : ι → Prop) [DecidablePred p] (hp : ∀ ⦃i j⦄, i < j → p j → p i) :
    (t.filter p).card ≤ (b.filter p).card := by
  have hit : LinearIndepOn K v (t.filter p : Set ι) :=
    hi.mono (Finset.filter_subset p t)
  have hib : LinearIndepOn K v (b.filter p : Set ι) :=
    h.indep.mono (Finset.filter_subset p b)
  rw [← finrank_columnSpan hit, ← finrank_columnSpan hib]
  let : Module.Finite K (columnSpan (K := K) v (b.filter p)) :=
    Module.Finite.span_of_finite K ((b.filter p).finite_toSet.image v)
  apply Submodule.finrank_mono
  rw [h.span_filter p hp]
  exact columnSpan_mono v (Finset.filter_subset_filter p ht)

private theorem card_filter_le_orderEmbOfFin (s : Finset ι) {k : ℕ}
    (hs : s.card = k) (i : Fin k) :
    (s.filter (· ≤ s.orderEmbOfFin hs i)).card = (i : ℕ) + 1 := by
  rw [← Fin.card_Iic i, ← Finset.card_map (s.orderEmbOfFin hs).toEmbedding (s := Finset.Iic i)]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iic, RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨hj, hji⟩
    let e := s.orderIsoOfFin hs
    let a := e.symm ⟨j, hj⟩
    have ha : s.orderEmbOfFin hs a = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
    exact ⟨a, (s.orderEmbOfFin hs).le_iff_le.mp (ha ▸ hji), ha⟩
  · rintro ⟨a, hai, rfl⟩
    exact ⟨s.orderEmbOfFin_mem hs a, (s.orderEmbOfFin hs).monotone hai⟩

private theorem sum_orderEmbOfFin {A : Type*} [AddCommMonoid A]
    (s : Finset ι) {k : ℕ} (hs : s.card = k) (d : ι → A) :
    (∑ i : Fin k, d (s.orderEmbOfFin hs i)) = ∑ i ∈ s, d i := by
  rw [Finset.sum_subtype s (fun _ => Iff.rfl) d]
  exact (s.orderIsoOfFin hs).toEquiv.sum_comp (fun i : s => d i)

set_option maxHeartbeats 600000 in
theorem IsGreedyBasis.sum_le {A : Type*} [AddCommMonoid A] [Preorder A] [AddLeftMono A]
    {v : ι → V} {s b t : Finset ι} (h : IsGreedyBasis (K := K) v s b)
    (ht : t ⊆ s) (hi : LinearIndepOn K v (t : Set ι)) (hc : t.card = b.card)
    (d : ι → A) (hd : Monotone d) :
    (∑ i ∈ b, d i) ≤ ∑ i ∈ t, d i := by
  classical
  rw [← sum_orderEmbOfFin b rfl d, ← sum_orderEmbOfFin t hc d]
  apply Finset.sum_le_sum
  intro i _
  apply hd
  by_contra! hlt
  have hsub : b.filter (· ≤ t.orderEmbOfFin hc i) ⊆ b.filter (· < b.orderEmbOfFin rfl i) :=
    fun _ hj => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,
      (Finset.mem_filter.mp hj).2.trans_lt hlt⟩
  have hcard := Finset.card_le_card hsub
  have hcard' := h.card_filter_ge ht hi (· ≤ t.orderEmbOfFin hc i)
    (fun {_ _} hij hj => hij.le.trans hj)
  have hstrict : b.filter (· < b.orderEmbOfFin rfl i) ⊂ b.filter (· ≤ b.orderEmbOfFin rfl i) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun _ hj => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,
      (Finset.mem_filter.mp hj).2.le⟩, ?_⟩
    intro he
    have hin : b.orderEmbOfFin rfl i ∈ b.filter (· ≤ b.orderEmbOfFin rfl i) :=
      Finset.mem_filter.mpr ⟨b.orderEmbOfFin_mem rfl i, le_rfl⟩
    have hmem : b.orderEmbOfFin rfl i ∈ b.filter (· < b.orderEmbOfFin rfl i) := by
      rw [he]
      exact hin
    exact (lt_irrefl _) (Finset.mem_filter.mp hmem).2
  have hltC := Finset.card_lt_card hstrict
  rw [card_filter_le_orderEmbOfFin] at hcard' hltC
  omega

end PiClose
