import AssemblyTail
import AssemblyMixed
import PrefixCount

/-! Uniform conversion of the mixed comparison to digit counts. -/
namespace PiClose
open PiExchange PiMixedExponents Real Filter Finset
noncomputable section

structure Sample where
  N : ℕ
  b : ℕ
  hb : 2 ≤ b
  B : Blocks b (startAt N) N

namespace Sample
def along : Filter Sample := comap N atTop
def T (t : Sample) := tailLen t.N
def n (t : Sample) := t.B.size
def u (t : Sample) (i : Fin t.n) : ℝ := spanLog (t.B.start i) (t.B.stop i)
def order (t : Sample) := Tuple.sort (fun i => -t.u i)
def g (t : Sample) (i : Fin t.n) : ℝ := t.u (t.order i)

theorem size_top : Tendsto T along atTop := tailLen_top.comp tendsto_comap

theorem lengths (ex : Exclusion) : PrefixFamilyLengths along T n g := by
  obtain ⟨A,hA⟩ := block_span_le ex
  have htop : Tendsto (fun t => (startAt t.N:ℝ)) along atTop := startAt_top.comp tendsto_comap
  filter_upwards [htop.eventually (eventually_ge_atTop A),htop.eventually (eventually_gt_atTop 0)]
    with t ha hx
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -t.u i) hij)
  · intro i
    refine ⟨sub_nonneg.mpr (log_le_log ?_ (Nat.cast_le.mpr (t.B.longer _).le)),hA t.B t.hb ha _⟩
    exact hx.trans_le (Nat.cast_le.mpr (t.B.lower _))
  · exact (Equiv.sum_comp t.order t.u).trans t.B.length

theorem mixed (hc : MixedComparison) : PrefixFamilyMixed along T n g 5 := by
  intro a d D ε ha ha' hd hD he
  obtain ⟨M,hM⟩ := apply_mixed_blocks hc a d D ε ha ha' hd hD he
  refine ⟨M,?_⟩
  filter_upwards [size_top.eventually (eventually_ge_atTop 2)] with t ht m hm hm' e l s
  have hh : t.T^6 ≤ startAt t.N :=
    (tailLen_width t.N).resolve_right (not_lt.mpr (le_trans (by norm_num) ht))
  exact hM ht hm hm' t.B t.hb hh (e.trans t.order.toEmbedding) l s

theorem many (ex : Exclusion) (hc : MixedComparison) :
    ∀ᶠ t in along, (log t.N)^2 / 10 + 1 < (t.n : ℝ) := by
  obtain ⟨c,hc',h⟩ := prefix_count_above_tenth size_top (by norm_num : (0:ℝ) ≤ 5)
    (lengths ex) (mixed hc)
  have hn : Tendsto N along atTop := tendsto_comap
  filter_upwards [h,hn.eventually (strict_transfer hc')] with t h1 h2
  exact h2.trans_le h1
end Sample

theorem covers_of_mixed (ex : Exclusion) (hc : MixedComparison) :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, 2 ≤ b → ∀ E : Finset ℕ, Covers b N E →
      (log N)^2 / 10 < (E.card:ℝ) := by
  filter_upwards [eventually_comap.mp (Sample.many ex hc),startAt_lt] with N h hx b hb E he
  obtain ⟨B,hB⟩ := blocks_of_covers hx he
  have hu : (B.size:ℝ) ≤ E.card + 1 := by exact_mod_cast hB
  have hl : (log N)^2 / 10 + 1 < (B.size:ℝ) := h ⟨N,b,hb,B⟩ rfl
  linarith

theorem digits_of_exclusion_mixed (ex : Exclusion) (hc : MixedComparison) :
    ∀ᶠ N : ℕ in atTop,
      (∀ b : ℕ, 2 ≤ b → (log N)^2 / 10 < (changes b N:ℝ)) ∧
      ∀ d : ℕ, d < 2 → (log N)^2 / 10 <
        (((range N).filter fun i => digit 2 i = d).card:ℝ) := by
  filter_upwards [covers_of_mixed ex hc] with N h
  exact ⟨fun b hb => h b hb _ (changes_cover b N),
    fun d hd => h 2 le_rfl _ (bit_cover N d hd)⟩

#print axioms digits_of_exclusion_mixed
end
end PiClose
