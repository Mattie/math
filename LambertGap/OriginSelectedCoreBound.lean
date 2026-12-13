module

public import LambertGap.OriginCoreBound
public import LambertGap.OriginCoreSelection

@[expose] public section

/-! The same least-label bound applies after any choice of the remaining core rows and columns. -/

namespace LambertGap.Origin

open scoped BigOperators

theorem coreCutCost_mono_rows {n : ℕ} {s s' : Fin n → ℕ} (hs : s ≤ s') (k u : ℕ) :
    coreCutCost s k u ≤ coreCutCost s' k u := by
  classical
  have hm : coreCutCost s' k u ∈ (Finset.range (min k u + 1)).image
      (fun d => prefixSum s' (u - d) + d.choose 2) := Finset.min'_mem _ _
  obtain ⟨d, hd, he⟩ := Finset.mem_image.mp hm
  rw [← he]
  exact (coreCutCost_le s k u d (Nat.le_of_lt_succ (Finset.mem_range.mp hd))).trans
    (Nat.add_le_add_right (prefixSum_mono_rows hs _) _)

theorem coreOriginCost_mono {n : ℕ} {s s' t t' : Fin n → ℕ} (hs : s ≤ s') (L : ℕ)
    (ht : ∀ k, (Finset.univ.filter fun i => k ≤ t i).card ≤
      (Finset.univ.filter fun i => k ≤ t' i).card) :
    coreOriginCost s t L ≤ coreOriginCost s' t' L := by
  apply Finset.sum_le_sum
  intro k _
  exact (coreCutCost_mono_rows hs _ _).trans (coreCutCost_mono s' k (ht k))

variable {K : Type*} [Field K]

/-- The first `h` positive row and column labels give a common origin bound for
every selected core minor of size `h`. -/
theorem orderTop_selectedCoreDeterminant (Y : K) {h nR nC : ℕ} (s : Fin nR → ℕ)
    (t : Fin nC → ℕ) (hs : Monotone s) (ht : Monotone t)
    (eR : Fin h ↪ Fin nR) (eC : Fin h ↪ Fin nC) (hR : h ≤ nR) (hC : h ≤ nC)
    (L : ℕ) (hL : ∀ j, t j ≤ L) :
    ((coreOriginCost (s ∘ Fin.castLEEmb hR) (t ∘ Fin.castLEEmb hC) L : ℤ) : WithTop ℤ) ≤
      (RootLocal.rationalAtRoot 0
        (Matrix.of fun i j => coreEntry RatFunc.X (RatFunc.C Y) (s (eR i)) (t (eC j))).det).orderTop := by
  obtain ⟨σ, hσ⟩ := exists_sort_embedding eR
  let e' : Fin h ↪o Fin nR := OrderEmbedding.ofStrictMono (eR ∘ σ) hσ
  let f' : Fin h ↪ Fin nC := σ.toEmbedding.trans eC
  have h₀ := coreOriginCost_mono (leastLabels_le_selected s hs e' hR) L
    (card_leastLabels_tail_le_selected_embedding t ht f' hC)
  have h₁ := orderTop_coreDeterminant Y (s ∘ e') (t ∘ f')
    (hs.comp hσ.monotone) L (fun j => hL (f' j))
  have h₂ : ((coreOriginCost (s ∘ Fin.castLEEmb hR) (t ∘ Fin.castLEEmb hC) L : ℤ) : WithTop ℤ) ≤
      ((coreOriginCost (s ∘ e') (t ∘ f') L : ℤ) : WithTop ℤ) := by exact_mod_cast h₀
  refine h₂.trans ?_
  rw [← Matrix.det_submatrix_equiv_self σ]
  exact h₁

end LambertGap.Origin
