module

public import LambertGap.OriginCoreMinor
public import LambertGap.OriginOrder
public import LambertGap.OriginRectangular
public import LambertGap.OriginRowCost

@[expose] public section

/-! The finite order bound for a core minor. -/

namespace LambertGap.Origin

open scoped BigOperators Classical

noncomputable section

/-- The least cost at a cut with this number of target labels above the cut. -/
def coreCutCost {n : ℕ} (s : Fin n → ℕ) (k u : ℕ) : ℕ :=
  ((Finset.range (min k u + 1)).image fun d => prefixSum s (u - d) + d.choose 2).min'
    (Finset.Nonempty.image (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)) _)

theorem coreCutCost_le {n : ℕ} (s : Fin n → ℕ) (k u d : ℕ) (hd : d ≤ min k u) :
    coreCutCost s k u ≤ prefixSum s (u - d) + d.choose 2 :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr (Nat.lt_succ_of_le hd), rfl⟩)

theorem coreCutCost_mono {n : ℕ} (s : Fin n → ℕ) (k : ℕ) : Monotone (coreCutCost s k) := by
  apply monotone_nat_of_le_succ
  intro u
  have hm : coreCutCost s k (u + 1) ∈
      (Finset.range (min k (u + 1) + 1)).image
        (fun d => prefixSum s (u + 1 - d) + d.choose 2) := Finset.min'_mem _ _
  obtain ⟨d, hd, he⟩ := Finset.mem_image.mp hm
  have hdu : d ≤ u + 1 := by have := Finset.mem_range.mp hd; omega
  have hdk : d ≤ k := by have := Finset.mem_range.mp hd; omega
  rw [← he]
  by_cases hd' : d ≤ u
  · exact (coreCutCost_le s k u d (le_min hdk hd')).trans
      (Nat.add_le_add_right (prefixSum_mono s (by omega)) _)
  · have hde : d = u + 1 := by omega
    subst d
    rw [Nat.sub_self]
    exact (coreCutCost_le s k u u (le_min (by omega) le_rfl)).trans
      (by rw [Nat.sub_self]; exact Nat.add_le_add_left (Nat.choose_le_choose 2 (by omega)) _)

/-- Sum of the least costs over the cuts of the core columns. -/
def coreOriginCost {n : ℕ} (s t : Fin n → ℕ) (L : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 L, coreCutCost s k (Finset.univ.filter fun i => k ≤ t i).card

private theorem tail_comp_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → ℕ) (σ : Equiv.Perm ι) (k : ℕ) :
    (Finset.univ.filter fun i => k ≤ t (σ i)).card = (Finset.univ.filter fun i => k ≤ t i).card := by
  rw [← Finset.card_map σ.toEmbedding]
  congr 1
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · intro hi
    exact ⟨σ.symm i, by simpa using hi, σ.apply_symm_apply i⟩

variable {K : Type*} [Field K]

private theorem orderTop_coreLeft_minor (Y : K) {n : ℕ} (s t : Fin n → ℕ)
    (hs : Monotone s) (L : ℕ) (e : Fin n ↪ Fin n ⊕ Fin L) :
    (((∑ k ∈ Finset.Icc 1 L,
      prefixSum s (Finset.univ.filter fun i => k ≤ selectedIndex t (e i)).card : ℕ) : ℤ) :
        WithTop ℤ) ≤
      (RootLocal.rationalAtRoot 0 ((coreLeft Y s t L).submatrix id e).det).orderTop := by
  rw [RingHom.map_det]
  push_cast
  apply orderTop_det_ge_of_permCosts _ (fun i j => ((s i : ℕ) * selectedIndex t (e j) : ℤ))
  · intro i j
    simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
      Nat.cast_mul, selectedIndex, coreColumnIndex] using
      orderTop_coreLeft Y s t L i (e j)
  · intro σ
    let q : Fin n → ℕ := fun j => selectedIndex t (e j)
    have hw := sum_prefixSum_le_weighted_sum s (q ∘ σ.symm) hs L
    have hleft :
        (∑ k ∈ Finset.Icc 1 L, prefixSum s (Finset.univ.filter fun i => k ≤ (q ∘ σ.symm) i).card) =
          ∑ k ∈ Finset.Icc 1 L, prefixSum s (Finset.univ.filter fun i => k ≤ q i).card := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Function.comp_def, tail_comp_perm]
    rw [hleft] at hw
    have hright : (∑ i, s i * (q ∘ σ.symm) i) = ∑ j, s (σ j) * q j := by
      symm
      apply Fintype.sum_equiv σ
      intro i
      simp
    rw [hright] at hw
    exact_mod_cast hw

/-- Every core minor has at least the sum of the cut costs at zero. The left
factor pays the row cost and the triangular right factor pays for distinct modes. -/
theorem orderTop_coreDeterminant (Y : K) {n : ℕ} (s t : Fin n → ℕ)
    (hs : Monotone s) (L : ℕ) (ht : ∀ j, t j ≤ L) :
    ((coreOriginCost s t L : ℤ) : WithTop ℤ) ≤
      (RootLocal.rationalAtRoot 0
        (Matrix.of fun i j => coreEntry RatFunc.X (RatFunc.C Y) (s i) (t j)).det).orderTop := by
  rw [coreMatrix_eq_mul Y s t L ht]
  let A := coreLeft Y s t L
  let B := coreRight K t L
  let r := RootLocal.rationalAtRoot (0 : K)
  let S := (orderAtLeast K (coreOriginCost s t L)).comap r.toAddMonoidHom
  change (A * B).det ∈ S
  apply det_mul_mem_of_minors_mem
  intro e
  obtain ⟨σ, hσ⟩ := exists_alignDirect e
  let a := ∑ k ∈ Finset.Icc 1 L, prefixSum s (Finset.univ.filter fun i => k ≤ selectedIndex t (e i)).card
  let b := pathCost (intermediateSource e) (fun i => t (σ i.val)) L
  have hA := orderTop_coreLeft_minor Y s t hs L e
  have hB := orderTop_coreRight_minor (K := K) t e σ hσ L
  have hcost : coreOriginCost s t L ≤ a + b := by
    unfold coreOriginCost a b pathCost
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    let u := (Finset.univ.filter fun i => k ≤ t i).card
    let v := (Finset.univ.filter fun i => k ≤ selectedIndex t (e i)).card
    let d := cutDemand (intermediateSource e) (fun i => t (σ i.val)) k
    have hd := cutDemand_eq_selected_tail_sub e σ hσ t k
    have hdk : d ≤ k := intermediateCutDemand_le_cut e σ t k
    change d = u - v at hd
    have hdu : d ≤ u := by omega
    have hp : u - d ≤ v := by omega
    exact (coreCutCost_le s k u d (le_min hdk hdu)).trans
      (Nat.add_le_add_right (prefixSum_mono s hp) _)
  change ((coreOriginCost s t L : ℤ) : WithTop ℤ) ≤
    (r ((A.submatrix id e).det * (B.submatrix e id).det)).orderTop
  rw [map_mul, HahnSeries.orderTop_mul]
  refine le_trans ?_ (add_le_add hA hB)
  change ((coreOriginCost s t L : ℤ) : WithTop ℤ) ≤ (a : WithTop ℤ) + (b : WithTop ℤ)
  exact_mod_cast hcost

end

end LambertGap.Origin
