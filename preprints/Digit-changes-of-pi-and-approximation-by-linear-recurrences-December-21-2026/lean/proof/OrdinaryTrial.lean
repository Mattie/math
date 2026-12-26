import OrdinaryLattice
import MeanTrialIndex

namespace PiClose
open scoped BigOperators

/-- Translate the finite trial-column inequality to the cutoff lattice. -/
theorem ordinary_lattice_trial_bound {m K : ℕ} {r : Fin m → ℂ}
    {v X : Fin m → ℚ} {κ : ℚ}
    (lat : OrdinaryCutoffLattice v κ) (hK : 0 < K)
    (hv : ∀ i, 0 < v i) (hX : ∀ i, 0 < X i) (hκ : 0 < κ)
    (bo : ∀ T : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := K) r) v X T)
    (b : ∀ T : ℚ, MeanCutoffBasis (meanFullJet (K := K) r)
      (Fin.cases κ v) (Fin.cases κ X) T)
    (n : ℕ) :
    let H := (n : ℚ) / lat.D
    let f := meanOrderIndex (w := X) r K v lat.D lat.u
    let W := fun d : MeanExp X => (jetWeight X d.exponent : ℝ)
    letI : Fintype (JetRows K (Fin.cases κ v) H) :=
      meanJetRowsFintype _ (Fin.cases hκ hv) H
    (∑ i ∈ (b H).columns, jetWeight (Fin.cases κ X) i.exponent) ≤
      ∑ i ∈ meanTrialFinset bo κ H, jetWeight (Fin.cases κ X) i.exponent →
    cutoffDen f lat.k n * meanDegree (b H) ≤ cutoffCost f (fun i => (lat.D : ℝ) * W i) lat.k n := by
  classical
  dsimp only
  intro htrial
  let H : ℚ := (n : ℚ) / lat.D
  let f := meanOrderIndex (w := X) r K v lat.D lat.u
  let W := fun d : MeanExp X => (jetWeight X d.exponent : ℝ)
  let : Fintype (JetRows K (Fin.cases κ v) H) := meanJetRowsFintype _ (Fin.cases hκ hv) H
  let I := meanTrialIndex bo κ H
  let e : I ↪ MeanExp X × ℕ :=
    ⟨fun q => (q.2.val, q.1), by
      rintro ⟨s, a, ha⟩ ⟨t, b, hb⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rfl⟩
  let S : Finset (MeanExp X × ℕ) := Finset.univ.map e
  have hD : (0 : ℚ) < lat.D := by exact_mod_cast lat.D_pos
  have hDR : (0 : ℝ) < lat.D := by exact_mod_cast lat.D_pos
  have hp (q : MeanExp X × ℕ) :
      q.1 ∈ (bo (H - κ * q.2)).columns ↔ cutoffOffset f lat.k q < n := by
    rw [meanOrderIndex_columns_iff lat.D_pos lat.v_eq (fun i => (hv i).le) hK hX]
    change (f q.1 : ℚ) / lat.D < H - κ * q.2 ↔ f q.1 + lat.k * q.2 < n
    have heq : H - κ * (q.2 : ℚ) = ((n : ℚ) - (lat.k : ℚ) * q.2) / lat.D := by
      conv in (κ * (q.2 : ℚ)) => rw [lat.κ_eq]
      dsimp [H]
      ring
    rw [heq, div_lt_div_iff_of_pos_right hD, lt_sub_iff_add_lt]
    norm_cast
  have hS (q : MeanExp X × ℕ) : q ∈ S ↔ cutoffOffset f lat.k q < n := by
    rw [← hp]
    constructor
    · intro hq
      obtain ⟨j, _, he⟩ := Finset.mem_map.mp hq
      rw [← he]
      exact j.2.property
    · intro hq
      exact Finset.mem_map.mpr ⟨⟨q.2, ⟨q.1, hq⟩⟩, Finset.mem_univ _, by cases q; rfl⟩
  have hcount : cutoffCount f lat.k n = ((b H).columns.card : ℝ) := by
    unfold cutoffCount
    rw [tsum_eq_sum (s := S) (fun q hq => ite_eq_right (fun h => hq ((hS q).mpr h)))]
    have hs : (∑ q ∈ S, if cutoffOffset f lat.k q < n then (1 : ℝ) else 0) = S.card := by
      calc
        _ = ∑ _q ∈ S, (1 : ℝ) := Finset.sum_congr rfl (fun q hq => ite_eq_left ((hS q).mp hq))
        _ = _ := by simp
    rw [hs]
    have hcard : S.card = (b H).columns.card := by
      unfold S
      rw [Finset.card_map, Finset.card_univ, (b H).columns_card]
      exact Fintype.card_congr (meanTrialRowEquiv bo κ H)
    rw [hcard]
  let cost (i : MeanExp (Fin.cases κ X)) : ℝ := (jetWeight (Fin.cases κ X) i.exponent : ℝ)
  have hcost : cutoffCost f (fun i => (lat.D : ℝ) * W i) lat.k n =
      (lat.D : ℝ) * ∑ i ∈ meanTrialFinset bo κ H, cost i := by
    unfold cutoffCost
    rw [tsum_eq_sum (s := S) (fun q hq => ite_eq_right (fun h => hq ((hS q).mpr h)))]
    unfold S meanTrialFinset
    rw [Finset.mul_sum, Finset.sum_map, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro q _
    have hmem : e q ∈ S := Finset.mem_map.mpr ⟨q, Finset.mem_univ _, rfl⟩
    rw [ite_eq_left ((hS _).mp hmem)]
    change (lat.D : ℝ) * W q.2.val + (lat.k : ℝ) * q.1 =
      (lat.D : ℝ) * (jetWeight (Fin.cases κ X) (Finsupp.cons q.1 q.2.val.exponent) : ℝ)
    have hκR : (κ : ℝ) = (lat.k : ℝ) / lat.D := by
      simpa only [Rat.cast_div, Rat.cast_natCast] using congrArg (fun z : ℚ => (z : ℝ)) lat.κ_eq
    rw [meanWeight_cons]
    push_cast
    rw [hκR]
    unfold W
    field_simp
    ring
  let Z := ((b H).columns.card : ℝ)
  have hcast : (∑ i ∈ (b H).columns, cost i) ≤
      ∑ i ∈ meanTrialFinset bo κ H, cost i := by
    unfold cost
    exact_mod_cast htrial
  rw [cutoffDen, hcount, hcost]
  have hnonneg : 0 ≤ ∑ i ∈ meanTrialFinset bo κ H, cost i := by
    apply Finset.sum_nonneg
    intro i _
    unfold cost
    exact_mod_cast (Finset.sum_nonneg (fun j _ => mul_nonneg
      (show 0 ≤ (Fin.cases κ X : Fin (m+1) → ℚ) j from Fin.cases hκ.le (fun k => (hX k).le) j)
      (by positivity)) : 0 ≤ jetWeight (Fin.cases κ X) i.exponent)
  by_cases hn : (n : ℝ) * Z = 0
  · change ((n : ℝ) * Z) * meanDegree (b H) ≤ _
    rw [hn, zero_mul]
    exact mul_nonneg hDR.le hnonneg
  · change ((n : ℝ) * Z) * meanDegree (b H) ≤ _
    have heq : ((n : ℝ) * Z) * meanDegree (b H) =
        (lat.D : ℝ) * ∑ i ∈ (b H).columns, cost i := by
      have hn₀ : (n : ℝ) ≠ 0 := fun hh => hn (by rw [hh, zero_mul])
      have hZ : Z ≠ 0 := fun hh => hn (by rw [hh, mul_zero])
      change ((n : ℝ) * Z) * ((∑ i ∈ (b H).columns, cost i) / ((H : ℝ) * Z)) = _
      simp only [H, Rat.cast_div, Rat.cast_natCast]
      field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_left hcast hDR.le

end PiClose
