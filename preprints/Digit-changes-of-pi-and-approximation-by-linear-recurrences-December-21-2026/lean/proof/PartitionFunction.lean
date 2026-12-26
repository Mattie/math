import MeanOrderCount

namespace PiClose

noncomputable section
open scoped BigOperators
open Filter

private def partitionFinSucc (n : ℕ) : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) where
  toFun k := (k 0, fun i => k i.succ)
  invFun k := Fin.cons k.1 k.2
  left_inv k := by funext i; cases i using Fin.cases <;> rfl
  right_inv k := rfl

set_option maxHeartbeats 1000000 in
theorem partition_hasSum_prod_fin {n : ℕ} (f : Fin n → ℕ → ℝ) (s : Fin n → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) (hs : ∀ i, HasSum (f i) (s i)) :
    HasSum (fun k : Fin n → ℕ => ∏ i, f i (k i)) (∏ i, s i) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have htail := ih (fun i => f i.succ) (fun i => s i.succ)
      (fun i j => hf i.succ j) (fun i => hs i.succ)
    have hsum : Summable (fun p : ℕ × (Fin n → ℕ) => f 0 p.1 * ∏ i, f i.succ (p.2 i)) := by
      classical
      apply (summable_prod_of_nonneg (fun p : ℕ × (Fin n → ℕ) => mul_nonneg (hf 0 p.1)
        (Finset.prod_nonneg (fun i _ => hf i.succ (p.2 i))))).mpr
      refine ⟨fun k => ?_, ?_⟩
      · change Summable (fun a : Fin n → ℕ => f 0 k * ∏ i, f i.succ (a i))
        exact htail.summable.mul_left (f 0 k)
      · change Summable (fun k : ℕ => ∑' a : Fin n → ℕ, f 0 k * ∏ i, f i.succ (a i))
        simp_rw [tsum_mul_left, htail.tsum_eq]
        exact (hs 0).summable.mul_right _
    have h := (partitionFinSucc n).hasSum_iff.mpr ((hs 0).mul htail hsum)
    rw [Fin.prod_univ_succ]
    apply h.congr_fun
    intro k
    rw [Fin.prod_univ_succ]
    rfl

private theorem partition_hasSum_repeated {n K : ℕ} {f : (Fin n → ℕ) → ℝ} {s : ℝ}
    (hf : ∀ k, 0 ≤ f k) (hs : HasSum f s) :
    HasSum (fun p : Fin K × (Fin n → ℕ) => f p.2) ((K : ℝ) * s) := by
  classical
  have ht : Summable (fun p : Fin K × (Fin n → ℕ) => f p.2) := by
    apply (summable_prod_of_nonneg (fun p : Fin K × (Fin n → ℕ) => hf p.2)).mpr
    exact ⟨fun _ => hs.summable, summable_of_hasFiniteSupport (Set.toFinite _)⟩
  have hb := ht.hasSum
  rw [ht.tsum_prod' (fun _ => hs.summable), show (∑' _ : Fin K, ∑' k, f k) = (K : ℝ) * s by
    simp [hs.tsum_eq]] at hb
  exact hb

def partitionWeight {A : Type} (F : A → ℚ) (θ : ℝ) (a : A) : ℝ :=
  Real.exp (-θ * (F a : ℝ))

def partitionZ {A : Type} (F : A → ℚ) (θ : ℝ) : ℝ :=
  ∑' a, partitionWeight F θ a

def partitionOrderMean {A : Type} (F : A → ℚ) (θ : ℝ) : ℝ :=
  (∑' a, (F a : ℝ) * partitionWeight F θ a) / partitionZ F θ

def partitionGeom (θ v : ℝ) : ℝ :=
  Real.exp (-θ * v)

theorem partitionGeom_pos (θ v : ℝ) : 0 < partitionGeom θ v := Real.exp_pos _

theorem partitionGeom_lt_one {θ v : ℝ} (hθ : 0 < θ) (hv : 0 < v) :
    partitionGeom θ v < 1 := by
  unfold partitionGeom
  apply Real.exp_lt_one_iff.mpr
  nlinarith only [mul_pos hθ hv]

private def partitionCoordinates {A : Type} {n K : ℕ}
    (e : A ≃ Fin K × (Fin n →₀ ℕ)) : A ≃ Fin K × (Fin n → ℕ) :=
  e.trans (Equiv.prodCongr (Equiv.refl _) Finsupp.equivFunOnFinite)

private theorem partitionWeight_coordinates {A : Type} {n K : ℕ}
    (F : A → ℚ) (v : Fin n → ℚ) (e : A ≃ Fin K × (Fin n →₀ ℕ))
    (he : ∀ a, F a = jetWeight v (e a).2) (θ : ℝ) (a : A) :
    partitionWeight F θ a = ∏ i, partitionGeom θ (v i : ℝ) ^ ((partitionCoordinates e a).2 i) := by
  unfold partitionWeight partitionGeom
  rw [he, jetWeight]
  push_cast
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← Real.exp_nat_mul]
  congr 1
  have h : (partitionCoordinates e a).2 i = (e a).2 i := rfl
  rw [h]
  ring

theorem partition_hasSum_weight {A : Type} {n K : ℕ}
    (F : A → ℚ) (v : Fin n → ℚ) (e : A ≃ Fin K × (Fin n →₀ ℕ))
    (he : ∀ a, F a = jetWeight v (e a).2) (hv : ∀ i, 0 < v i) {θ : ℝ} (hθ : 0 < θ) :
    HasSum (partitionWeight F θ) ((K : ℝ) * ∏ i, (1 - partitionGeom θ (v i : ℝ))⁻¹) := by
  let q := fun i : Fin n => partitionGeom θ (v i : ℝ)
  have hq (i : Fin n) : 0 < q i := partitionGeom_pos _ _
  have hq' (i : Fin n) : q i < 1 := partitionGeom_lt_one hθ (by exact_mod_cast hv i)
  have hs := partition_hasSum_prod_fin (fun i k => q i ^ k) _ (fun i k => pow_nonneg (hq i).le k)
    (fun i => hasSum_geometric_of_lt_one (hq i).le (hq' i))
  have h := (partitionCoordinates e).hasSum_iff.mpr
    (partition_hasSum_repeated (K := K) (fun k => Finset.prod_nonneg (fun i _ => pow_nonneg (hq i).le _)) hs)
  exact h.congr_fun (fun a => partitionWeight_coordinates F v e he θ a)

theorem partitionZ_pos {A : Type} {n K : ℕ} {F : A → ℚ} {v : Fin n → ℚ}
    (e : A ≃ Fin K × (Fin n →₀ ℕ)) (he : ∀ a, F a = jetWeight v (e a).2)
    (hv : ∀ i, 0 < v i) (hK : 0 < K) {θ : ℝ} (hθ : 0 < θ) :
    0 < partitionZ F θ := by
  unfold partitionZ
  rw [(partition_hasSum_weight F v e he hv hθ).tsum_eq]
  exact mul_pos (by exact_mod_cast hK)
    (Finset.prod_pos (fun i _ => inv_pos.mpr (sub_pos.mpr
      (partitionGeom_lt_one hθ (by exact_mod_cast hv i)))))

private theorem partition_prod_replace {n : ℕ} (f : Fin n → ℝ) (i : Fin n) (c : ℝ) :
    (∏ j, if j = i then c * f j else f j) = c * ∏ j, f j := by
  classical
  rw [← Finset.prod_erase_mul Finset.univ (fun j => if j = i then c * f j else f j)
    (Finset.mem_univ i), ← Finset.prod_erase_mul Finset.univ f (Finset.mem_univ i)]
  simp only [ite_true]
  have he : (∏ j ∈ Finset.univ.erase i, if j = i then c * f j else f j) =
      ∏ j ∈ Finset.univ.erase i, f j :=
    Finset.prod_congr rfl (fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1)
  rw [he]
  ring

set_option maxHeartbeats 1200000 in
theorem partition_hasSum_order {A : Type} {n K : ℕ}
    (F : A → ℚ) (v : Fin n → ℚ) (e : A ≃ Fin K × (Fin n →₀ ℕ))
    (he : ∀ a, F a = jetWeight v (e a).2) (hv : ∀ i, 0 < v i) {θ : ℝ} (hθ : 0 < θ) :
    HasSum (fun a => (F a : ℝ) * partitionWeight F θ a)
      (((K : ℝ) * ∏ i, (1 - partitionGeom θ (v i : ℝ))⁻¹) *
        ∑ i, (v i : ℝ) * partitionGeom θ (v i : ℝ) / (1 - partitionGeom θ (v i : ℝ))) := by
  classical
  let q := fun i : Fin n => partitionGeom θ (v i : ℝ)
  let t := fun i : Fin n => (1 - q i)⁻¹
  let u := fun i : Fin n => (v i : ℝ) * q i / (1 - q i)
  let g := fun k : Fin n → ℕ => ∏ j, q j ^ k j
  have hq (i : Fin n) : 0 < q i := partitionGeom_pos _ _
  have hq' (i : Fin n) : q i < 1 := partitionGeom_lt_one hθ (by exact_mod_cast hv i)
  have hv' (i : Fin n) : (0 : ℝ) < v i := by exact_mod_cast hv i
  have ht (i : Fin n) : HasSum (fun k : ℕ => q i ^ k) (t i) :=
    hasSum_geometric_of_lt_one (hq i).le (hq' i)
  have hi (i : Fin n) : HasSum (fun k : Fin n → ℕ => (v i : ℝ) * (k i : ℝ) * g k)
      (u i * ∏ j, t j) := by
    let f := fun j : Fin n => fun k : ℕ => if j = i then (v j : ℝ) * k * q j ^ k else q j ^ k
    let s := fun j : Fin n => if j = i then u i * t j else t j
    have hs (j : Fin n) : HasSum (f j) (s j) := by
      by_cases hj : j = i
      · subst j
        have hn : ‖q i‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (hq i)]; exact hq' i
        have hb := (hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left (v i : ℝ)
        have heq : (v i : ℝ) * (q i / (1 - q i) ^ 2) = u i * t i := by
          dsimp [u,t]
          field_simp [(sub_pos.mpr (hq' i)).ne']
        rw [heq] at hb
        simpa only [f, s, ite_true, eq_self, mul_assoc] using hb
      · simpa only [f, s, ite_eq_right hj] using ht j
    have hf (j : Fin n) (k : ℕ) : 0 ≤ f j k := by
      dsimp [f]
      split
      · exact mul_nonneg (mul_nonneg (hv' j).le (Nat.cast_nonneg _)) (pow_nonneg (hq j).le _)
      · exact pow_nonneg (hq j).le _
    have hh := partition_hasSum_prod_fin f s hf hs
    have hprod : (∏ j, s j) = u i * ∏ j, t j := partition_prod_replace t i (u i)
    rw [hprod] at hh
    apply hh.congr_fun
    intro k
    have hpoint : ∀ j, f j (k j) = if j = i then ((v i : ℝ) * k i) * q j ^ k j else q j ^ k j := by
      intro j
      by_cases hj : j = i <;> simp [f, hj]
    simp_rw [hpoint, partition_prod_replace]
    rfl
  have hm (i : Fin n) : HasSum
      (fun a => (v i : ℝ) * (((partitionCoordinates e a).2 i : ℕ) : ℝ) * partitionWeight F θ a)
      (((K : ℝ) * ∏ j, t j) * u i) := by
    have hpos (k : Fin n → ℕ) : 0 ≤ (v i : ℝ) * (k i : ℝ) * g k :=
      mul_nonneg (mul_nonneg (hv' i).le (Nat.cast_nonneg _))
        (Finset.prod_nonneg (fun j _ => pow_nonneg (hq j).le _))
    have h := (partitionCoordinates e).hasSum_iff.mpr (partition_hasSum_repeated (K := K) hpos (hi i))
    rw [show (K : ℝ) * (u i * ∏ j, t j) = (K : ℝ) * (∏ j, t j) * u i by ring] at h
    apply h.congr_fun
    intro a
    rw [partitionWeight_coordinates F v e he θ]
    rfl
  have hh (s : Finset (Fin n)) : HasSum
      (fun a => ∑ i ∈ s, (v i : ℝ) * (((partitionCoordinates e a).2 i : ℕ) : ℝ) * partitionWeight F θ a)
      (∑ i ∈ s, ((K : ℝ) * ∏ j, t j) * u i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hm i).add ih
  have ht' := hh Finset.univ
  rw [← Finset.mul_sum] at ht'
  apply ht'.congr_fun
  intro a
  rw [he a, jetWeight, Rat.cast_sum, Finset.sum_mul]
  simp only [Rat.cast_mul, Rat.cast_natCast]
  rfl

theorem partitionOrderMean_eq {A : Type} {n K : ℕ}
    (F : A → ℚ) (v : Fin n → ℚ) (e : A ≃ Fin K × (Fin n →₀ ℕ))
    (he : ∀ a, F a = jetWeight v (e a).2) (hv : ∀ i, 0 < v i) (hK : 0 < K)
    {θ : ℝ} (hθ : 0 < θ) :
    partitionOrderMean F θ =
      ∑ i, (v i : ℝ) * partitionGeom θ (v i : ℝ) / (1 - partitionGeom θ (v i : ℝ)) := by
  have hs := partition_hasSum_weight F v e he hv hθ
  have hn := (partitionZ_pos e he hv hK hθ).ne'
  unfold partitionZ at hn
  rw [hs.tsum_eq] at hn
  rw [partitionOrderMean, (partition_hasSum_order F v e he hv hθ).tsum_eq, partitionZ, hs.tsum_eq]
  exact mul_div_cancel_left₀ _ hn

theorem partition_summable_cost {A : Type} {F : A → ℚ} {W : A → ℝ} {θ c C : ℝ}
    (hZ : Summable (partitionWeight F θ))
    (hF : Summable (fun a => (F a : ℝ) * partitionWeight F θ a))
    (hW : ∀ a, 0 ≤ W a) (hcost : ∀ a, W a ≤ c * ((F a : ℝ) + C)) :
    Summable (fun a => W a * partitionWeight F θ a) := by
  have hs := (hF.mul_left c).add (hZ.mul_left (c * C))
  refine hs.of_nonneg_of_le (fun a => mul_nonneg (hW a) (Real.exp_nonneg _)) (fun a => ?_)
  have h := mul_le_mul_of_nonneg_right (hcost a) (Real.exp_nonneg (-θ * (F a : ℝ)))
  unfold partitionWeight at *
  nlinarith only [h]

end
end PiClose
