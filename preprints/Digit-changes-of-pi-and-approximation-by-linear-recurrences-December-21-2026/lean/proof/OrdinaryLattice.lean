import OrdinaryTransport
import PartitionInterface
import CutoffTransport

namespace PiClose
open Real Filter
open scoped Topology BigOperators

structure OrdinaryCutoffLattice {m : ℕ} (v : Fin m → ℚ) (κ : ℚ) where
  D : ℕ
  u : Fin m → ℕ
  k : ℕ
  D_pos : 0 < D
  k_pos : 0 < k
  v_eq : ∀ i, v i = (u i : ℚ) / D
  κ_eq : κ = (k : ℚ) / D

private theorem ordinary_common_denominator {n : ℕ} (w : Fin n → ℚ)
    (hw : ∀ i, 0 < w i) :
    ∃ D : ℕ, 0 < D ∧ ∃ u : Fin n → ℕ, (∀ i, 0 < u i) ∧
      ∀ i, w i = (u i : ℚ) / D := by
  classical
  let D := ∏ i, (w i).den
  have hD : 0 < D := Finset.prod_pos fun i _ => (w i).den_pos
  have hdvd (i : Fin n) : (w i).den ∣ D :=
    Finset.dvd_prod_of_mem (fun j => (w j).den) (Finset.mem_univ i)
  choose d hd using hdvd
  have hdp (i : Fin n) : 0 < d i := by
    have h := hd i
    by_contra! hn
    simp [show d i = 0 by omega, hD.ne'] at h
  let u := fun i => (w i).num.toNat * d i
  have hnum (i : Fin n) : 0 < (w i).num := Rat.num_pos.2 (hw i)
  refine ⟨D, hD, u, fun i => Nat.mul_pos (by have := hnum i; omega) (hdp i), ?_⟩
  intro i
  have hin : ((w i).num.toNat : ℚ) = (w i).num := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (hnum i).le]
  have hmul := congrArg (fun n : ℕ => (n : ℚ)) (hd i)
  push_cast at hmul
  change w i = ((w i).num.toNat * d i : ℕ) / (D : ℚ)
  push_cast
  calc
    _ = ((w i).num : ℚ) / (w i).den := (Rat.num_div_den (w i)).symm
    _ = _ := by
      rw [hin, hmul]
      field_simp [show (d i : ℚ) ≠ 0 by exact_mod_cast (hdp i).ne']

theorem ordinary_exists_cutoff_lattice {m : ℕ} {v : Fin m → ℚ} {κ : ℚ}
    (hv : ∀ i, 0 < v i) (hκ : 0 < κ) : Nonempty (OrdinaryCutoffLattice v κ) := by
  have hp : ∀ i, 0 < (Fin.cons κ v : Fin (m + 1) → ℚ) i := by
    intro i
    cases i using Fin.cases
    · simpa only [Fin.cons_zero] using hκ
    · simpa only [Fin.cons_succ] using hv _
  obtain ⟨D, hD, u, hu, heq⟩ := ordinary_common_denominator (Fin.cons κ v) hp
  exact ⟨⟨D, fun i => u i.succ, u 0, hD, hu 0, fun i => heq i.succ, heq 0⟩⟩

theorem ordinary_lambda_volume {m : ℕ} {t : ℝ} (h : OrdinaryRegular (m : ℝ) t) :
    ordinaryLambdaO m t ^ m * ordinaryU m t ^ m = (ordinaryK m t : ℝ) := by
  have hm := h.m_pos
  have hu := ordinary_U_pos hm.le (t := t)
  have hLam : 0 < ordinaryLambdaO m t := Real.exp_pos _
  have hk : (0 : ℝ) < ordinaryK m t := by exact_mod_cast h.K_pos
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr hk)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    ordinaryLambdaO, Real.log_exp]
  field_simp
  ring

theorem ordinary_lambda_product {m : ℕ} {t : ℝ} (h : OrdinaryRegular (m : ℝ) t)
    (X : Fin m → ℝ) :
    (∏ i, ordinaryU m t * X i) * ordinaryLambdaO m t ^ m =
      (ordinaryK m t : ℝ) * ∏ i, X i := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_right_comm, mul_comm (ordinaryU m t ^ m), ordinary_lambda_volume h]

/-- Obtain the initial cofinal sequence from the finite trial bound and the ordinary moment. -/
theorem ordinary_initial_sequence_of_lattice {m K : ℕ} {r : Fin m → ℂ}
    {v X : Fin m → ℚ} {κ : ℚ}
    (lat : OrdinaryCutoffLattice v κ) (hK : 0 < K)
    (hv : ∀ i, 0 < v i) (hX : ∀ i, 0 < X i)
    (bo : ∀ T : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := K) r) v X T)
    (b : ∀ T : ℚ, MeanCutoffBasis (meanFullJet (K := K) r)
      (Fin.cons κ v) (Fin.cons κ X) T)
    {c C : ℝ} (hc : 0 < c) (ho : MeanInterpolation (meanOrdinaryJet (K := K) r) v X c)
    (hC : 0 ≤ C) :
    let f := meanOrderIndex (w := X) r K v lat.D lat.u
    let W := fun d : MeanExp X => (jetWeight X d.exponent : ℝ)
    (∀ η > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, θ * cutoffThermal f W lat.D θ ≤ C + η) →
    (∀ n, cutoffDen f lat.k n * meanDegree (b ((n : ℚ) / lat.D)) ≤
      cutoffCost f (fun i => (lat.D : ℝ) * W i) lat.k n) →
    ∃ H : ℕ → ℚ, Tendsto (fun j => (H j : ℝ)) atTop atTop ∧
      ∀ η > 0, ∀ᶠ j in atTop, meanDegree (b (H j)) ≤ (1+C)/((m : ℝ)+2) + η := by
  dsimp only
  intro hM htrial
  let f := meanOrderIndex (w := X) r K v lat.D lat.u
  let W := fun d : MeanExp X => (jetWeight X d.exponent : ℝ)
  let : Nonempty (MeanExp X) := ⟨MeanExp.ofExponent 0⟩
  have hD : (0 : ℝ) < lat.D := by exact_mod_cast lat.D_pos
  have hW (i : MeanExp X) : 0 ≤ W i := by
    change 0 ≤ (jetWeight X i.exponent : ℝ)
    exact_mod_cast (Finset.sum_nonneg (fun j _ => mul_nonneg (hX j).le (by positivity)) :
      0 ≤ jetWeight X i.exponent)
  have hF : Tendsto (fun θ : ℝ => θ * cutoffThermal f (fun i => (f i : ℝ)/lat.D) lat.D θ)
      (𝓝[>] (0 : ℝ)) (𝓝 (m : ℝ)) := by
    simpa only [partitionOrderMean, partitionWeight, partitionZ, meanOrder, Rat.cast_div,
      Rat.cast_natCast, cutoffThermal, cutoffBoltzmann, f] using
      partition_ordinary_scaled_order lat.D_pos lat.v_eq hv hK hX bo
  have hs (θ : ℝ) (hθ : 0 < θ) :
      Summable (cutoffBoltzmann f lat.D θ) ∧
      Summable (fun i => W i * cutoffBoltzmann f lat.D θ i) ∧
      Summable (fun i => ((f i : ℝ) / lat.D) * cutoffBoltzmann f lat.D θ i) := by
    obtain ⟨e, he⟩ := meanOrdinary_orderEquiv lat.D_pos lat.v_eq (fun i => (hv i).le) hK hX bo
    let F := meanOrder (w := X) r K v lat.D lat.u
    have hp := (partition_hasSum_weight F v e he hv hθ).summable
    have hf := (partition_hasSum_order F v e he hv hθ).summable
    obtain ⟨B, _, hB⟩ := meanOrder_degree_lower (a := r) lat.D_pos lat.v_eq hv hK hX hc ho
    have hcost (i : MeanExp X) : W i ≤ c * ((F i : ℝ) + B) := by
      exact ((div_le_iff₀ hc).mp (sub_le_iff_le_add.mp (hB i))).trans_eq (mul_comm _ _)
    have hw := partition_summable_cost hp hf hW hcost
    have hfEq (i) : partitionWeight F θ i = cutoffBoltzmann f lat.D θ i := by
      simp only [partitionWeight, F, meanOrder, Rat.cast_div, Rat.cast_natCast, cutoffBoltzmann, f]
    refine ⟨hp.congr hfEq, hw.congr (fun i => by rw [hfEq]), ?_⟩
    simpa only [partitionWeight, F, meanOrder, Rat.cast_div, Rat.cast_natCast,
      cutoffBoltzmann, f] using hf
  have hcofinal (η : ℝ) (hη : 0 < η) :
      ∃ᶠ n : ℕ in atTop, meanDegree (b ((n : ℚ) / lat.D)) ≤ (1 + C) / ((m : ℝ)+2) + η :=
    cutoff_cofinal_thermal lat.D_pos lat.k_pos (Nat.cast_nonneg _) hC hη hW hs hF hM htrial
  obtain ⟨n, hn, hG⟩ := cutoff_extract lat.D_pos hcofinal
  refine ⟨fun j => (n j : ℚ) / lat.D, ?_, hG⟩
  simpa only [Rat.cast_div, Rat.cast_natCast] using hn

end PiClose
