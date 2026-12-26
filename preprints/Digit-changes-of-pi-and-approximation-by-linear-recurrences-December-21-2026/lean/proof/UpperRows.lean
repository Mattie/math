import UpperDeficit
import OAI.NumberTheory.PiExponent.Polynomials.SimplexLog

open scoped BigOperators Topology
open Filter OAI.PiExponent OAI.PiExponent.MatrixTranslation

namespace PiClose

theorem upper_finCons_pos {m : ℕ} {w : Fin m → ℝ} {a : ℝ}
    (ha : 0 < a) (hw : ∀ i, 0 < w i) (i : Fin (m + 1)) : 0 < (Fin.cons a w : Fin (m + 1) → ℝ) i := by
  cases i using Fin.cases with
  | zero => simpa using ha
  | succ i => simpa using hw i

abbrev UpperRows {m : ℕ} (K : ℕ) (κ : ℝ) (v : Fin m → ℝ) (H : ℝ) :=
  Fin K × ↥(strictWeightedSimplex (Fin.cons κ v) H)

noncomputable def upperRowCount {m : ℕ} (K : ℕ) (κ : ℝ) (v : Fin m → ℝ) (H : ℝ) : ℕ :=
  Fintype.card (UpperRows K κ v H)

theorem upperRowCount_eq {m : ℕ} (K : ℕ) (κ : ℝ) (v : Fin m → ℝ) (H : ℝ) :
    upperRowCount K κ v H = K * (strictWeightedSimplex (Fin.cons κ v) H).card := by
  simp [upperRowCount, UpperRows]

theorem upperRows_pos {m K : ℕ} {κ H : ℝ} {v : Fin m → ℝ} (hK : 0 < K)
    (hκ : 0 < κ) (hv : ∀ i, 0 < v i) (hH : 0 < H) :
    0 < upperRowCount K κ v H := by
  rw [upperRowCount_eq]
  apply Nat.mul_pos hK
  apply Finset.card_pos.mpr
  exact ⟨0, (mem_strictWeightedSimplex
    (upper_finCons_pos hκ hv)).2 (by simpa using hH)⟩

theorem tendsto_upperRowCount {m K : ℕ} {κ : ℝ} {v : Fin m → ℝ} (hκ : 0 < κ)
    (hv : ∀ i, 0 < v i) :
    Tendsto (fun H : ℝ => (upperRowCount K κ v H : ℝ) / H ^ (m + 1))
      atTop (𝓝 ((K : ℝ) * simplexDensity (Fin.cons κ v))) := by
  have h := (tendsto_strictSimplex (Fin.cons κ v)
    (upper_finCons_pos hκ hv)).const_mul (K : ℝ)
  simpa only [upperRowCount_eq, Nat.cast_mul, mul_div_assoc] using h

theorem upperRowOrder_sum_le {m K : ℕ} {κ H : ℝ} {v : Fin m → ℝ}
    (hκ : 0 < κ) (hv : ∀ i, 0 < v i) :
    (∑ i : UpperRows K κ v H, i.2.1 0) ≤
      K * (strictWeightedSimplex (Fin.cons κ (Fin.cons κ v)) H).card := by
  classical
  let S := strictWeightedSimplex (Fin.cons κ v) H
  let S' := strictWeightedSimplex (Fin.cons κ (Fin.cons κ v)) H
  let Q := fun a : Fin (m + 1) → ℕ => Finset.range (a 0)
  let F : (Σ _ : Fin (m + 1) → ℕ, ℕ) → (Fin (m + 2) → ℕ) :=
    fun p => Fin.cons p.2 (Fin.cons (p.1 0 - p.2) (fun i => p.1 i.succ))
  have hpos : ∀ i, 0 < (Fin.cons κ v : Fin (m + 1) → ℝ) i := upper_finCons_pos hκ hv
  have hpos' : ∀ i, 0 < (Fin.cons κ (Fin.cons κ v) : Fin (m + 2) → ℝ) i := upper_finCons_pos hκ hpos
  have hc : (S.sigma Q).card ≤ S'.card := by
    apply Finset.card_le_card_of_injOn F
    · intro p hp
      obtain ⟨ha, hz⟩ := Finset.mem_sigma.mp hp
      have hz' : p.2 < p.1 0 := Finset.mem_range.mp hz
      have ha' := (mem_strictWeightedSimplex hpos).mp ha
      rw [Fin.sum_univ_succ] at ha'
      apply (mem_strictWeightedSimplex hpos').mpr
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [F, Fin.cons_zero, Fin.cons_succ, Nat.cast_sub hz'.le] at *
      linarith only [ha']
    · intro p hp q hq he
      have hz : p.2 = q.2 := congrFun he 0
      have ha : p.1 = q.1 := by
        funext i
        refine Fin.cases ?_ (fun j => congrFun he j.succ.succ) i
        have h := congrFun he (Fin.succ 0)
        change p.1 0 - p.2 = q.1 0 - q.2 at h
        have hp' := Finset.mem_range.mp (Finset.mem_sigma.mp hp).2
        have hq' := Finset.mem_range.mp (Finset.mem_sigma.mp hq).2
        change p.2 < p.1 0 at hp'
        change q.2 < q.1 0 at hq'
        omega
      exact Sigma.ext ha (heq_of_eq hz)
  change (∑ i : Fin K × S, i.2.1 0) ≤ K * S'.card
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply Nat.mul_le_mul_left
  rw [Finset.card_sigma] at hc
  change (∑ i : S, i.1 0) ≤ S'.card
  rw [Finset.sum_coe_sort S (fun a => a 0)]
  simpa [Q] using hc

theorem tendsto_logUpperRowCount_div {m K : ℕ} {κ : ℝ} {v : Fin m → ℝ}
    (hK : 0 < K) (hκ : 0 < κ) (hv : ∀ i, 0 < v i) :
    Tendsto (fun H : ℝ => Real.log (upperRowCount K κ v H : ℝ) / H) atTop (𝓝 0) :=
  tendsto_log_div_of_normalized_pow (tendsto_upperRowCount hκ hv)
    (mul_pos (by exact_mod_cast hK) (simplexDensity_pos _
      (upper_finCons_pos hκ hv)))

theorem tendsto_logTransverse_div {m : ℕ} (x : Fin m → ℝ) (J : ℝ)
    (hx : ∀ i, 0 < x i) (hJ : 0 < J) :
    Tendsto (fun H : ℝ => Real.log ((transverseIndices x (J * H)).card : ℝ) / H)
      atTop (𝓝 0) := by
  simp only [card_transverseIndices]
  have hJH : Tendsto (fun H : ℝ => J * H) atTop atTop :=
    Tendsto.const_mul_atTop hJ tendsto_id
  have h := ((tendsto_log_div_of_normalized_pow (tendsto_simplex x hx)
    (simplexDensity_pos x hx)).comp hJH).const_mul J
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
  dsimp only [Function.comp_apply]
  field_simp

end PiClose



