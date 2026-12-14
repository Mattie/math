module

public import RowNorm
public import FirstColumn

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n M : ℕ} [Fact p.Prime] {r s B : ℝ}

theorem scale_cast (hr : 0 < r) (L : Fin n → ℕ) (hL : ∀ i, L i + 1 ≤ M)
    (u : (PadicComplex p)[X]) :
    gn r u ≤ (M+1 : ℝ)^n * gn r ((∏ i, ((L i+1 : ℕ) : (PadicComplex p)[X])) * u) := by
  have hc (a : ℕ) : gn r (a : (PadicComplex p)[X]) = ‖(a : PadicComplex p)‖ := by
    simpa using gn_C r (a : PadicComplex p)
  rw [gn_mul hr, gn_prod hr, ← mul_assoc]
  apply le_mul_of_one_le_left (gn_nonneg hr _)
  rw [show ((M:ℝ)+1)^n = ∏ _ : Fin n, ((M:ℝ)+1) by simp, ← Finset.prod_mul_distrib]
  apply Finset.one_le_prod₀
  intro i _
  rw [hc]
  have hp : 0 < ‖((L i+1 : ℕ) : PadicComplex p)‖ :=
    norm_pos_iff.mpr (by exact_mod_cast Nat.succ_ne_zero (L i))
  exact (inv_le_iff_one_le_mul₀ hp).mp ((inverse_norm_nat p (Nat.succ_pos (L i))).trans
    ((Nat.cast_le.mpr (hL i)).trans (le_add_of_nonneg_right zero_le_one)))

theorem MinorBound.from_tail {F : Fin (n+1) → PowerSeries (PadicComplex p)[X]}
    {g : (PadicComplex p)[X]} (hr : 0 < r) (hs : 0 < s) (hF : F 0 = PowerSeries.C g)
    (hB : 0 ≤ B) (htail : MinorBound r s (tailDer F) M B) :
    MinorBound r s F M (((M:ℝ)+1)^n * gn r g * s^n * B) := by
  intro J hJ
  have hg := gn_nonneg hr g
  have hz : rd F J = 0 → gn r (rd F J) * s ^ (∑ i, J i) ≤
      ((M:ℝ)+1)^n * gn r g * s^n * B := by
    intro h
    rw [h, gn_zero, zero_mul]
    positivity
  by_cases hi : Function.Injective J
  swap
  · exact hz (rd_repeat _ _ hi)
  by_cases h0 : ∃ t, J t = 0
  swap
  · apply hz
    apply Matrix.det_eq_zero_of_column_eq_zero 0
    intro i
    simp [rows, hF, PowerSeries.coeff_C, show J i ≠ 0 from fun e => h0 ⟨i,e⟩]
  obtain ⟨t,ht⟩ := h0
  let L := fun i : Fin n => J (t.succAbove i) - 1
  have hl (i : Fin n) : J (t.succAbove i) = L i + 1 := by
    have hn : J (t.succAbove i) ≠ 0 := fun e => Fin.succAbove_ne t i (hi (e.trans ht.symm))
    unfold L
    omega
  have hm (i : Fin n) : L i + 1 ≤ M := (hl i).symm.trans_le (hJ _)
  have hsum : (∑ i, J i) = (∑ i, L i) + n := by
    rw [Fin.sum_univ_succAbove J t, ht, zero_add]
    simp only [hl, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have ha := scale_cast hr L hm (rd F J)
  rw [rd_const_col hF J t ht L hl, gn_mul hr, gn_mul hr, gn_pow hr, gn_neg,
    gn_one, one_pow, one_mul] at ha
  rw [hsum, pow_add]
  refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
  calc
    _ = ((M:ℝ)+1)^n * gn r g * s^n * (gn r (rd (tailDer F) L) * s^(∑ i, L i)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (htail L (fun i => (Nat.le_succ _).trans (hm i))) (by positivity)

end Multiplicity
