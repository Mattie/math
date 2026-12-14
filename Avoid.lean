module

public import VandNorm
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section

namespace Multiplicity
variable {p n L t m k : ℕ} [Fact p.Prime] {α : ℝ}

theorem avoid (e : Fin n → ℕ) (d : ℕ) {q : ℕ} (hq : n < q) :
    ∃ i ≤ n, ∀ j, e j % q ≠ (d+i) % q := by
  by_contra! h
  have H (i : Fin (n+1)) := h i.val (by omega)
  choose f hf using H
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hmod : Nat.ModEq q (d+i.val) (d+j.val) := by
    unfold Nat.ModEq
    rw [← hf i, ← hf j, he]
  have eq := Nat.ModEq.add_left_cancel' d hmod
  unfold Nat.ModEq at eq
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at eq
  exact hne (Fin.ext eq)

theorem attainable_mono (hmt : m ≤ t) (h : k ∈ attainable p n α t) :
    k ∈ attainable p n α m := by
  obtain ⟨F,hi,hc,hw,f,hf,u,hu,hl⟩ := h
  exact ⟨F,hi,hc,hw,f,hf,u,hmt.trans hu,hl⟩

def lowDegrees (l b : ℕ) : Fin (l+1) → ℕ := Fin.cons (max b l) Fin.val

theorem low_inj (l b : ℕ) : Function.Injective (lowDegrees l b) := by
  apply Fin.cons_injective_of_injective _ Fin.val_injective
  rintro ⟨i,h⟩
  exact (i.isLt.trans_le (le_max_right b l)).ne h

theorem low_mem (l b : ℕ) : ∃ i, lowDegrees l b i = b := by
  rcases le_or_gt l b with h | h
  · exact ⟨0, by simp [lowDegrees, max_eq_left h]⟩
  · exact ⟨(⟨b,h⟩ : Fin l).succ, by simp only [lowDegrees, Fin.cons_succ]⟩

theorem low_sum (l b : ℕ) : (∑ i, lowDegrees l b i) = tri (l+1) + (b-l) := by
  rw [Fin.sum_univ_succ, tri_succ]
  simp only [lowDegrees, Fin.cons_zero, Fin.cons_succ, tri]
  omega

theorem low_le (l b : ℕ) (i : Fin (l+1)) : lowDegrees l b i ≤ b+l := by
  cases i using Fin.cases with
  | zero => simp only [lowDegrees, Fin.cons_zero]; omega
  | succ i => simp only [lowDegrees, Fin.cons_succ]; omega

theorem choose_degree (e : Fin n → ℕ) {q : ℕ} (hq : n < q) (t b : ℕ)
    (x : ℝ) (hbig : (n:ℝ)+2 < x) (hsmall : x+(b:ℝ) < t) :
    ∃ a : ℕ, b < a ∧ a < t ∧ x - n - 2 ≤ (t:ℝ) - a ∧ (t:ℝ) - a < x ∧
      ∀ j, e j % q ≠ a % q := by
  let D := ⌊x⌋₊
  have hD : (D:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx : x < (D:ℝ)+1 := Nat.lt_floor_add_one x
  have hd : D + b < t := by exact_mod_cast (show (D:ℝ)+b < t by linarith)
  have hn : n + 1 < D := by exact_mod_cast (show (n:ℝ)+1 < D by linarith)
  obtain ⟨i,hi,hsep⟩ := avoid e (t-D+1) hq
  refine ⟨t-D+1+i,by omega,by omega,?_,?_,hsep⟩
  · push_cast [Nat.cast_sub (show D ≤ t by omega)]
    linarith [show (i:ℝ) ≤ n by exact_mod_cast hi]
  · push_cast [Nat.cast_sub (show D ≤ t by omega)]
    linarith [Nat.cast_nonneg (α := ℝ) i]

end Multiplicity
