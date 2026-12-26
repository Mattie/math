import PiExchangeComplexity.ExchangeLemma
import PiExchangeComplexity.Tuples
import Mathlib.Order.Fin.Basic

namespace PiExchange

/-- The consecutive inequalities suffice, including when the index type is empty. -/
theorem gaps {n : ℕ} {c : ℝ} {w : Fin n → ℝ} (hc : 1 ≤ c) (hw : ∀ i, 0 ≤ w i)
    (step : ∀ j i, j.val+1 = i.val → c*w j < w i) :
    ∀ j i, j < i → c*w j < w i := by
  cases n with
  | zero => exact fun j => Fin.elim0 j
  | succ n =>
    have mono : StrictMono w := Fin.strictMono_iff_lt_succ.mpr fun j =>
      (le_mul_of_one_le_left (hw j.castSucc) hc).trans_lt (step _ _ rfl)
    intro j i h
    let k : Fin (n+1) := ⟨j.val+1,by omega⟩
    exact (step j k rfl).trans_le (mono.monotone (Fin.mk_le_mk.mpr h))

theorem ratioOfAdjacent {n : ℕ} {w cost : Fin n → ℝ} {M R : ℝ}
    (hm : 1 ≤ M) (hr : 1 ≤ R) (pos : ∀ i, 0 < w i)
    (bound : ∀ i, 0 < cost i ∧ cost i ≤ R*w i)
    (step : ∀ j i, j.val+1 = i.val → M*R^n*w j < w i) : Ratio w cost M R :=
  ⟨hm,hr,pos,bound,gaps (one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ hr))
    (fun i => (pos i).le) step⟩

theorem chainOfAdjacent (a : ℕ) (q : Fin (dim a) → ℕ)
    (first : (D a:ℝ) < weight (q ⟨0,dim_pos a⟩))
    (step : ∀ j i : Fin (dim a), j.val+1 = i.val → (D a:ℝ)*weight (q j) < weight (q i)) :
    Chain a q := by
  have hd : (1:ℝ) ≤ D a := by
    exact_mod_cast (show 1 ≤ D a from (Hpos a).trans_le (D_large a).2)
  have hw (i : Fin (dim a)) : 0 ≤ weight (q i) := Nat.cast_nonneg _
  have all := gaps hd hw step
  refine ⟨fun i => ?_,all⟩
  let z : Fin (dim a) := ⟨0,dim_pos a⟩
  rcases (show z ≤ i from Nat.zero_le i.val).eq_or_lt with he|hl
  · exact he ▸ (show (D a:ℝ) < weight (q z) from first)
  exact (first.trans_le (le_mul_of_one_le_left (hw z) hd)).trans (all z i hl)

end PiExchange
