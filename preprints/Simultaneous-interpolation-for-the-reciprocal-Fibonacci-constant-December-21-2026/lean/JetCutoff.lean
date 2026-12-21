module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Thin

noncomputable def jetStop (s S : ℝ) : ℕ := ⌊(s-S)/2⌋₊

noncomputable def jetCut (D : ℕ) (s : ℝ) (i : ℕ) : ℕ := ⌊(D : ℝ)*(s-2*i)/2⌋₊

theorem jetStop_bounds {s S : ℝ} (h : S ≤ s) :
    S ≤ s-2*jetStop s S ∧ s-2*jetStop s S < S+2 := by
  unfold jetStop
  have hn := Nat.floor_le (show 0 ≤ (s-S)/2 by linarith)
  have hn' := Nat.lt_floor_add_one ((s-S)/2)
  constructor <;> linarith

theorem jetStop_prefix {s S : ℝ} (h : S ≤ s) {i : ℕ} (hi : i ≤ jetStop s S) :
    S ≤ s-2*i := by
  have hStop := (jetStop_bounds h).1
  have hi' : (i : ℝ) ≤ jetStop s S := by exact_mod_cast hi
  linarith

theorem jetCut_bounds (D : ℕ) {s : ℝ} {i : ℕ} (hsi : 0 ≤ s-2*i) :
    (D : ℝ)*(s-2*i)/2-1 ≤ jetCut D s i ∧
      (jetCut D s i : ℝ) ≤ (D : ℝ)*(s-2*i)/2 := by
  unfold jetCut
  have hn := Nat.floor_le (show 0 ≤ (D : ℝ)*(s-2*i)/2 by
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hsi) (by norm_num))
  have hn' := Nat.lt_floor_add_one ((D : ℝ)*(s-2*i)/2)
  exact ⟨by linarith, hn⟩

theorem jetCut_step (D : ℕ) {s : ℝ} {i : ℕ} (hsi : 2 ≤ s-2*i) :
    D ≤ jetCut D s i ∧ jetCut D s (i+1) ≤ jetCut D s i ∧
      jetCut D s i ≤ D+jetCut D s (i+1) := by
  let a := (D : ℝ)*(s-2*i)/2
  let b := (D : ℝ)*(s-2*(i+1 : ℕ))/2
  have hAs : (D : ℝ) ≤ a := by
    dsimp [a]
    have h := mul_le_mul_of_nonneg_left hsi (Nat.cast_nonneg D : (0:ℝ) ≤ D)
    linarith only [h]
  have hab : a = b+D := by
    dsimp [a,b]
    push_cast
    ring
  have hD0 : 0 ≤ (D : ℝ) := Nat.cast_nonneg _
  have ha : 0 ≤ a := hD0.trans hAs
  have hb : 0 ≤ b := by linarith
  refine ⟨Nat.le_floor hAs, Nat.le_floor ?_, ?_⟩
  · have hn : (jetCut D s (i+1) : ℝ) ≤ b := Nat.floor_le hb
    change (jetCut D s (i+1) : ℝ) ≤ a
    linarith
  · have ha' : (jetCut D s i : ℝ) ≤ a := Nat.floor_le ha
    have hb' : b < (jetCut D s (i+1) : ℝ)+1 := Nat.lt_floor_add_one b
    have hlt : (jetCut D s i : ℝ) < (D : ℝ)+jetCut D s (i+1)+1 := by linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast hlt)

end Thin
