import PiExchangeComplexity.Counting
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Passage from dyadic precision to every real precision in (0, 1]. -/

namespace PiExchange
open Real

/-- Reduced rationals with a fixed improvement over the ordinary exponent two. -/
def ordinarySet (ε : ℝ) : Set ℚ :=
  {x : ℚ | 2 ≤ x.den ∧ |π - (x:ℝ)| ≤ (x.den:ℝ)^(-(2+ε))}

theorem ordinaryContinuous (ex : Exclusion) (ε : ℝ) (hp : 0 < ε) (hle : ε ≤ 1) :
    (ordinarySet ε).Finite ∧ ((ordinarySet ε).ncard : ℝ) ≤
      (32 * (18 + 964*409600) * 12^2) * (1/ε)^3 * log (2/ε)^2 := by
  have hi : 1 ≤ 1 / ε := (le_div_iff₀ hp).mpr (by simpa)
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hi (by norm_num : (1:ℝ) < 2)
  let a := n+1
  have heq : (H a:ℝ) = 2^(n+1) := by simp [H, a]
  have hw : (1:ℝ) ≤ H a := by exact_mod_cast (show 1 ≤ H a from Hpos a)
  have hu : u a ≤ ε := by
    unfold u
    rw [heq]
    exact (one_div_le_one_div_of_le (by positivity) hn'.le).trans (by simp)
  have bound : (H a:ℝ) ≤ 2 / ε := by
    rw [heq, pow_succ']
    linarith [show (2:ℝ) / ε = 2 * (1/ε) by ring]
  have sub : ordinarySet ε ⊆ {x | Ordinary a x} := by
    rintro x ⟨hden, hx⟩
    have hx1 : (1:ℝ) ≤ x.den := by exact_mod_cast (show 1 ≤ x.den by omega)
    exact ⟨hden, hx.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))⟩
  have fin := ordinaryFinite ex a
  refine ⟨fin.subset sub, ?_⟩
  have le : ((ordinarySet ε).ncard : ℝ) ≤ ({x | Ordinary a x}.ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard sub fin
  have two : (2:ℝ) ≤ 2/ε := (le_div_iff₀ hp).mpr (by linarith)
  have lo : 0 ≤ log (2 * H a) := log_nonneg (by linarith)
  have high : log (2 * H a) ≤ 2 * log (2/ε) := by
    rw [Real.log_mul (by norm_num) (by linarith : (H a:ℝ) ≠ 0)]
    linarith [Real.log_le_log (by norm_num) two, Real.log_le_log (by linarith) bound]
  calc
    _ ≤ ((18 + 964*409600)*12^2) * (H a:ℝ)^3 * (log (2*H a))^2 :=
      le.trans (ordinaryLogBound ex a)
    _ ≤ ((18 + 964*409600)*12^2) * (2/ε)^3 * (2*log (2/ε))^2 := by gcongr
    _ = _ := by ring

end PiExchange
