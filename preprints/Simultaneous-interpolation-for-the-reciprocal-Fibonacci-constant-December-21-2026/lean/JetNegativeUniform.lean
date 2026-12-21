module

public import JetNegative
public import JetNegativeLevels

@[expose] public section

open Finset FibonacciMass

namespace FibFrame.Gates

open Packed Thin

theorem divergent_gate_uniform :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ n (i : RootIndex n), i ∈ band n false →
      let s := radial i
      let x := coordPoint i
      let u := divergentGate i
      let A := B*Real.exp (289*jetPhiLog*s^2/4+C*s)
      ‖u.1‖ ≤ A ∧ ‖u.2‖ ≤ A ∧
        ‖u.2-negativeJetTrunc s x*u.1‖ ≤ B*Real.exp ((289-389)*jetPhiLog*s^2/4+C*s) := by
  obtain ⟨S,B,C,hS,hB,hC,hlarge⟩ := reverse_circle_columns
  let K := ⌈8*S⌉₊+1
  let Small := Σ m : Mode, Σ r : Fin K, Fiber (m,r.val)
  let U (v : Small) := jetGateColumn plusOrderComplex false (point (v.1,v.2.1.val) v.2.2)
    (height v.1 v.2.1.val) (pick v.1 v.2.1.val)
  let E (v : Small) := (U v).2-negativeJetTrunc (radius (v.1,v.2.1.val))
    (point (v.1,v.2.1.val) v.2.2)*(U v).1
  let B₀ := ∑ v : Small, (‖(U v).1‖+‖(U v).2‖+‖E v‖)
  have hB₀ : 0 ≤ B₀ := sum_nonneg fun _ _ => by positivity
  let B₁ := B₀*Real.exp ((389-289)*jetPhiLog*S^2/4)
  have hκ := jetPhiLog_pos
  have hB₁ : 0 ≤ B₁ := by positivity
  let B' := max B B₁
  have hBB : B ≤ B' := le_max_left ..
  have hB₁B : B₁ ≤ B' := le_max_right ..
  refine ⟨B',C,hB.trans hBB,hC,?_⟩
  intro n i hi s x u A
  have hm := (mem_filter.mp hi).2
  have hs0 : 0 ≤ s := (radial_pos i).le
  by_cases hs : S ≤ s
  · have h := hlarge i.1.val.1 i.1.val.2 hm hs x (negative_coord_norm i hm)
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hBB (Real.exp_pos _).le),
      h.2.1.trans (mul_le_mul_of_nonneg_right hBB (Real.exp_pos _).le),
      h.2.2.trans (mul_le_mul_of_nonneg_right hBB (Real.exp_pos _).le)⟩
  · have hm8 : (i.1.val.1.slope:ℝ) ≤ 8 := by exact_mod_cast (slope_range i.1.val.1).2
    have hm0 : 0 < (i.1.val.1.slope:ℝ) := by exact_mod_cast (slope_range i.1.val.1).1
    have hr : (i.1.val.2:ℝ) ≤ 8*S := by
      have h := mul_le_mul (le_of_not_ge hs) hm8 hm0.le (by linarith : 0 ≤ S)
      change ((i.1.val.2:ℝ)/(i.1.val.1.slope:ℝ))*i.1.val.1.slope ≤ _ at h
      rw [div_mul_cancel₀ _ hm0.ne', mul_comm S] at h
      exact h
    let v : Small := ⟨i.1.val.1, ⟨i.1.val.2, Nat.lt_succ_of_le
      (by exact_mod_cast hr.trans (Nat.le_ceil (8*S)))⟩, i.2⟩
    have hsum : ‖(U v).1‖+‖(U v).2‖+‖E v‖ ≤ B₀ :=
      single_le_sum (f := fun w : Small => ‖(U w).1‖+‖(U w).2‖+‖E w‖)
        (fun w _ => by positivity) (mem_univ v)
    have h₁ : ‖u.1‖ ≤ B₀ := by
      change ‖(U v).1‖ ≤ _
      linarith only [hsum,norm_nonneg (U v).2,norm_nonneg (E v)]
    have h₂ : ‖u.2‖ ≤ B₀ := by
      change ‖(U v).2‖ ≤ _
      linarith only [hsum,norm_nonneg (U v).1,norm_nonneg (E v)]
    have he : ‖u.2-negativeJetTrunc s x*u.1‖ ≤ B₀ := by
      change ‖E v‖ ≤ _
      linarith only [hsum,norm_nonneg (U v).1,norm_nonneg (U v).2]
    have hbounds : B₀ ≤ A := by
      have hle : B₀ ≤ B₁ := le_mul_of_one_le_right hB₀ (Real.one_le_exp (by positivity))
      exact (hle.trans hB₁B).trans (le_mul_of_one_le_right (hB.trans hBB) (Real.one_le_exp (by positivity)))
    have hbe : B₀ ≤ B'*Real.exp ((289-389)*jetPhiLog*s^2/4+C*s) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right hB₁B (Real.exp_pos _).le)
      dsimp [B₁]
      rw [mul_assoc, ← Real.exp_add]
      apply le_mul_of_one_le_right hB₀
      apply Real.one_le_exp
      have hsSq := pow_le_pow_left₀ hs0 (le_of_not_ge hs) 2
      nlinarith only [mul_le_mul_of_nonneg_left hsSq hκ.le, mul_nonneg hC hs0]
    exact ⟨h₁.trans hbounds,h₂.trans hbounds,he.trans hbe⟩

end FibFrame.Gates
