module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import DegreeNecessary
public import DegreeOrbit
public import DegreeWitness
public import Ordinary

@[expose] public section

/-! # Least extension degree for attaining the absolute maximum

Only the frequencies are constrained to the intermediate field. The coefficients
and zeros lie in the completed algebraic closure throughout.
-/

namespace Expo.PadicDisk

open Finset

private theorem monomial (p : ℕ) [Fact p.Prime] (m : ℕ) :
    m ∈ counts ℂ_[p] (radius p) (m+1) (fun y => y ∈ (⊥ : IntermediateField ℚ_[p] ℂ_[p])) := by
  obtain ⟨hr,hr1,hrad⟩ := radius_spec p
  let U : Finset ℕ := {0}
  let x : ℕ → ℂ_[p] := fun _ => 0
  let d : ℕ → ℕ := fun _ => m+1
  let w : ℕ → ℕ → ℂ_[p] := fun h _ => if h = m then 1 else 0
  let A : ℕ → ℂ_[p] := Moments.hasseRow U d x w
  have e (i : ℕ) : A i = if i = m then 1 else 0 := by
    simp only [A,Moments.hasseRow,U,d,x,w,sum_singleton,smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem m (by simp)]
    · rcases lt_trichotomy i m with h|h|h
      · simp [Nat.choose_eq_zero_of_lt h,h.ne]
      · simp [h]
      · simp [zero_pow (Nat.sub_pos_of_lt h).ne',h.ne']
    · intro j _ hj
      simp [hj]
  have hw : Winner.Wins p (radius p) A m := by
    have hh : 0 < Winner.weight p (radius p) A m := by
      rw [Winner.weight,e,ite_eq_left rfl,norm_one,mul_one]
      exact pow_pos hr _
    have hz (i : ℕ) (hi : i ≠ m) : Winner.weight p (radius p) A i = 0 := by
      rw [Winner.weight,e,ite_eq_right hi,norm_zero,mul_zero]
    refine ⟨by simp [e],fun i hi => by rw [hz i hi.ne]; exact hh,fun i => ?_⟩
    by_cases hi : i = m
    · rw [hi]
    · exact le_trans (hz i hi).le hh.le
  exact ⟨U,d,x,w,by simp [U,d],fun _ _ => ⟨by simp [x],zero_mem _⟩,
    ⟨m,hw.1⟩,(hw.count Fact.out hr hr1 hrad).1⟩

private theorem attain (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n) :
    ∃ (E : IntermediateField ℚ_[p] ℂ_[p]) (_ : FiniteDimensional ℚ_[p] E),
      Module.finrank ℚ_[p] E ≤ max 1 (n - (if p = 2 then 3 else 2)) ∧
      p ^ (n-2) ∈ counts ℂ_[p] (radius p) n (fun y => y ∈ E) := by
  let d := n - (if p = 2 then 3 else 2)
  by_cases hd : 1 ≤ d
  · obtain ⟨E,hE,a,hdeg,ha,horb⟩ := Degree.orbit p d hd
    refine ⟨E,hE,hdeg.trans (le_max_right _ _),?_⟩
    have hw := Degree.witness p d hd E a ha horb
    have h1 : d + (if p = 2 then 1 else 0) = n-2 := by
      unfold d at *
      split_ifs at * <;> omega
    have h2 : d + (if p = 2 then 3 else 2) = n := by
      unfold d at *
      split_ifs at * <;> omega
    rwa [h1,h2] at hw
  · refine ⟨⊥, inferInstance, ?_,?_⟩
    · simp
    · have hsmall : p ^ (n - 2) + 1 = n := by
        unfold d at hd
        split_ifs at hd with he
        · rcases show n = 2 ∨ n = 3 by omega with rfl | rfl <;> norm_num [he]
        · rw [show n = 2 by omega]
          simp
      simpa only [hsmall] using monomial p (p ^ (n - 2))

theorem minimum_degree (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n) :
    IsLeast
      {d : ℕ | ∃ (E : IntermediateField ℚ_[p] ℂ_[p]) (_ : FiniteDimensional ℚ_[p] E),
        Module.finrank ℚ_[p] E = d ∧
        ∃ (U : Finset ℕ) (b : ℕ → ℕ) (x : ℕ → ℂ_[p]) (c : ℕ → ℕ → ℂ_[p]),
          (∑ i ∈ U, b i) ≤ n ∧
          (∀ i ∈ U, ‖x i‖ ≤ 1) ∧
          (∀ i ∈ U, x i ∈ E) ∧
          (let F := fun z : ℂ_[p] =>
             ∑ i ∈ U, (∑ h ∈ Finset.range (b i), c h i * z ^ h) * NormedSpace.exp (x i * z)
           (∃ z : ℂ_[p], ‖z‖ < ((p : ℝ)⁻¹) ^ (((p - 1 : ℕ) : ℝ)⁻¹) ∧ F z ≠ 0) ∧
           ∃ (s : Finset ℂ_[p]) (l : ℂ_[p] → ℕ),
             (∀ z ∈ s, ‖z‖ < ((p : ℝ)⁻¹) ^ (((p - 1 : ℕ) : ℝ)⁻¹) ∧
               (l z : ℕ∞) ≤ analyticOrderAt F z) ∧
             (∑ z ∈ s, l z) = p ^ (n - 2))}
      (max 1 (n - (if p = 2 then 3 else 2))) := by
  constructor
  · obtain ⟨E,hE,hdeg,h⟩ := attain p hn
    refine ⟨E,hE,hdeg.antisymm (Degree.necessary E hn h),?_⟩
    rw [counts_eq] at h
    exact h
  · rintro d ⟨E,hE,rfl,h⟩
    apply Degree.necessary E hn
    rw [counts_eq]
    exact h

end Expo.PadicDisk
