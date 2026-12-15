module

public import Padic
public import AnalyticOrder

@[expose] public section

/-!
# Ordinary coefficients and Mathlib's order of vanishing

This reconciles the divided-power coordinates with functions written as
sums of ordinary polynomials times exponentials.
-/

namespace Expo.PadicDisk

open Finset

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def function (U : Finset ℕ) (d : ℕ → ℕ) (x : ℕ → ℂ_[p]) (c : ℕ → ℕ → ℂ_[p])
    (z : ℂ_[p]) : ℂ_[p] :=
  ∑ i ∈ U, (∑ h ∈ range (d i), c h i * z ^ h) * NormedSpace.exp (x i * z)

def zeros (F : ℂ_[p] → ℂ_[p]) (m : ℕ) : Prop :=
  (∃ z, ‖z‖ < radius p ∧ F z ≠ 0) ∧
  ∃ (s : Finset ℂ_[p]) (l : ℂ_[p] → ℕ),
    (∀ z ∈ s, ‖z‖ < radius p ∧ (l z : ℕ∞) ≤ analyticOrderAt F z) ∧
    ∑ z ∈ s, l z = m

def ordinary (n : ℕ) (allowed : ℂ_[p] → Prop) : Set ℕ :=
  {m | ∃ (U : Finset ℕ) (d : ℕ → ℕ) (x : ℕ → ℂ_[p]) (c : ℕ → ℕ → ℂ_[p]),
    (∑ i ∈ U, d i) ≤ n ∧ (∀ i ∈ U, ‖x i‖ ≤ 1) ∧ (∀ i ∈ U, allowed (x i)) ∧
    zeros p (function p U d x c) m}

theorem translate (U : Finset ℕ) (d : ℕ → ℕ) (x : ℕ → ℂ_[p])
    (w : ℕ → ℕ → ℂ_[p]) (hx : ∀ i ∈ U, ‖x i‖ ≤ 1) (m : ℕ) :
    ((∃ j, Moments.hasseRow U d x w j ≠ 0) ∧
      m ∈ Strassmann.openCounts (Winner.series (Moments.hasseRow U d x w)) (radius p)) ↔
    zeros p (function p U d x (fun h i => w h i / (h.factorial : ℂ_[p]))) m := by
  obtain ⟨hr,hr1,hrad⟩ := radius_spec p
  have hp : p.Prime := Fact.out
  rw [AnalyticOrder.nonzero_iff hp hr hr1 hrad U d x w hx,
    AnalyticOrder.openCounts_eq hp hr hr1 hrad U d x w hx]
  have he : function p U d x (fun h i => w h i / (h.factorial : ℂ_[p])) =
      fun z : ℂ_[p] => ∑ i ∈ U, (∑ h ∈ range (d i),
        w h i * z ^ h / (h.factorial : ℂ_[p])) * NormedSpace.exp (x i * z) := by
    funext z
    simp only [function,div_mul_eq_mul_div]
  rw [he]
  simp only [Set.mem_ofPred_eq,zeros,forall_and,and_assoc]

theorem counts_eq (n : ℕ) (allowed : ℂ_[p] → Prop) :
    counts ℂ_[p] (radius p) n allowed = ordinary p n allowed := by
  ext m
  constructor
  · rintro ⟨U,d,x,w,hd,hx,h⟩
    have hu : ∀ i ∈ U, ‖x i‖ ≤ 1 := fun i hi => (hx i hi).1
    exact ⟨U,d,x,_,hd,hu,fun i hi => (hx i hi).2,(translate p U d x w hu m).mp h⟩
  · rintro ⟨U,d,x,c,hd,hu,ha,h⟩
    let w (j i : ℕ) := c j i * (j.factorial : ℂ_[p])
    refine ⟨U,d,x,w,hd,fun i hi => ⟨hu i hi,ha i hi⟩,(translate p U d x w hu m).mpr ?_⟩
    have eq : (fun h i => w h i / (h.factorial : ℂ_[p])) = c := by
      funext h i
      exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr h.factorial_ne_zero)
    rw [eq]
    exact h

theorem counts_split_two :
    IsGreatest (counts ℂ_[p] (radius p) 2 (split p)) 1 := by
  obtain ⟨hr,hr1,hrad⟩ := radius_spec p
  have hp : p.Prime := Fact.out
  constructor
  · let x : ℕ → ℂ_[p] := fun _ => 0
    let d : ℕ → ℕ := fun _ => 2
    let w : ℕ → ℕ → ℂ_[p] := fun h _ => if h = 1 then 1 else 0
    let U : Finset ℕ := {0}
    let A : ℕ → ℂ_[p] := Moments.hasseRow U d x w
    have e (i : ℕ) : A i = if i = 1 then 1 else 0 := by
      simp only [A,Moments.hasseRow,U,d,x,w,sum_singleton,Finset.sum_range_succ,
        Finset.sum_range_zero,smul_eq_mul]
      rcases i with _|(_|i)
      · simp
      · simp
      · simp
    have hw : Winner.Wins p (radius p) A 1 := by
      have hh : 0 < Winner.weight p (radius p) A 1 := by
        rw [Winner.weight,e,ite_eq_left rfl,norm_one,mul_one]
        exact pow_pos hr _
      have hz (i : ℕ) (hi : i ≠ 1) : Winner.weight p (radius p) A i = 0 := by
        rw [Winner.weight,e,ite_eq_right hi,norm_zero,mul_zero]
      refine ⟨by simp [e],fun i hi => by rw [hz i hi.ne]; exact hh,fun i => ?_⟩
      by_cases hi : i = 1
      · rw [hi]
      · exact le_trans (hz i hi).le hh.le
    exact ⟨U,d,x,w,by simp [U,d],fun i _ => ⟨by simp [x],⟨0,map_zero _⟩⟩,
      ⟨1,hw.1⟩,(hw.count hp hr hr1 hrad).1⟩
  · intro m hm
    simpa using Upper.unrestricted hp (by decide : 2 ≤ 2) hr hr1 hrad hm

end

end Expo.PadicDisk
