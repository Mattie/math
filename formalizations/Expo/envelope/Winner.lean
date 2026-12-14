module

public import Ball
public import Recurrence
public import Factorial
public import BoundaryDominance

@[expose] public section

/-!
# The first largest term at the boundary

Uniformly bounding the positions of new strict records ensures that the
weighted sequence attains its largest value, even though the sequence need
not tend to zero. Legendre's formula and the open disk theorem identify its
first maximum with the geometric count.
-/

namespace Expo.Winner

open Polynomial Finset Ball Recurrence

noncomputable section

variable {p n m : ℕ} {ρ : ℝ}
  {K : Type*} [NontriviallyNormedField K]

def weight (p : ℕ) (ρ : ℝ) (A : ℕ → K) (j : ℕ) : ℝ :=
  ρ ^ (Nat.digits p j).sum * ‖A j‖

def Wins (p : ℕ) (ρ : ℝ) (A : ℕ → K) (m : ℕ) : Prop :=
  A m ≠ 0 ∧ (∀ j < m, weight p ρ A j < weight p ρ A m) ∧
    ∀ j, weight p ρ A j ≤ weight p ρ A m

def series (A : ℕ → K) (j : ℕ) : K := A j / (j.factorial : K)

theorem Wins.scale {A B : ℕ → K} {c : K} (h : Wins p ρ B m) (hc : c ≠ 0)
    (he : ∀ j, A j = c * B j) : Wins p ρ A m := by
  have e (j : ℕ) : weight p ρ A j = ‖c‖ * weight p ρ B j := by
    unfold weight
    rw [he, norm_mul]
    ring
  refine ⟨by rw [he]; exact mul_ne_zero hc h.1, ?_, ?_⟩
  · intro j hj
    rw [e, e]
    exact mul_lt_mul_of_pos_left (h.2.1 j hj) (norm_pos_iff.mpr hc)
  · intro j
    rw [e, e]
    exact mul_le_mul_of_nonneg_left (h.2.2 j) (norm_nonneg c)

theorem exists_first (f : ℕ → ℝ) (hne : ∃ i, 0 < f i)
    (h : ∀ i, 0 < f i → (∀ j < i, f j < f i) → i ≤ n) :
    ∃ m ≤ n, 0 < f m ∧ (∀ j < m, f j < f m) ∧ ∀ j, f j ≤ f m := by
  classical
  have initial (k : ℕ) : ∃ m ≤ k, (∀ j < m, f j < f m) ∧ ∀ j ≤ k, f j ≤ f m := by
    obtain ⟨i, hi, hi'⟩ := exists_max_image (range (k+1)) f ⟨0, mem_range.mpr (by omega)⟩
    let t := (range (k+1)).filter fun j => f j = f i
    have ht : t.Nonempty := ⟨i, mem_filter.mpr ⟨hi,rfl⟩⟩
    obtain ⟨hm, he⟩ := mem_filter.mp (t.min'_mem ht)
    have hmk := mem_range.mp hm
    refine ⟨t.min' ht, by omega, ?_, ?_⟩
    · intro j hj
      have hmem : j ∈ range (k+1) := mem_range.mpr (by omega)
      rw [he]
      exact (hi' j hmem).lt_of_ne fun eq =>
        hj.not_ge (t.min'_le _ (mem_filter.mpr ⟨hmem,eq⟩))
    · intro j hj
      rw [he]
      exact hi' j (mem_range.mpr (by omega))
  obtain ⟨m, hm, hfirst, hmax⟩ := initial n
  have pos_le (j : ℕ) (hj : 0 < f j) : f j ≤ f m := by
    obtain ⟨k, _, hfirst', hmax'⟩ := initial j
    exact (hmax' j le_rfl).trans (hmax k (h k (hj.trans_le (hmax' j le_rfl)) hfirst'))
  obtain ⟨j, hj⟩ := hne
  have hm0 := hj.trans_le (pos_le j hj)
  refine ⟨m,hm,hm0,hfirst,fun i => ?_⟩
  rcases le_or_gt (f i) 0 with hi | hi
  · exact hi.trans hm0.le
  · exact pos_le i hi

variable [IsUltrametricDist K]

theorem record {π : integers K} (hπ : ‖(π : K)‖ = ρ) (B : ℕ → integers K)
    (hne : B m ≠ 0) (h : ∀ j < m, weight p ρ (fun i => (B i : K)) j <
      weight p ρ (fun i => (B i : K)) m) :
    Endpoint.First p π (cut K zero_lt_one) (functional B) m := by
  refine ⟨by simpa, fun j hj => ?_⟩
  apply Ball.strict
  simp only [functional_pow, Subring.coe_mul, Subring.coe_pow, norm_mul, norm_pow, hπ]
  exact h j hj

theorem exists_winner [IsAlgClosed K] (hp : p.Prime) (hn : 2 ≤ n)
    (hr : 0 < ρ) (hr1 : ρ < 1) (hrad : ρ ^ (p - 1) = ‖(p : K)‖)
    (B : ℕ → integers K) (hne : ∃ j, B j ≠ 0)
    (roots : List (integers K)) (hlen : roots.length ≤ n)
    (hrec : Endpoint.Recurs (functional B) (roots.map (fun x => X - C x)).prod) :
    ∃ m ≤ p ^ (n - 2), Wins p ρ (fun i => (B i : K)) m := by
  obtain ⟨π,hπ,he⟩ := Ball.scale hp hr hr1 hrad
  have hneπ : π ≠ 0 := by
    intro h
    rw [h, Subring.coe_zero, norm_zero] at hπ
    exact hr.ne hπ
  let A : ℕ → K := fun i => B i
  have pos (j : ℕ) : 0 < weight p ρ A j ↔ B j ≠ 0 := by
    rw [weight, mul_pos_iff_of_pos_left (pow_pos hr _), norm_pos_iff]
    exact ⟨fun h e => h (congrArg Subtype.val e), fun h e => h (Subtype.ext e)⟩
  obtain ⟨j, hj⟩ := hne
  have hearly (m : ℕ) (hm : 0 < weight p ρ A m)
      (h : ∀ i < m, weight p ρ A i < weight p ρ A m) : m ≤ p ^ (n-2) :=
    Endpoint.bound hp hneπ (dvd_of_eq he) (cut_proper zero_lt_one le_rfl)
      roots hn hlen hrec (record hπ B ((pos m).mp hm) h)
  obtain ⟨m,hm,hpos,hfirst,hmax⟩ := exists_first _ ⟨j,(pos j).mpr hj⟩ hearly
  exact ⟨m,hm,fun e => (pos m).mp hpos (Subtype.ext e),hfirst,hmax⟩

theorem Wins.count [CharZero K] [CompleteSpace K] [IsAlgClosed K]
    {A : ℕ → K} (h : Wins p ρ A m) (hp : p.Prime) (hr : 0 < ρ)
    (hr1 : ρ < 1) (hrad : ρ ^ (p - 1) = ‖(p : K)‖) :
    IsGreatest (Strassmann.openCounts (series A) ρ) m := by
  apply BoundaryDominance.count hr
  · intro j
    rw [series, series, Factorial.norm_div hp hr hr1 hrad, Factorial.norm_div hp hr hr1 hrad]
    exact h.2.2 j
  · intro j hj
    rw [series, series, Factorial.norm_div hp hr hr1 hrad, Factorial.norm_div hp hr hr1 hrad]
    exact h.2.1 j hj
  · exact div_ne_zero h.1 (Nat.cast_ne_zero.mpr m.factorial_ne_zero)

end
end Expo.Winner
