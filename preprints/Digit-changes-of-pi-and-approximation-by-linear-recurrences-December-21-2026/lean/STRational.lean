import STPoint
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A rational equation for each proper subspace, with the small block indexed inside
the large one. The extension by zero is independent of all approximation data. -/

noncomputable section

namespace BinaryRank.Shift

open Finset

variable {A B D : Type}

/-- Coordinates of a nonzero functional vanishing on a proper subspace. -/
theorem annihilator [Fintype D] (W : Submodule ℚ (D → ℚ)) (hW : W ≠ ⊤) :
    ∃ c : D → ℚ, c ≠ 0 ∧ ∀ y ∈ W, ∑ j, c j * y j = 0 := by
  classical
  obtain ⟨φ, hφ, hφW⟩ := W.exists_le_ker_of_lt_top hW.lt_top
  let c (j : D) := φ (Pi.single j 1)
  have he (y : D → ℚ) : ∑ j, c j * y j = φ y := by
    calc
      _ = ∑ j, φ (Pi.single j (y j)) := by
        apply Finset.sum_congr rfl
        intro j _
        have h : Pi.single j (y j) = y j • (Pi.single j 1 : D → ℚ) := by
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        rw [h, map_smul, smul_eq_mul, mul_comm]
      _ = _ := by rw [← map_sum, Finset.univ_sum_single]
  refine ⟨c, ?_, fun y hy => ?_⟩
  · intro h
    apply hφ
    apply LinearMap.ext
    intro y
    rw [← he, h]
    simp
  · rw [he]
    exact hφW hy

variable [Fintype A]

/-- Fold the small block into its coordinates in the large one. -/
def pair [DecidableEq B] (f : A → B) (c : B ⊕ A → ℚ) : (B → ℚ) × (B → ℚ) :=
  (fun j => c (.inl j), fun j => ∑ i, if f i = j then c (.inr i) else 0)

theorem pair_ne_zero [DecidableEq B] {f : A → B} (hf : Function.Injective f)
    {c : B ⊕ A → ℚ} (hc : c ≠ 0) : pair f c ≠ 0 := by
  classical
  intro h
  apply hc
  funext d
  cases d with
  | inl j => exact congrFun (congrArg Prod.fst h) j
  | inr i =>
    have h' := congrFun (congrArg Prod.snd h) (f i)
    simpa [pair, hf.eq_iff] using h'


theorem pair_equation [Fintype B] [DecidableEq B] (f : A → B) (q : ℕ) (p : ℤ) (n : ℕ)
    (u : B → ℕ) (c : B ⊕ A → ℚ)
    (hc : ∑ d, c d * (point f q p n u d : ℚ) = 0) :
    ∑ j, (2:ℝ)^(u j) *
      (((pair f c).1 j : ℝ) * ((q:ℝ) * 2^n) + ((pair f c).2 j : ℝ) * (p:ℝ)) = 0 := by
  have he := congrArg (fun a : ℚ => (a : ℝ)) hc
  rw [Fintype.sum_sum_type] at he
  simp only [point, Sum.elim_inl, Sum.elim_inr] at he
  push_cast at he
  simp only [pair, Rat.cast_sum, mul_add, sum_add_distrib]
  refine Eq.trans ?_ he
  congr 1
  · apply sum_congr rfl
    intro j _
    ring
  · simp_rw [sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    simp [apply_ite, ite_mul]
    ring

end BinaryRank.Shift
