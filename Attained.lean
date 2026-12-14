module

public import LastPoly
public import Monomials
public import Witness

@[expose] public section

namespace Multiplicity
open PowerSeries
noncomputable section
variable {p n m k t a : ℕ} [hp : Fact p.Prime] {α : ℝ}

theorem rad_pos (p : ℕ) [hp : Fact p.Prime] (α : ℝ) : 0 < (p:ℝ)^α :=
  Real.rpow_pos_of_pos (by exact_mod_cast hp.out.pos) _

theorem baseline (p : ℕ) [Fact p.Prime] (α : ℝ) (hm : n ≤ m) :
    m-n ∈ attainable p (n+1) α m := by
  let E : Fin (n+1) → ℕ := Fin.cons m Fin.val
  have he : Function.Injective E := by
    apply Fin.cons_injective_of_injective _ Fin.val_injective
    rintro ⟨i,h⟩
    exact (i.isLt.trans_le hm).ne h
  let F := fun j => (X : PowerSeries (PadicComplex p)) ^ E j
  have hs : ∑ j, E j = m - n + tri (n+1) := by
    rw [tri_succ, Fin.sum_univ_succ]
    simp only [E, Fin.cons_succ, Fin.cons_zero, tri]
    omega
  have hr := rad_pos p α
  apply mem_attainable F (fun i => conv_pow _ hr _)
  · apply Last.unshift (k := tri (n+1)) hr
    unfold F
    rw [wr_monomials, hs]
    exact last_pow_C hr (vand_ne _ he) _
  · exact last_pow _ m

theorem minimum_exists (p : ℕ) [Fact p.Prime] (α : ℝ) (hm : n ≤ m) :
    ∃ k, IsLeast (attainable p (n+1) α m) k ∧ 0 ≤ saving (n+1) m k := by
  classical
  have h := baseline p α hm
  have hn : ∃ k, k ∈ attainable p (n+1) α m := ⟨_,h⟩
  refine ⟨Nat.find hn, ⟨Nat.find_spec hn, fun _ h' => Nat.find_min' hn h'⟩, ?_⟩
  have he : (Nat.find hn:ℝ) ≤ (m:ℝ)-n := by
    rw [← Nat.cast_sub hm]
    exact_mod_cast Nat.find_min' hn h
  simp only [saving, Nat.cast_add, Nat.cast_one]
  linarith

def low (K : Type*) [Field K] (e : Fin n → ℕ) (i : Fin n) : PowerSeries K := X^(e i)

theorem head_mono (K : Type*) [Field K] (e : Fin n → ℕ) (a : ℕ) :
    (Fin.cons (X^a) (low K e) : Fin (n+1) → PowerSeries K) =
      fun i => X ^ (Fin.cons (α := fun _ => ℕ) a e i) := by
  funext i
  cases i using Fin.cases <;> simp [low]

/-- The two-term witness in Section 2. The strict inequality is needed
because the count includes every zero on the boundary. -/
theorem two_attained (e : Fin n → ℕ) (ha : a < t)
    (hs : a + (∑ i, e i) = k + tri (n+1))
    (hd : ‖vand (PadicComplex p) (Fin.cons t e)‖ * ((p:ℝ)^α)^t <
      ‖vand (PadicComplex p) (Fin.cons a e)‖ * ((p:ℝ)^α)^a) :
    k ∈ attainable p (n+1) α t := by
  have hr := rad_pos p α
  apply mem_attainable (Fin.cons (X^a + X^t) (low (PadicComplex p) e))
  · intro i
    cases i using Fin.cases with
    | zero => exact (conv_pow _ hr a).add (conv_pow _ hr t) hr
    | succ i => exact conv_pow _ hr (e i)
  · apply Last.unshift (k := tri (n+1)) hr
    rw [wr_split, head_mono, head_mono, mul_add, wr_monomials, wr_monomials]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← hs]
    apply last_two hr (Nat.add_lt_add_right ha _)
    rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hd (pow_pos hr _)
  · exact binomial_last _ ha

#print axioms minimum_exists
#print axioms two_attained
end
end Multiplicity
