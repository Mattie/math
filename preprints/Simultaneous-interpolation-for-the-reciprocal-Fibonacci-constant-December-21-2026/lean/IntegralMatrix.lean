module

public import FiniteValues
public import TailClearing

@[expose] public section

/- A common clearing factor does not change the finite projection except
for scaling the input row. This keeps the index proof integral throughout. -/
set_option autoImplicit false
noncomputable section
open Thin Polynomial Function FibonacciPrimary FibonacciSpacing Matrix
namespace FibFrame.Gates
open Packed
variable {k n J : ℕ} {u v : ℤ}

theorem matrix_lift {ι κ : Type} [Fintype κ] (B : Matrix ι κ GoldenField)
    (c : ℕ) (h : ∀ (x : κ → O) (i : ι), ∃ z : O,
      goldenOrderIncl z = (c:GoldenField) * B.mulVec (goldenOrderIncl ∘ x) i) :
    ∃ A : Matrix ι κ O, A.map goldenOrderIncl = (c:GoldenField) • B := by
  classical
  have hv (i : ι) (j : κ) : ∃ z : O, goldenOrderIncl z = (c:GoldenField) * B i j := by
    have h₀ : goldenOrderIncl ∘ (Pi.single j (1:O)) = Pi.single j 1 := by
      funext t
      by_cases ht : t = j
      · subst t; simp
      · simp [Pi.single_eq_of_ne ht]
    simpa only [h₀,Matrix.mulVec_single_one,Matrix.col_apply] using h (Pi.single j 1) i
  choose A hA using hv
  exact ⟨Matrix.of A,Matrix.ext fun i j => hA i j⟩

theorem integral_matrix {D : ℕ} (hm : clearsSeries minusJet D) (hp : clearsSeries plusJet D)
    (n J : ℕ) (u v : ℤ) (k : ℕ) :
    ∃ A : Matrix (Target n J) (Source k) O,
      A.map goldenOrderIncl = ((D^J:ℕ):GoldenField) • fieldMatrix n J u v k := by
  apply matrix_lift
  rintro x (i|i)
  · rw [scale_value,finite_field_value]
    exact ⟨_,rfl⟩
  · rw [Nat.cast_pow]
    exact clear_both hm hp u v x i

theorem finite_row {A : Matrix (Target n J) (Source k) O} {c : ℕ}
    (h : A.map goldenOrderIncl = (c:GoldenField) • fieldMatrix n J u v k)
    (x : Source k → O) (i : FiniteCoord n) :
    A.mulVec x (.inl i) = finiteValue u v (input ((c:O) • x)) i := by
  apply incl_injective
  rw [RingHom.map_mulVec,h,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,
    scale_value,finite_field_value]

end FibFrame.Gates
