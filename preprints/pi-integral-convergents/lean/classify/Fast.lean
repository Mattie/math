module

public import Reassessment

@[expose] public section

namespace PiIntegral

/-- The two coefficients at i and two factorial-scaled polynomial integrals. -/
structure Row where
  u : ℤ
  v : ℤ
  r : ℤ
  t : ℤ

def stepX (a : ℕ) : Row → Row
  | ⟨u,v,r,t⟩ => ⟨-v, u, (a+1:ℤ)*t, a.factorial - (a+1:ℤ)*r⟩

def stepB (a b : ℕ) : Row → Row
  | ⟨u,v,r,t⟩ => ⟨u+v, v-u, (a+b+1:ℤ)*(r-t),
      (a+b+1:ℤ)*(t+r) - (a.factorial:ℤ)*b.factorial⟩

def axis : ℕ → Row
  | 0 => ⟨1,0,0,0⟩
  | a+1 => stepX a (axis a)

def row (a : ℕ) : ℕ → Row
  | 0 => axis a
  | b+1 => stepB a b (row a b)

def fastNum (a b : ℕ) : ℕ :=
  let s := row a b
  (s.u * s.r - s.v * s.t).natAbs

noncomputable section
open PiFractions Polynomial Finset

def J (a b : ℕ) : ℝ := ∫ x in (0:ℝ)..1, kernel a b x

private theorem continuous_kernel (a b : ℕ) : Continuous (kernel a b) := by
  unfold kernel
  exact (show Continuous (fun x : ℝ => x^a * (1-x)^b) by fun_prop).div
    (show Continuous (fun x : ℝ => 1+x^2) by fun_prop) (fun x => by dsimp; positivity)

theorem J_B (a b : ℕ) : J a (b+1) = J a b - J (a+1) b := by
  unfold J
  rw [← intervalIntegral.integral_sub ((continuous_kernel a b).intervalIntegrable _ _)
    ((continuous_kernel (a+1) b).intervalIntegrable _ _)]
  congr 1
  funext x
  dsimp [kernel]
  rw [pow_succ, pow_succ]
  ring

theorem J_A (a b : ℕ) :
    ((a+b+1).factorial : ℝ) * (J a b + J (a+2) b) =
      (a.factorial : ℝ) * b.factorial := by
  have eq : J a b + J (a+2) b = ∫ x in (0:ℝ)..1, x^a * (1-x)^b := by
    unfold J
    rw [← intervalIntegral.integral_add ((continuous_kernel a b).intervalIntegrable _ _)
      ((continuous_kernel (a+2) b).intervalIntegrable _ _)]
    congr 1
    funext x
    dsimp [kernel]
    rw [pow_add]
    field_simp

  rw [eq, beta_unit, Nat.factorial_succ, ← Nat.add_choose_mul_factorial_mul_factorial a b]
  have hc : (↑((a+b).choose b) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : b ≤ a+b)).ne'
  push_cast
  field_simp

def Correct (a b : ℕ) (s : Row) : Prop :=
  (s.u : ℂ) + s.v * Complex.I = Complex.I^a * (1-Complex.I)^b ∧
  (s.r : ℝ) = ((a+b).factorial : ℝ) * (J a b - s.u * J 0 0 - s.v * J 1 0) ∧
  (s.t : ℝ) = ((a+b).factorial : ℝ) * (J (a+1) b + s.v * J 0 0 - s.u * J 1 0)

private theorem axis_correct (a : ℕ) : Correct a 0 (axis a) := by
  induction a with
  | zero => simp [axis, Correct]
  | succ a ih =>
    obtain ⟨hu, hr, ht⟩ := ih
    have h := J_A a 0
    simp only [Nat.add_zero, Nat.factorial_zero, Nat.cast_one, mul_one] at h hr ht
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at h
    rw [axis]
    generalize he : axis a = s at hu hr ht ⊢
    obtain ⟨u,v,r,t⟩ := s
    dsimp only at hu hr ht
    simp only [Correct, stepX, Nat.add_zero, Nat.factorial_succ, Int.cast_mul, Int.cast_add,
      Int.cast_one, Int.cast_natCast, Int.cast_neg, Int.cast_sub, Nat.cast_mul, Nat.cast_succ, hr, ht]
    refine ⟨?_, by ring, ?_⟩
    · rw [pow_succ Complex.I, mul_right_comm, ← hu]
      linear_combination -(↑v : ℂ) * Complex.I_sq
    · linear_combination -h

theorem row_correct (a b : ℕ) : Correct a b (row a b) := by
  induction b with
  | zero => exact axis_correct a
  | succ b ih =>
    obtain ⟨hu, hr, ht⟩ := ih
    have h := J_A a b
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.cast_add] at h
    rw [row]
    generalize he : row a b = s at hu hr ht ⊢
    obtain ⟨u,v,r,t⟩ := s
    dsimp only at hu hr ht
    simp only [Correct, stepB, ← Nat.add_assoc, Nat.factorial_succ,
      Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast, Int.cast_sub,
      Nat.cast_mul, Nat.cast_succ, Nat.cast_add, hr, ht, J_B]
    refine ⟨?_, by ring, ?_⟩
    · rw [pow_succ (1-Complex.I), ← mul_assoc, ← hu]
      linear_combination (↑v : ℂ) * Complex.I_sq
    · linear_combination h

end
end PiIntegral
