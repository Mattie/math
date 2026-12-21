module

public import RadiusCore

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Packed Polynomial Finset FibonacciMass
open FibonacciSpacing.Numeric

theorem prefix_full_blocks (m : Mode) (B k : ℕ) :
    prefixMoment m (12*B) k =
      ∑ b ∈ range B, ∑ t ∈ range 12,
        (rowWeight m (t+1):ℝ)*((12*b+t+1:ℕ):ℝ)^k := by
  induction B with
  | zero => simp [prefixMoment]
  | succ B ih =>
    rw [sum_range_succ]
    unfold prefixMoment at *
    rw [show 12*(B+1)=12*B+12 by omega,sum_range_add,ih]
    congr 1
    exact sum_congr rfl fun t _ => by
      rw [show 12*B+t+1=12*B+(t+1) by omega,rowWeight_block]

theorem prefix_full_block_lower (m : Mode) (B k : ℕ) :
    (periodWeight m:ℝ)*(∑ b ∈ range B, ((12*b:ℕ):ℝ)^k) ≤ prefixMoment m (12*B) k := by
  rw [mul_sum,prefix_full_blocks]
  apply sum_le_sum
  intro b hb
  rw [periodWeight,Nat.cast_sum,sum_mul]
  apply sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast (show 12*b ≤ 12*b+i+1 by omega)) _) (Nat.cast_nonneg _)

theorem prefix_full_block_upper (m : Mode) (B k : ℕ) :
    prefixMoment m (12*B) k ≤ (periodWeight m:ℝ)*(∑ b ∈ range B, ((12*(b+1):ℕ):ℝ)^k) := by
  rw [mul_sum,prefix_full_blocks]
  apply sum_le_sum
  intro b hb
  rw [periodWeight,Nat.cast_sum,sum_mul]
  apply sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast (show 12*b+i+1 ≤ 12*(b+1) by have := mem_range.mp hi; omega)) _) (Nat.cast_nonneg _)

theorem prefix_bounds (m : Mode) (R k : ℕ) :
    (periodWeight m:ℝ)*(∑ b ∈ range (R/12), ((12*b:ℕ):ℝ)^k) ≤ prefixMoment m R k ∧
      prefixMoment m R k ≤ (periodWeight m:ℝ)*(∑ b ∈ range (R/12+1), ((12*(b+1):ℕ):ℝ)^k) := by
  constructor
  · exact (prefix_full_block_lower m _ _).trans (prefixMoment_mono m k (by omega))
  · exact (prefixMoment_mono m k (by omega)).trans (prefix_full_block_upper m _ _)

theorem prefix_count_error (m : Mode) (R : ℕ) :
    |prefixMoment m R 0-(periodWeight m:ℝ)*(R:ℝ)/12| ≤ periodWeight m := by
  obtain ⟨hlo,hhi⟩ := prefix_bounds m R 0
  simp only [pow_zero,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ] at hlo hhi
  have h₁ : 12*((R/12:ℕ):ℝ) ≤ R := by exact_mod_cast (show 12*(R/12) ≤ R by omega)
  have h₂ : (R:ℝ) ≤ 12*(((R/12:ℕ):ℝ)+1) := by
    exact_mod_cast (show R ≤ 12*(R/12+1) by omega)
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) (periodWeight m)),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) (periodWeight m))]

theorem periodWeight_neg (m : Mode) :
    m.positive = false → periodWeight m + modeDensity m ≤ 60 := by
  cases m <;> decide +kernel

theorem neg_weight_bound :
    (∑ m : Mode, if m.positive = false then (periodWeight m:ℝ)+modeDensity m else 0) ≤ 100 := by
  have h : (∑ m : Mode, if m.positive = false then periodWeight m+modeDensity m else 0) ≤ 100 := by
    decide +kernel
  exact_mod_cast h

theorem neg_density_sum : (∑ m : Mode, if m.positive = false then modeDensity m else 0) = 30 := by
  decide +kernel

end FibFrame.Gates
