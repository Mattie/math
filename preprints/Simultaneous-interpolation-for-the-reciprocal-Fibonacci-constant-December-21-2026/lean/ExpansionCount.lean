module

public import SharedRows

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass Finset
open scoped goldenRatio
namespace FibFrame.Gates
open Packed
open FibonacciSpacing FibonacciPrimary
variable {n J N k : ℕ}

open Matrix

theorem norm_sum_const {α : Type} (s : Finset α) (F : α → ℂ) {B : ℝ}
    (h : ∀ i ∈ s, ‖F i‖ ≤ B) : ‖∑ i ∈ s, F i‖ ≤ (s.card:ℝ) * B := by
  simpa only [sum_const,nsmul_eq_mul] using
    ((norm_sum_le s F).trans (sum_le_sum (g:=fun _ => B) h))

theorem norm_det_bound {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ)
    {B : ℝ} (h : ∀ σ : Equiv.Perm α, (∏ i, ‖A i (σ i)‖) ≤ B) :
    ‖A.det‖ ≤ (Nat.factorial (Fintype.card α):ℝ) * B := by
  rw [← det_transpose,det_apply',← Fintype.card_perm,← card_univ]
  refine norm_sum_const _ _ (fun σ _ => ?_)
  rw [norm_mul,norm_prod]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he <;>
    simpa [he] using h σ

theorem option_count (hn : 100 ≤ n) (i : Row n) :
    (options n i).card ≤ 121*n := by
  have hj := jetLength_le n
  rcases i with (i|i)|t
  · rw [options,card_product,card_singleton,card_range,one_mul,gateCap]
    split
    · omega
    · rename_i hi
      have h := negCap_linear_bound hn i
        (mem_filter.mpr ⟨mem_univ _,Bool.eq_false_iff.mpr hi⟩)
      omega
  · rw [options,card_product,card_univ,Fintype.card_bool,card_range]
    omega
  · rw [options,card_singleton]
    omega

theorem expansion_count (hn : 100 ≤ n) (hc : Fintype.card (Row n) ≤ n) :
    ((Fintype.piFinset (options n)).card:ℝ) * (Nat.factorial (Fintype.card (Row n)):ℝ) ≤
      Real.exp (122*(n:ℝ)^2) := by
  have hr : (Fintype.card (Row n):ℝ) ≤ n := by exact_mod_cast hc
  have he (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Fintype.card_piFinset,Nat.cast_prod,
    show (122:ℝ)*(n:ℝ)^2 = 121*n*n+n*n by ring,Real.exp_add]
  refine mul_le_mul ?_ ?_ (Nat.cast_nonneg _) (Real.exp_pos _).le
  · apply le_trans (b:=∏ _i : Row n, Real.exp (121*(n:ℝ)))
    · exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ =>
        le_trans (by exact_mod_cast option_count hn i) (he _)
    · rw [prod_const,card_univ,← Real.exp_natCast_mul,Real.exp_le_exp]
      nlinarith
  · apply le_trans (b:=Real.exp (n:ℝ)^Fintype.card (Row n))
    · apply le_trans (b:=(Fintype.card (Row n):ℝ)^Fintype.card (Row n))
      · exact_mod_cast Nat.factorial_le_pow (Fintype.card (Row n))
      · exact pow_le_pow_left₀ (by positivity) (hr.trans (he _)) _
    · rw [← Real.exp_natCast_mul,Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_right hr (by positivity)

theorem expansion_bound {u v : ℤ} {e : Expansion n} (hr : Realizes u v e)
    (p : Pick n) (hn : 100 ≤ n) (hc : Fintype.card (Row n) ≤ n)
    (B : ℝ) (h : ∀ t ∈ Fintype.piFinset (options n), Valid (assigned t) →
      ∀ σ : Equiv.Perm (Row n), (∏ i, ‖pieceEntry e i (t i) (p (σ i))‖) ≤ Real.exp B) :
    ‖baseDet n u v p‖ ≤ Real.exp (122*(n:ℝ)^2+B) := by
  rw [expanded_det hr,Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (expansion_count hn hc) (Real.exp_pos _).le)
  rw [mul_assoc]
  apply norm_sum_const
  intro t ht
  by_cases hd : (choiceMatrix e p t).det = 0
  · rw [hd,norm_zero];positivity
  · exact norm_det_bound (choiceMatrix e p t) (h t ht (valid_of_nonzero ht hd))

end FibFrame.Gates
