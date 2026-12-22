module

public import classify.prime.Upper
public import classify.prime.Tail
public import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

noncomputable section
namespace PiPrime
open Real Finset Chebyshev
open ArithmeticFunction hiding log

def W (x : ℝ) (f : ℕ → ℕ) := ∑ k ∈ Ioc 0 ⌊x⌋₊, Λ k * (f (⌊x⌋₊/k) : ℝ)

lemma W_add (x : ℝ) (f g : ℕ → ℕ) :
    W x (fun i => f i + g i) = W x f + W x g := by
  simp [W, mul_add, sum_add_distrib]

lemma W_smul (x : ℝ) (a : ℕ) (f : ℕ → ℕ) :
    W x (fun i => a * f i) = a * W x f := by
  unfold W
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by push_cast; ring

lemma W_const (x : ℝ) (a : ℕ) : W x (fun _ => a) = a * ψ x := by
  unfold W psi
  rw [mul_comm, sum_mul]

lemma W_step (x : ℝ) (d : ℕ) (hd : 0 < d) :
    W x (fun i => if d ≤ i then 1 else 0) = ψ (x/d) := by
  have eq : ψ (x/d) = ψ (↑(⌊x⌋₊/d) : ℝ) := by simp [psi, Nat.floor_div_natCast]
  rw [eq, psi_at _ _ (Nat.div_le_self ⌊x⌋₊ d)]
  refine sum_congr rfl fun k hk => ?_
  have hk0 := (mem_Ioc.mp hk).1
  have he : d ≤ ⌊x⌋₊/k ↔ k ≤ ⌊x⌋₊/d := by
    rw [Nat.le_div_iff_mul_le hk0, Nat.le_div_iff_mul_le hd, Nat.mul_comm]
  simp [he]

lemma W_div (x : ℝ) (d : ℕ) :
    W x (fun i => i / d) = T (x/d) := by
  have eq : T (x/d) = T (↑(⌊x⌋₊/d) : ℝ) := by simp [T, Nat.floor_div_natCast]
  rw [eq, T_at _ _ (Nat.div_le_self ⌊x⌋₊ d)]
  refine sum_congr rfl fun k _ => ?_
  dsimp only
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm k d]

lemma W_cons (x : ℝ) (r : Row) (p : Rows) :
    W x (Frow (r::p)) = (r.1:ℝ) * r.2.1 * T (x/r.1) + W x (Frow p) := by
  change W x (fun i => r.1 * r.2.1 * (i/r.1) + Frow p i) = _
  rw [W_add, W_smul, W_div, Nat.cast_mul]

lemma W_cuts (x : ℝ) (hx : 0 ≤ x) (c : Cuts) (hc : ∀ r ∈ c, 0 < r.1) :
    W x (Cstep c) ≤ 1.39 * cnum c * x := by
  induction c with
  | nil => simp [W, Cstep, cnum, dot]
  | cons r c ih =>
    change W x (fun i => r.1 * r.2 * (if r.1 ≤ i then 1 else 0) + Cstep c i) ≤
      1.39 * ((↑(r.2 + cnum c)):ℝ) * x
    have hr := hc r (by simp)
    rw [W_add, W_smul, W_step x r.1 hr, Nat.cast_mul, Nat.cast_add]
    have hu := mul_le_mul_of_nonneg_left (upper (show 0 ≤ x/r.1 by positivity))
      (show (0:ℝ) ≤ r.1 * (r.2:ℝ) by positivity)
    have e : (r.1:ℝ) * r.2 * (1.39 * (x/r.1)) = 1.39*r.2*x := by
      have : (r.1:ℝ) ≠ 0 := by positivity
      field_simp
    rw [e] at hu
    linarith [ih (fun r hr => hc r (by simp [hr]))]

lemma W_interval {x : ℝ} (hx : 0 ≤ x) :
    W x (Frow pRows) - W x (Frow nRows) ≤
      (scale:ℝ) * (ψ x - ψ (x/65)) + (1.39 * 25740787 + 973272855577 * 1.39 / 36000) * x := by
  have h : W x (fun i => Frow pRows i + scale * (if 65 ≤ i then 1 else 0)) ≤
      W x (fun i => Frow nRows i + scale + Cstep cuts i +
      height nRows * (if K ≤ i then 1 else 0)) := by
    refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
    exact Nat.cast_le.mpr (weight_bound _)
  rw [W_add, W_smul, W_step _ 65 (by decide), W_add, W_add, W_add,
    W_const, W_smul, W_step _ K (by decide), neg_sum] at h
  have hcuts := W_cuts x hx cuts c_ok
  rw [c_sum] at hcuts
  unfold K scale at *
  norm_num only [Nat.cast_ofNat] at *
  linarith [upper (show 0 ≤ x/36000 by positivity)]
