module

public import IntervalLift
public import SignRule

@[expose] public section

/-! Kernel-checked low-prefix trees for the seven small gaps. The enumeration
and its column tests adapt `verify_small_d` in `cert_low_gap_powers.py`. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap
open Erdos406Runs.Witness Paired Paired.Balanced
open Erdos406Runs.FirstZeroLow (B)

private def choices (d k : ℕ) : List ℤ :=
  if k = 0 ∨ k = d then [1] else if k < d then [0] else [0,1]

private def difference (j : ℕ) (x Z : ℤ) : ℤ :=
  6*aa j*(x*Z)+(B j : ℤ)*x^3

private def columnPass (J k : ℕ) (s : ℤ × ℤ) : Bool :=
  let js := List.range (J+1)
  let digits := js.map fun j => sdigit (difference j s.1 s.2) k
  (js.all fun j => decide (bit (s.2+aa j*s.1^2) k ≤ 1)) &&
    ((digits.all fun r => decide (0 ≤ r)) || (digits.all fun r => decide (r ≤ 0)))

private def grow (d J : ℕ) : ℕ → List (ℤ × ℤ)
  | 0 => [(0,0)]
  | k+1 =>
    ((grow d J k).flatMap fun s => (choices d k).flatMap fun a =>
      [0,1].map fun b => (s.1+3^k*a,s.2+3^k*b)).filter (columnPass J k)

private def smallWidth (d : ℕ) : ℕ :=
  match d with
  | 1 | 2 => 6
  | 3 => 10
  | 4 => 13
  | 5 => 14
  | 6 => 16
  | _ => 18

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma small_tree_empty {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 7) :
    grow d (max 6 d) (smallWidth d) = [] := by
  interval_cases d <;> decide +kernel

private lemma width_le {d J : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 7) (hj : 6 ≤ J)
    (hdj : d ≤ J) : smallWidth d ≤ 2*J+4 := by
  interval_cases d <;> simp only [smallWidth] <;> omega

private lemma prefix_succ (x : ℤ) (k : ℕ) :
    x%3^(k+1) = x%3^k + 3^k*bit x k := by
  rw [bit, pow_succ, Int.emod_def x (3^k*3), Int.emod_def x (3^k),
    Int.emod_def (x/3^k) 3, Int.ediv_ediv_of_nonneg (pos3i k).le]
  ring

private lemma bit_nonneg (x : ℤ) (k : ℕ) : 0 ≤ bit x k := Int.emod_nonneg _ (by decide)

private lemma bit_mem {x : ℤ} {k : ℕ} (h : bit x k ≤ 1) : bit x k ∈ ([0,1] : List ℤ) := by
  have := bit_nonneg x k
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

private lemma xbit_mem {d k : ℕ} {x u : ℤ} (hd : 1 ≤ d) (hx : x = 1+3^d*u) (hu : u%3 = 1)
    (h : bit x k ≤ 1) : bit x k ∈ choices d k := by
  by_cases hz : k = 0
  · subst k
    rw [choices, ite_eq_left (Or.inl rfl), hx, low_bit 1 u (by omega : 0 < d)]
    decide
  by_cases he : k = d
  · subst k
    have hp : 1 < (3 : ℤ)^d := pow_lt_pow_right₀ (a := (3 : ℤ)) (by decide) (by omega : 0 < d)
    have hb := high_bit (n := d) (w := 1) (by decide) hp u 0
    rw [Nat.add_zero] at hb
    rw [choices, ite_eq_left (Or.inr rfl), hx, hb, bit, pow_zero, Int.ediv_one, hu]
    exact List.mem_singleton.mpr rfl
  by_cases hk : k < d
  · rw [choices, ite_eq_right (not_or_intro hz he), ite_eq_left hk, hx, low_bit 1 u hk, bit,
      Int.ediv_eq_zero_of_lt (by decide : (0 : ℤ) ≤ 1)
        (show (1 : ℤ) < 3^k from pow_lt_pow_right₀ (a := (3 : ℤ))
          (by decide) (by omega : 0 < k))]
    decide
  · rw [choices, ite_eq_right (not_or_intro hz he), ite_eq_right hk]
    exact bit_mem h

private lemma columnPass_prefix {J n k : ℕ} {x Z z : ℤ} (hk : k < n)
    (sq : ∀ j ≤ J, CleanTo n (Z+aa j*x^2))
    (rows : ∀ j ≤ J, CleanTo n (upperRow j x Z z)) :
    columnPass J k (x%3^(k+1),Z%3^(k+1)) = true := by
  have xm : x%3^(k+1) ≡ x [ZMOD (3 : ℤ)^(k+1)] := Int.emod_emod ..
  have Zm : Z%3^(k+1) ≡ Z [ZMOD (3 : ℤ)^(k+1)] := Int.emod_emod ..
  have cq (j : ℕ) : bit (Z%3^(k+1)+aa j*(x%3^(k+1))^2) k = bit (Z+aa j*x^2) k :=
    bit_eq (Zm.add ((xm.pow 2).mul_left (aa j))) (by omega)
  have cr (j : ℕ) : sdigit (difference j (x%3^(k+1)) (Z%3^(k+1))) k =
      sdigit (difference j x Z) k :=
    sdigit_equiv (((xm.mul Zm).mul_left (6*aa j)).add ((xm.pow 3).mul_left (B j : ℤ)))
      (by omega)
  have c0 : CleanTo n z := by
    simpa only [upperRow, show aa 0 = 0 by rfl, show (B 0 : ℤ) = 0 by rfl,
      zero_mul, mul_zero, add_zero] using rows 0 (Nat.zero_le J)
  have hdigit (j : ℕ) (hj : j ≤ J) :
      sdigit (difference j x Z) k = bit (upperRow j x Z z) k-bit z k := by
    have h := sdigit_sub ((tidy_clean ..).mpr c0) ((tidy_clean ..).mpr (rows j hj)) hk
    rwa [show upperRow j x Z z-z = difference j x Z by unfold upperRow difference; ring] at h
  simp only [columnPass, List.all_map, Function.comp_apply, Bool.and_eq_true, Bool.or_eq_true,
    List.all_eq_true, List.mem_range, decide_eq_true_eq, cq, cr]
  refine ⟨fun j hj => (sq j (by omega)).bit_le k hk, ?_⟩
  by_cases hz : bit z k = 0
  · left
    intro j hj
    rw [hdigit j (by omega), hz, sub_zero]
    exact bit_nonneg _ _
  · right
    intro j hj
    have h := (rows j (by omega)).bit_le k hk
    have := c0.bit_le k hk
    have := bit_nonneg z k
    rw [hdigit j (by omega)]
    omega

private lemma mem_grow {d J n : ℕ} {x Z u z : ℤ} (hd : 1 ≤ d)
    (hx : x = 1+3^d*u) (hu : u%3 = 1) (cx : CleanTo n x)
    (sq : ∀ j ≤ J, CleanTo n (Z+aa j*x^2))
    (rows : ∀ j ≤ J, CleanTo n (upperRow j x Z z))
    (m : ℕ) (hm : m ≤ n) : (x%3^m,Z%3^m) ∈ grow d J m := by
  have cZ : CleanTo n Z := by
    simpa only [show aa 0 = 0 by rfl, zero_mul, add_zero] using sq 0 (Nat.zero_le J)
  induction m with
  | zero => simp [grow]
  | succ k ih =>
    rw [grow, List.mem_filter]
    refine ⟨?_, columnPass_prefix (by omega) sq rows⟩
    apply List.mem_flatMap.mpr
    refine ⟨(x%3^k,Z%3^k), ih (by omega), ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨bit x k, xbit_mem hd hx hu (cx.bit_le k (by omega)), ?_⟩
    apply List.mem_map.mpr
    exact ⟨bit Z k, bit_mem (cZ.bit_le k (by omega)), by simp only [prefix_succ]⟩

/-- Gaps one through seven are excluded by the finite prefix certificate. -/
theorem small_forces {d J : ℕ} {x Z u z : ℤ}
    (hd : 1 ≤ d) (hd' : d ≤ 7) (hj : 6 ≤ J) (hdj : d ≤ J)
    (hx : x = 1+3^d*u) (hu : u%3 = 1) (cx : CleanTo (2*J+4) x)
    (sq : ∀ j ≤ J, CleanTo (2*J+4) (Z+aa j*x^2))
    (rows : ∀ j ≤ J, CleanTo (2*J+4) (upperRow j x Z z)) : False := by
  have hJ : max 6 d ≤ J := max_le hj hdj
  have h := mem_grow hd hx hu cx (J := max 6 d) (fun j h => sq j (h.trans hJ))
    (fun j h => rows j (h.trans hJ)) (smallWidth d) (width_le hd hd' hj hdj)
  rw [small_tree_empty hd hd'] at h
  exact List.not_mem_nil h

/-- It suffices to have as many digits as the actual tree consumes. -/
theorem small_local {d J n : ℕ} {x Z u z : ℤ}
    (hd : 1 ≤ d) (hd' : d ≤ 7) (hj : 6 ≤ J) (hdj : d ≤ J)
    (hn : min (2*d+5) (2*J+4) ≤ n)
    (hx : x = 1+3^d*u) (hu : u%3 = 1) (cx : CleanTo n x)
    (sq : ∀ j ≤ J, CleanTo n (Z+aa j*x^2))
    (rows : ∀ j ≤ J, CleanTo n (upperRow j x Z z)) : False := by
  have hJ : max 6 d ≤ J := max_le hj hdj
  have hw : smallWidth d ≤ n := by
    have h := width_le hd hd' hj hdj
    have k : smallWidth d ≤ 2*d+5 := by
      interval_cases d <;> simp only [smallWidth] <;> decide
    omega
  have h := mem_grow hd hx hu cx (J := max 6 d) (fun j h => sq j (h.trans hJ))
    (fun j h => rows j (h.trans hJ)) (smallWidth d) hw
  rw [small_tree_empty hd hd'] at h
  exact List.not_mem_nil h

#print axioms small_forces

end Erdos406Runs.Intervals.Long.Gap
