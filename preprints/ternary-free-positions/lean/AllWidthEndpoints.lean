module

public import BalancedColumns

@[expose] public section

/-! A signed list of endpoints specifies a ternary word when its prefix sums
are all zero or one. This applies even when endpoints coincide. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Endpoints
open Erdos406Runs.Witness Paired.Balanced

abbrev End := ℕ × ℤ

def value (ends : List End) (f : ℕ → ℤ) : ℤ :=
  (ends.map fun e => e.2 * f e.1).sum

def total (ends : List End) : ℤ := value ends (fun _ => 1)

def powerSum (ends : List End) : ℤ := value ends (fun i => 3^i)

def column (ends : List End) (t : ℕ) : ℤ :=
  value ends (fun i => if i ≤ t then 1 else 0)

def shift (j : ℕ) (ends : List End) : List End :=
  ends.map fun e => (j + e.1, e.2)

lemma value_append (xs ys : List End) (f : ℕ → ℤ) :
    value (xs++ys) f = value xs f + value ys f := by simp [value]

lemma column_append (xs ys : List End) (t : ℕ) :
    column (xs++ys) t = column xs t + column ys t :=
  value_append ..

lemma total_append (xs ys : List End) :
    total (xs++ys) = total xs + total ys :=
  value_append ..

lemma powerSum_append (xs ys : List End) :
    powerSum (xs++ys) = powerSum xs + powerSum ys :=
  value_append ..

lemma powerSum_shift (j : ℕ) (xs : List End) :
    powerSum (shift j xs) = 3^j * powerSum xs := by
  induction xs with
  | nil => simp [powerSum, value, shift]
  | cons a xs ih =>
    obtain ⟨i, s⟩ := a
    change s*3^(j+i) + powerSum (shift j xs) = 3^j*(s*3^i+powerSum xs)
    rw [ih, pow_add]
    ring

/-- For an ordered list, only an initial segment contributes at a column. -/
def scan (t : ℕ) : List End → ℤ
  | [] => 0
  | e::es => if e.1 ≤ t then e.2 + scan t es else 0

lemma scan_eq_column (t : ℕ) (xs : List End)
    (h : xs.Pairwise (fun a b => a.1 ≤ b.1)) : scan t xs = column xs t := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨he, hs⟩ := List.pairwise_cons.mp h
    change (if e.1 ≤ t then e.2+scan t es else 0) =
      e.2*(if e.1 ≤ t then 1 else 0)+column es t
    by_cases ht : e.1 ≤ t
    · simp [ht, ih hs]
    · suffices column es t = 0 by simp [ht, this]
      have hz : ∀ a ∈ es, a.2*(if a.1 ≤ t then (1:ℤ) else 0) = 0 := by
        intro a ha
        have ht' : ¬ a.1 ≤ t := by have := he a ha; omega
        simp [ht']
      have he : es.map (fun a => a.2*(if a.1 ≤ t then (1:ℤ) else 0)) =
          es.map (fun _ => (0:ℤ)) := List.map_congr_left hz
      unfold column value
      rw [he]
      simp

private lemma pack_add (m : ℕ) (f g : ℕ → ℤ) :
    pack m (fun t => f t + g t) = pack m f + pack m g := by
  induction m generalizing f g with
  | zero => simp [pack]
  | succ m ih =>
    rw [pack, pack, pack, ih (fun t => f (t+1)) (fun t => g (t+1))]
    ring

private lemma pack_step (s : ℤ) {m i : ℕ} (hi : i ≤ m) :
    2*pack m (fun t => s * (if i ≤ t then 1 else 0)) = s*(3^m-3^i) := by
  induction m generalizing i with
  | zero =>
    have he : i = 0 := by omega
    subst i
    simp [pack]
  | succ m ih =>
    cases i with
    | zero =>
      have h := ih (i := 0) (Nat.zero_le m)
      simp only [Nat.zero_le, ite_true, mul_one, pow_zero] at h ⊢
      rw [pack, pow_succ]
      linear_combination 3*h
    | succ i =>
      simp only [pack, ite_eq_right (show ¬ i+1 ≤ 0 by omega), mul_zero, zero_add,
        Nat.succ_le_succ_iff, pow_succ]
      linear_combination 3 * ih (Nat.le_of_succ_le_succ hi)

private lemma pack_columns (xs : List End) (m : ℕ) (hm : ∀ e ∈ xs, e.1 ≤ m) :
    2*pack m (column xs) = 3^m * total xs - powerSum xs := by
  induction xs with
  | nil =>
    change 2*pack m (fun _ => 0) = 3^m*0-0
    have h : pack m (fun _ => 0) = 0 := by
      induction m with
      | zero => rfl
      | succ m ih => simp [pack, ih]
    simp [h]
  | cons e xs ih =>
    have h₁ := pack_step e.2 (hm e (by simp))
    have h₂ := ih (fun a ha => hm a (by simp [ha]))
    change 2 * pack m (fun t => e.2*(if e.1 ≤ t then 1 else 0) + column xs t) =
      3^m*(e.2*1+total xs) - (e.2*3^e.1+powerSum xs)
    rw [pack_add]
    linear_combination h₁ + h₂

private lemma word_pack {n : ℕ} {f : ℕ → ℤ}
    (h : ∀ i < n, 0 ≤ f i ∧ f i ≤ 1) : Word n (pack n f) := by
  induction n generalizing f with
  | zero => exact Word.zero _
  | succ n ih =>
    have h₀ := h 0 (by omega)
    have hrest := ih (f := fun i => f (i+1)) (fun i hi => h _ (by omega))
    simpa only [pack, Nat.add_comm 1 n, pow_one] using (single h₀.1 h₀.2).join hrest

private def maxExp : List End → ℕ
  | [] => 0
  | e::es => max e.1 (maxExp es)

private lemma le_maxExp {xs : List End} {e : End} (h : e ∈ xs) : e.1 ≤ maxExp xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with (rfl | he)
    · exact le_max_left ..
    · exact (ih he).trans (le_max_right ..)

theorem clean_of_endpoints {xs : List End} {z : ℤ} (hs : total xs = 0)
    (hrow : 2*z = -powerSum xs) (hcol : ∀ t, 0 ≤ column xs t ∧ column xs t ≤ 1)
    (n : ℕ) : CleanTo n z := by
  let m := maxExp xs
  have h := pack_columns xs m (fun _ => le_maxExp)
  rw [hs, mul_zero, zero_sub] at h
  have e : z = pack m (column xs) := by omega
  rw [e]
  exact of_word (word_pack (fun i _ => hcol i)) n

theorem double_value_aa (xs : List End) :
    2*value xs aa = powerSum xs - total xs := by
  induction xs with
  | nil => simp [powerSum, total, value]
  | cons e xs ih =>
    change 2*(e.2*aa e.1+value xs aa) =
      (e.2*3^e.1+powerSum xs)-(e.2*1+total xs)
    linear_combination e.2 * two e.1 + ih

lemma total_shift (j : ℕ) (xs : List End) : total (shift j xs) = total xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change a.2*1+total (shift j xs) = a.2*1+total xs
    rw [ih]

theorem clean_row_of_groups {fixed quadratic linear : List End}
    (ht : total (fixed++quadratic++linear) = 0) {j n : ℕ}
    (hcol : ∀ t, 0 ≤ column (fixed++shift (2*j) quadratic++shift j linear) t ∧
      column (fixed++shift (2*j) quadratic++shift j linear) t ≤ 1) :
    let P := -powerSum quadratic
    let H := -powerSum linear
    let w := -value (fixed++quadratic++linear) aa
    CleanTo n (Pattern w (4*P+H) (8*P) j) := by
  intro P H w
  have h2w := double_value_aa (fixed++quadratic++linear)
  rw [ht, sub_zero] at h2w
  have hmass : total (fixed++shift (2*j) quadratic++shift j linear) = 0 := by
    simpa only [total_append, total_shift] using ht
  apply clean_of_endpoints hmass _ hcol
  have expand :
      2*Pattern w (4*P+H) (8*P) j = 2*w + (3^j-1)*H + (3^(2*j)-1)*P := by
    rw [Pattern, mul_comm 2 j, pow_mul, ← two j]
    linear_combination 4*P * four j
  rw [expand, powerSum_append, powerSum_append, powerSum_shift, powerSum_shift]
  dsimp [w, P, H]
  rw [powerSum_append, powerSum_append] at h2w
  linear_combination -h2w

end Erdos406Runs.Intervals.Long.Endpoints
