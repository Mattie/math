module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

/-!
# Digit blocks and their capacity

Each unit in digit position `a` contributes a block of degree `p ^ a` that
can accommodate `a + 1` linear factors. The order of the list of factors
is preserved, so coincident roots count with their full multiplicities.
-/

namespace Expo.Capacity

/-- Expand little-endian digits starting at position `k`. -/
def expand (k : ℕ) : List ℕ → List ℕ
  | [] => []
  | d :: ds => List.replicate d k ++ expand (k + 1) ds

/-- List one exponent for each unit in the base-`p` digits of `m`. -/
def blocks (p m : ℕ) : List ℕ := expand 0 (Nat.digits p m)

/-- The number of linear factors that can be assigned to these blocks. -/
def weight (bs : List ℕ) : ℕ := (bs.map (fun a => a + 1)).sum

@[simp] theorem weight_nil : weight [] = 0 := rfl

@[simp] theorem weight_cons (a : ℕ) (bs : List ℕ) :
    weight (a :: bs) = a + 1 + weight bs := by
  simp [weight]

theorem length_expand (k : ℕ) (ds : List ℕ) : (expand k ds).length = ds.sum := by
  induction ds generalizing k with
  | nil => rfl
  | cons d ds ih => simp [expand, ih]

theorem length_blocks (p m : ℕ) : (blocks p m).length = (Nat.digits p m).sum :=
  length_expand 0 _

theorem weight_expand (k : ℕ) (ds : List ℕ) :
    weight (expand k ds) = (ds.mapIdx fun a d => (a + k + 1) * d).sum := by
  induction ds generalizing k with
  | nil => rfl
  | cons d ds ih =>
    rw [expand, weight, List.map_append, List.sum_append, List.map_replicate, List.sum_const_nat,
      ← weight, ih, List.mapIdx_cons, List.sum_cons, Nat.zero_add, Nat.mul_comm d]
    simp only [Nat.add_right_comm _ 1 k, ← Nat.add_assoc]

/-- The capacity expressed directly as a weighted sum of the base-`p` digits. -/
theorem weight_blocks (p m : ℕ) :
    weight (blocks p m) = ((Nat.digits p m).mapIdx fun a d => (a + 1) * d).sum := by
  simpa only [blocks, Nat.add_zero] using weight_expand 0 (Nat.digits p m)

theorem sum_expand (p k : ℕ) (ds : List ℕ) :
    ((expand k ds).map (fun a => p ^ a)).sum = p ^ k * Nat.ofDigits p ds := by
  induction ds generalizing k with
  | nil => simp [expand]
  | cons d ds ih =>
    rw [expand, List.map_append, List.sum_append, List.map_replicate, List.sum_const_nat,
      ih, Nat.ofDigits_cons, Nat.mul_add, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm d]

theorem sum_blocks {p : ℕ} (_hp : 2 ≤ p) (m : ℕ) :
    ((blocks p m).map (fun a => p ^ a)).sum = m := by
  rw [blocks, sum_expand, Nat.ofDigits_digits, Nat.pow_zero, Nat.one_mul]

/-- A pure power uses one block, so the capacity bound is sharp for digit lists. -/
theorem blocks_pow {p : ℕ} (hp : 2 ≤ p) (a : ℕ) : blocks p (p ^ a) = [a] := by
  have aux (k : ℕ) : expand k (Nat.digits p (p ^ a)) = [k + a] := by
    induction a generalizing k with
    | zero => rw [Nat.pow_zero, Nat.digits_of_lt p 1 Nat.one_ne_zero hp]; rfl
    | succ a ih =>
      rw [pow_succ', Nat.digits_base_mul hp (Nat.pow_pos (by omega)), expand,
        List.replicate_zero, List.nil_append, ih, Nat.add_right_comm k 1 a, Nat.add_assoc]
  simpa only [blocks, Nat.zero_add] using aux 0

/-- Merging blocks of weights `a + 1` and `b + 1` cannot lower the total degree. -/
theorem merge {p : ℕ} (hp : 2 ≤ p) (a b : ℕ) : p ^ a + p ^ b ≤ p ^ (a + b + 1) := by
  have hpos : 0 < p := by omega
  calc
    _ ≤ p ^ (a + b) + p ^ (a + b) :=
      Nat.add_le_add (Nat.pow_le_pow_right hpos (Nat.le_add_right a b))
        (Nat.pow_le_pow_right hpos (Nat.le_add_left b a))
    _ = p ^ (a + b) * 2 := (Nat.mul_two _).symm
    _ ≤ p ^ (a + b) * p := Nat.mul_le_mul_left _ hp
    _ = _ := (Nat.pow_succ _ _).symm

/-- A nonempty list of total weight `w` has degree at most `p ^ (w - 1)`.
The same bound includes the empty list, whose degree is zero. -/
theorem sum_le_pow {p : ℕ} (hp : 2 ≤ p) (bs : List ℕ) :
    (bs.map (fun a => p ^ a)).sum ≤ p ^ (weight bs - 1) := by
  induction bs with
  | nil => simp
  | cons a bs ih =>
    rw [List.map_cons, List.sum_cons, weight_cons]
    cases bs with
    | nil => simp
    | cons b bs =>
      refine (Nat.add_le_add_left ih _).trans ?_
      convert merge hp a (weight (b :: bs) - 1) using 2
      rw [weight_cons]
      omega

theorem le_pow_of_weight_lt {p m n : ℕ} (hp : 2 ≤ p) (hn : 2 ≤ n)
    (h : weight (blocks p m) < n) : m ≤ p ^ (n - 2) := by
  calc
    m = ((blocks p m).map (fun a => p ^ a)).sum := (sum_blocks hp m).symm
    _ ≤ p ^ (weight (blocks p m) - 1) := sum_le_pow hp _
    _ ≤ p ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)

/-- Distribute an ordered list among the blocks, then combine the results.
The first group takes up to `a + 1` entries, including zero if none remain. -/
theorem distribute {α : Type*} {P : List ℕ → List α → Prop}
    (nil : P [] [])
    (cons : ∀ (a : ℕ) (bs : List ℕ) (ys zs : List α),
      ys.length ≤ a + 1 → P bs zs → P (a :: bs) (ys ++ zs))
    (bs : List ℕ) (xs : List α) (h : xs.length ≤ weight bs) : P bs xs := by
  induction bs generalizing xs with
  | nil =>
    have hx : xs = [] := by simpa using h
    exact hx.symm ▸ nil
  | cons a bs ih =>
    rw [weight_cons] at h
    have hd : (xs.drop (a + 1)).length ≤ weight bs := by rw [List.length_drop]; omega
    have ht := List.length_take_le (a + 1) xs
    simpa only [List.take_append_drop] using cons a bs _ _ ht (ih _ hd)

/-- A partition respecting the capacities, with one group per block. -/
theorem partition {α : Type*} (bs : List ℕ) (xs : List α) (h : xs.length ≤ weight bs) :
    ∃ groups : List (List α), groups.flatten = xs ∧
      List.Forall₂ (fun a g => g.length ≤ a + 1) bs groups := by
  refine distribute (P := fun as ys => ∃ groups : List (List α), groups.flatten = ys ∧
    List.Forall₂ (fun a g => g.length ≤ a + 1) as groups) ⟨[], rfl, .nil⟩ ?_ bs xs h
  rintro a as ys zs hy ⟨groups, rfl, hg⟩
  exact ⟨ys :: groups, rfl, .cons hy hg⟩

end Expo.Capacity
