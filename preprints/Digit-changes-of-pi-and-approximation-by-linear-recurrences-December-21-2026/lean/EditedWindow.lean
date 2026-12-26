import WindowAnnihilator
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp

/-!
# Signed edits and integer approximations

The signed difference at a position is the original digit minus the target
digit. Subtracting the correction leaves the terminal tail unchanged. The
backwards recurrence then bounds every edited tail without any assumption
about a unique infinite expansion.
-/

namespace BinaryRank.Window
open Finset ShortFilter

variable {N E n j R L H l : ℕ} {x : ℝ}

noncomputable def diff (x : ℝ) (n : ℕ) (v : ℕ → Fin 2) (k : ℕ) : ℤ :=
  (⌊x * (2:ℝ)^(n+k+1)⌋₊ % 2 : ℕ) - ((v k).val:ℤ)

noncomputable def correction (x : ℝ) (n : ℕ) (v : ℕ → Fin 2) (N : ℕ) : ℝ :=
  ∑ k ∈ range N, (diff x n v k:ℝ) / 2^(n+k+1)

/-- Enumerate the changes in E slots and pad the unused slots by zero. -/
theorem sparse (v : ℕ → Fin 2)
    (edits : ((range N).filter fun k => ⌊x * (2:ℝ)^(n+k+1)⌋₊ % 2 ≠ (v k).val).card ≤ E) :
    ∃ (a : Fin E → ℤ) (s : Fin E → ℕ), (∀ i, |a i| ≤ 1) ∧ (∀ i, s i ≤ n+N) ∧
      correction x n v N = ∑ i, (a i:ℝ) / 2^(s i) := by
  classical
  let D := (range N).filter fun k => ⌊x * (2:ℝ)^(n+k+1)⌋₊ % 2 ≠ (v k).val
  have card : Fintype.card D ≤ Fintype.card (Fin E) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact edits
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le card
  let a := Function.extend g (fun k : D => diff x n v k.val) (fun _ => 0)
  let s := Function.extend g (fun k : D => n+k.val+1) (fun _ => 0)
  have off (i : Fin E) (hi : i ∉ Set.range g) : a i = 0 := Function.extend_apply' _ _ _ hi
  refine ⟨a,s,?_,?_,?_⟩
  · intro i
    by_cases h : i ∈ Set.range g
    · obtain ⟨k,rfl⟩ := h
      unfold a
      rw [g.injective.extend_apply]
      have bit := Nat.mod_lt ⌊x * (2:ℝ)^(n+k.val+1)⌋₊ (by decide : 0 < 2)
      have bound := (v k.val).isLt
      unfold diff
      rw [abs_le]
      omega
    · rw [off i h,abs_zero]
      norm_num
  · intro i
    by_cases h : i ∈ Set.range g
    · obtain ⟨k,rfl⟩ := h
      unfold s
      rw [g.injective.extend_apply]
      have := mem_range.mp (mem_filter.mp k.property).1
      omega
    · unfold s
      rw [Function.extend_apply' _ _ _ h]
      exact Nat.zero_le _
  · let f := fun k : ℕ => (diff x n v k:ℝ) / 2^(n+k+1)
    have zero (k : ℕ) (hk : k ∈ range N) (hd : k ∉ D) : f k = 0 := by
      have eq : ⌊x * (2:ℝ)^(n+k+1)⌋₊ % 2 = (v k).val :=
        not_not.mp fun ne => hd (mem_filter.mpr ⟨hk,ne⟩)
      unfold f diff
      rw [eq,sub_self,Int.cast_zero,zero_div]
    calc
      correction x n v N = ∑ k ∈ D, f k :=
        (sum_subset (filter_subset ..) zero).symm
      _ = ∑ k : D, f k.val := by rw [univ_eq_attach,sum_attach]
      _ = _ := Fintype.sum_of_injective g g.injective _ _
        (fun i hi => by simp only [off i hi,Int.cast_zero,zero_div])
        (fun k => by simp only [a,s,g.injective.extend_apply,f])

/-- Integer prefix after reading j target digits. -/
def prefixValue (p : ℤ) (v : ℕ → Fin 2) : ℕ → ℤ
  | 0 => p
  | j+1 => 2 * prefixValue p v j + (v j).val

private theorem floor_step (x : ℝ) (j : ℕ) :
    ⌊x * (2:ℝ)^(j+1)⌋₊ =
      2 * ⌊x * (2:ℝ)^j⌋₊ + ⌊x * (2:ℝ)^(j+1)⌋₊ % 2 := by
  have h : ⌊x * (2:ℝ)^(j+1)⌋₊ / 2 = ⌊x * (2:ℝ)^j⌋₊ := by
    rw [← Nat.floor_div_natCast]
    congr 1
    push_cast
    rw [pow_succ]
    ring
  rw [← h]
  exact (Nat.div_add_mod ..).symm

private theorem edited_prefix (x : ℝ) (n : ℕ) (v : ℕ → Fin 2) (j : ℕ) :
    (prefixValue ⌊x * (2:ℝ)^n⌋₊ v j:ℝ) + 2^(n+j) * correction x n v j =
      ⌊x * (2:ℝ)^(n+j)⌋₊ := by
  induction j with
  | zero => simp [prefixValue,correction]
  | succ j ih =>
    have h := congrArg (Nat.cast : ℕ → ℝ) (floor_step x (n+j))
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
    have add : correction x n v (j+1) = correction x n v j +
        (diff x n v j:ℝ) / 2^(n+j+1) := sum_range_succ ..
    rw [← Nat.add_assoc, prefixValue,add,mul_add,
      mul_div_cancel₀ _ (by positivity : (2:ℝ)^(n+j+1) ≠ 0)]
    unfold diff
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
    rw [pow_succ (2:ℝ) (n+j)] at h ⊢
    linarith only [ih,h]

/-- A corrected prefix yields integer parts with bounded tails, and the
tails satisfy precisely the step relation for v at every position. -/
theorem tails (hx : 0 ≤ x) (n : ℕ) (v : ℕ → Fin 2) (N : ℕ) :
    ∃ (P : ℕ → ℤ) (z : ℕ → ℝ),
      (∀ j, z j = (x-correction x n v N) * 2^(n+j) - P j) ∧
      (∀ j, 2 * z j = z (j+1) + (v j).val) ∧
      ∀ j ≤ N, 0 ≤ z j ∧ z j < 1 := by
  let P := prefixValue (⌊x * (2:ℝ)^n⌋₊:ℤ) v
  let z j := (x-correction x n v N) * (2:ℝ)^(n+j) - P j
  have step (j : ℕ) : 2 * z j = z (j+1) + (v j).val := by
    unfold z P
    rw [prefixValue,← Nat.add_assoc,pow_succ]
    push_cast
    ring
  have last : 0 ≤ z N ∧ z N < 1 := by
    have endpt : z N = x * (2:ℝ)^(n+N) - ⌊x * (2:ℝ)^(n+N)⌋₊ := by
      unfold z P
      linarith only [edited_prefix x n v N]
    rw [endpt]
    exact ⟨sub_nonneg.mpr (Nat.floor_le (by positivity)),
      by linarith only [Nat.lt_floor_add_one (x * (2:ℝ)^(n+N))]⟩
  refine ⟨P,z,fun _ => rfl,step,?_⟩
  intro j hj
  refine Nat.decreasingInduction (motive := fun i _ => 0 ≤ z i ∧ z i < 1) ?_ last hj
  intro k _ ih
  have bit : (v k).val ≤ 1 := by have := (v k).isLt; omega
  have bit' : ((v k).val:ℝ) ≤ 1 := by exact_mod_cast bit
  constructor <;> linarith only [step k,ih,bit',Nat.cast_nonneg (α := ℝ) (v k).val]

private noncomputable def responseTail (f : Fin l → ℤ) (z : ℕ → ℝ) (k : ℕ) :=
  ∑ i, (f i:ℝ) * z (k+i.val)

/-- Every zero response doubles the weighted tail exactly. -/
private theorem shifted (f : Fin l → ℤ) (z : ℕ → ℝ) (v : ℕ → Fin 2)
    (step : ∀ j, 2 * z j = z (j+1) + (v j).val)
    (zero : ∀ j, j ≤ R → applyAt f v j = 0) :
    (2:ℝ)^R * responseTail f z 0 = responseTail f z R := by
  have one (k : ℕ) (hk : k ≤ R) : 2 * responseTail f z k = responseTail f z (k+1) := by
    have eq : 2 * responseTail f z k = responseTail f z (k+1) + (applyAt f v k:ℝ) := by
      unfold responseTail applyAt
      push_cast
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [mul_left_comm,step,show k+1+i.val=k+i.val+1 by omega]
      ring
    rw [eq,zero k hk,Int.cast_zero,add_zero]
  have all (j : ℕ) (hj : j ≤ R) :
      (2:ℝ)^j * responseTail f z 0 = responseTail f z j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',mul_assoc,ih (by omega),one j (by omega)]
  exact all R le_rfl

/-- The positive base-two value gives the cofactor q. The original offset
n stays as its own power of 2, exactly as required by SparseLower. -/
theorem approximation (hx : 0 ≤ x) (v : ℕ → Fin 2) (n : ℕ) (f : Fin l → ℤ)
    (pos : 0 < value 2 f) (size : value 2 f ≤ (2:ℤ)^(H+L))
    (mass : (∑ i, |f i|) ≤ (2:ℤ)^H) (zero : ∀ j, j ≤ R → applyAt f v j = 0)
    (fit : R+l ≤ N) :
    ∃ q : ℕ, ∃ p : ℤ, 1 ≤ q ∧ q ≤ 2^(H+L) ∧
      (2:ℝ)^R * |(q:ℝ) * 2^n * (x - correction x n v N) - (p:ℝ)| ≤ (2:ℝ)^H := by
  obtain ⟨P,z,eval,step,bound⟩ := tails hx n v N
  let q := (value 2 f).toNat
  let p := ∑ i, f i * P i.val
  have eq : (q:ℤ) = value 2 f := Int.toNat_of_nonneg pos.le
  have hq : q ≤ 2^(H+L) := by exact_mod_cast eq.le.trans size
  refine ⟨q,p,by omega,hq,?_⟩
  have lift : (q:ℝ) = (value 2 f:ℝ) := by exact_mod_cast eq
  have e : (q:ℝ) * 2^n * (x - correction x n v N) - (p:ℝ) = responseTail f z 0 := by
    rw [lift]
    unfold p value responseTail
    push_cast
    rw [sum_mul,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [Nat.zero_add,eval]
    ring
  rw [e, ← abs_of_nonneg (by positivity : (0:ℝ) ≤ (2:ℝ)^R), ← abs_mul, shifted f z v step zero]
  unfold responseTail
  have upper : ∑ i, |(f i:ℝ)| ≤ (2:ℝ)^H := by exact_mod_cast mass
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ upper)
  apply sum_le_sum
  intro i _
  obtain ⟨lo,hi⟩ := bound (R+i.val) (by omega)
  rw [abs_mul, abs_of_nonneg lo]
  exact mul_le_of_le_one_right (abs_nonneg _) hi.le

end BinaryRank.Window

#print axioms BinaryRank.Window.sparse
#print axioms BinaryRank.Window.tails
#print axioms BinaryRank.Window.approximation
