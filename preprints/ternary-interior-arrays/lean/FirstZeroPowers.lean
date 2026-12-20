module

public import FirstZeroLow

@[expose] public section

/-! A bridge from seven genuine powers to the low-digit comparison. -/
set_option autoImplicit false

namespace Erdos406Runs.FirstZeroPowers
open Erdos406Runs.FirstZeroLow

/-- The normalized j-th word of w = 1 + 3^a U. -/
def normalized (a U j : Nat) := ((1 + 3^a*U)^(3^j) - 1) / 3^(a+j)

private theorem pos3 (a : Nat) : 0 < 3^a := Nat.pow_pos_iff.mpr (.inl (by decide))

private theorem third {a : Nat} (ha : 1 ≤ a) : 3^a = 3 * 3^(a-1) := by
  rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel ha]

private theorem A_eq (j : Nat) : 2 * A j + 1 = 3^j := by
  have odd : 3 ^ j % 2 = 1 := by
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ]; omega
  have pos := pos3 j
  unfold A
  omega

private theorem B_eq (j : Nat) : B j + 2 * A j = 3^j * A j := by
  cases j with
  | zero => decide
  | succ i =>
    have large : 3 ≤ 3^(i+1) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ i+1)
    unfold B
    rw [Nat.mul_comm 2, ← Nat.mul_add, Nat.sub_add_cancel (by omega), Nat.mul_comm]

private theorem A_step (j : Nat) : A (j+1) = A j + 3^j := by
  have h := A_eq (j+1)
  rw [Nat.pow_succ] at h
  have h' := A_eq j
  omega

private theorem B_step (j : Nat) :
    B (j+1) = B j + 6 * 3^j * A j + (3^j)^2 := by
  have h := B_eq (j+1)
  rw [A_step, Nat.pow_succ] at h
  have h' := B_eq j
  have h'' := A_eq j
  grind only

/-- The same shift identity controls the cubing recurrence and the split
of U into three blocks. T = 3H, so T² = 3TH. -/
private theorem shifted {T H W x m n : Nat} (ht : T = 3 * H)
    (hw : W = x + T*(m + H*n)) :
    ∃ k l, W^2 = x^2 + 2*T*x*m + T*H*k ∧ W^3 = x^3 + T*l := by
  refine ⟨2*x*n + 3*(m+H*n)^2, (m+H*n)*(W^2 + W*x + x^2), ?_, ?_⟩
  · rw [hw, ht]
    grind only
  · rw [hw]
    grind only

private theorem lift {T H W U m n r : Nat} (ht : T = 3*H)
    (hw : W = U + T*m*U^2 + T*H*n*U^3 + T*H*T*r) (q : Nat) :
    ∃ s, W + T*q*W^2 + T*H*q^2*W^3 =
      U + T*(m+q)*U^2 + T*H*(n + 6*q*m + q^2)*U^3 + T*H*T*s := by
  have shift : W = U + T*(m*U^2 + H*(n*U^3 + T*r)) := by rw [hw]; grind only
  obtain ⟨k,l,sq,cu⟩ := shifted ht shift
  refine ⟨r + q*k + q^2*l, ?_⟩
  rw [sq, cu, hw, ht]
  grind only

private theorem cubeStep {T H : Nat} (ht : T = 3*H) (q W : Nat) :
    (1 + T*q*W)^3 = 1 + T*(q*3)*(W + T*q*W^2 + T*H*q^2*W^3) := by
  rw [ht]
  grind only

/-- Exact expansion with a nonnegative remainder, valid for every j. -/
theorem powerExpansion {T H : Nat} (ht : T = 3*H) (U j : Nat) :
    ∃ r, (1 + T*U)^(3^j) =
      1 + T*3^j*(U + T*A j*U^2 + T*H*B j*U^3 + T*H*T*r) := by
  induction j with
  | zero => exact ⟨0, by simp [A, B]⟩
  | succ j ih =>
    obtain ⟨r, eq⟩ := ih
    obtain ⟨s, next⟩ := lift (U := U) (m := A j) (n := B j) (r := r) ht rfl (3^j)
    refine ⟨s, ?_⟩
    rw [Nat.pow_succ 3 j, Nat.pow_mul, eq, cubeStep ht, next, A_step, B_step]

theorem normalizedExpansion {a : Nat} (ha : 1 ≤ a) (U j : Nat) :
    ∃ r, normalized a U j = U + 3^a*A j*U^2 + 3^a*3^(a-1)*B j*U^3 + 3^a*3^(a-1)*3^a*r := by
  obtain ⟨r, eq⟩ := powerExpansion (third ha) U j
  refine ⟨r, ?_⟩
  unfold normalized
  rw [eq, Nat.add_sub_cancel_left, Nat.pow_add, Nat.mul_div_cancel_left _
    (Nat.mul_pos (pos3 a) (pos3 j))]

/-- The actual U fixes both bases Z and z for all seven rows. -/
theorem blockExpansion {a U x Z z : Nat} (ha : 1 ≤ a)
    (hu : U = x + 3^a * (Z + 3^(a-1)*z)) (j : Nat) :
    ∃ r, normalized a U j = x + 3^a * ((Z + A j*x^2) +
      3^(a-1) * (z + F j x Z + 3^a*r)) := by
  obtain ⟨s, e⟩ := normalizedExpansion ha U j
  obtain ⟨k,l,sq,cu⟩ := shifted (third ha) hu
  refine ⟨s + A j*k + B j*l, ?_⟩
  unfold F
  rw [e, sq, cu, hu, third ha]
  grind only

private theorem zeroWord (a U : Nat) : normalized a U 0 = U := by
  unfold normalized
  rw [Nat.pow_zero, Nat.pow_one, Nat.add_sub_cancel_left, Nat.add_zero,
    Nat.mul_div_cancel_left _ (pos3 a)]

private theorem cleanAfter {w n p m : Nat} (hw : Clean n w) (hm : p+m ≤ n) :
    Clean m (w / 3^p) := by
  intro i hi
  have c := hw (p+i) (by omega)
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul] at c
  exact c

private theorem cleanCut {w n p : Nat} (hp : n ≤ p) :
    Clean n (w % 3^p) ↔ Clean n w := by
  have col (i : Nat) (hi : i < n) : w % 3^p / 3^i % 3 = w / 3^i % 3 := by
    have hd : 3^i * 3 ∣ 3^p := by
      rw [← Nat.pow_succ]
      exact Nat.pow_dvd_pow 3 (by omega)
    rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd w hd, Nat.mod_mul_right_div_self]
  constructor
  · intro c i hi
    rw [← col i hi]
    exact c i hi
  · intro c i hi
    rw [col i hi]
    exact c i hi

private theorem noCarry {a Z x j : Nat} (ha : 1 ≤ a) (hz : 2*Z < 3^(a-1))
    (small : 2184*x^2 < 3^a) (hj : j ≤ 6) : Z + A j*x^2 < 3^(a-1) := by
  have large : 3^j ≤ 729 := Nat.pow_le_pow_right (by decide : 0 < 3) hj
  have aj := A_eq j
  have lim := Nat.mul_le_mul_right (x^2) (by omega : A j ≤ 364)
  rw [third ha] at small
  omega

/-- The square block is fully available even if the higher block
is read to a different precision in each row. -/
theorem variableBlocks {a h U x : Nat} {f : Nat → Nat} (ha : h+7 ≤ a)
    (enough : ∀ j ≤ 6, f j ≤ a) (hx : x = U % 3^a) (small : 2184*x^2 < 3^a)
    (clean : ∀ j ≤ 6, Clean (a+(a-1)+f j) (normalized a U j)) :
    Squares h x (U / 3^a % 3^(a-1)) ∧
      ∀ j ≤ 6, Clean (f j) (U / 3^a / 3^(a-1) + F j x (U / 3^a % 3^(a-1))) := by
  let Z := U / 3^a % 3^(a-1)
  let z := U / 3^a / 3^(a-1)
  have hu : U = x + 3^a * (Z + 3^(a-1)*z) := by
    unfold Z z
    rw [hx, Nat.mod_add_div, Nat.mod_add_div]
  have cu := clean 0 (by decide)
  rw [zeroWord] at cu
  have hz : 2*Z < 3^(a-1) :=
    (cleanAfter (p := a) (m := a-1) cu (by omega)).half (a-1) (by omega)
  have rows (j : Nat) (hj : j ≤ 6) :
      Clean (h+6) (Z + A j*x^2) ∧ Clean (f j) (z + F j x Z) := by
    have bound := noCarry (by omega) hz small hj
    obtain ⟨r, e⟩ := blockExpansion (by omega) hu j
    have first : normalized a U j / 3^a =
        Z + A j*x^2 + 3^(a-1) * (z + F j x Z + 3^a*r) := by
      rw [e, Nat.add_mul_div_left _ _ (pos3 a),
        Nat.div_eq_of_lt (show x < 3^a by rw [hx]; exact Nat.mod_lt _ (pos3 a)), Nat.zero_add]
    have second : normalized a U j / 3^a / 3^(a-1) = z + F j x Z + 3^a*r := by
      rw [first, Nat.add_mul_div_left _ _ (pos3 (a-1)), Nat.div_eq_of_lt bound, Nat.zero_add]
    constructor
    · have c := cleanAfter (p := a) (m := h+6) (clean j hj) (by omega)
      have cut := (cleanCut (p := a-1) (by omega : h+6 ≤ a-1)).mpr c
      rw [first, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bound] at cut
      exact cut
    · have c := cleanAfter (p := a) (m := a-1 + f j) (clean j hj) (by omega)
      have tail := cleanAfter (p := a-1) (m := f j) c (by omega)
      have cut := (cleanCut (enough j hj)).mpr tail
      rw [second, Nat.add_mul_mod_self_left] at cut
      exact (cleanCut (enough j hj)).mp cut
  exact ⟨fun j hj => (rows j hj).1, fun j hj => (rows j hj).2⟩


end Erdos406Runs.FirstZeroPowers
