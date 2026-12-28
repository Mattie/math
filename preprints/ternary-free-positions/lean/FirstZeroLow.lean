module


@[expose] public section

/-! First nonzero ternary digit above the units digit. Erdős 406. -/
set_option autoImplicit false

namespace Erdos406Runs.FirstZeroLow

def A (j : Nat) := (3 ^ j - 1) / 2
def B (j : Nat) := A j * (3 ^ j - 2)
def F (j x Z : Nat) := 6 * A j * x * Z + B j * x ^ 3

/-- Ternary positions 0 through n-1 are all 0 or 1. -/
def Clean (n w : Nat) : Prop := ∀ i < n, w / 3 ^ i % 3 ≤ 1

/-- Balanced digit, encoded as 0, 1, 2 where 2 represents -1. -/
def bal (w scale : Nat) := (2 * w + scale) / (2 * scale) % 3

def Squares (h x Z : Nat) : Prop := ∀ j ≤ 6, Clean (h + 6) (Z + A j * x ^ 2)

theorem Clean.half {n w : Nat} (hw : Clean n w) (p : Nat) (hp : p ≤ n) :
    2 * (w % 3 ^ p) < 3 ^ p := by
  induction p with
  | zero => simp [Nat.mod_one]
  | succ p ih =>
    have prev := ih (by omega)
    have digit := hw p (by omega)
    rw [Nat.pow_succ, Nat.mod_mul]
    have bound := Nat.mul_le_mul_left (3 ^ p) digit
    rw [Nat.mul_one] at bound
    omega

theorem squareLow {h y Z : Nat} (hh : 7 ≤ h) (sq : Squares h (1 + 3 ^ h * y) Z) :
    Z % 729 = 0 ∧ 2 * (Z % 3 ^ h) + 729 ≤ 3 ^ h := by
  have base : Clean (h + 6) Z := by simpa [A] using sq 0 (by decide)
  have lo : 2 * (Z % 729) < 729 := base.half 6 (by omega)
  have hi : 2 * ((Z + 364 * (1 + 3 ^ h * y) ^ 2) % 729) < 729 :=
    (sq 6 (by decide)).half 6 (by omega)
  obtain ⟨d, hd⟩ : 729 ∣ 3 ^ h := Nat.pow_dvd_pow 3 (show 6 ≤ h by omega)
  have expand : Z + 364 * (1 + 3 ^ h * y) ^ 2 =
      Z + 364 + 729 * (364 * d * y * (2 + 729 * d * y)) := by rw [hd]; grind only
  rw [expand, Nat.add_mul_mod_self_left] at hi
  have z : Z % 729 = 0 := by omega
  refine ⟨z, ?_⟩
  have small := base.half h (by omega)
  have z' : (Z % 3 ^ h) % 729 = 0 := by rw [Nat.mod_mod_of_dvd _ ⟨d, hd⟩, z]
  omega

private theorem squareQuot {H Z a y : Nat} (small : Z % H + a < H) :
    (Z + a * (1 + H * y) ^ 2) / H = Z / H + a * (2*y + H*y^2) := by
  have split : Z + a * (1 + H * y) ^ 2 =
      Z % H + a + H * (Z / H + a * (2*y + H*y^2)) := by
    calc
      _ = (Z % H + H * (Z / H)) + a * (1 + H * y) ^ 2 := by rw [Nat.mod_add_div]
      _ = _ := by grind only
  rw [split, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt small, Nat.zero_add]

private theorem A_eq (i : Nat) : 2 * A i + 1 = 3 ^ i := by
  have odd : 3 ^ i % 2 = 1 := by
    induction i with
    | zero => decide
    | succ i ih => rw [Nat.pow_succ]; omega
  have pos : 0 < 3 ^ i := Nat.pow_pos_iff.mpr (.inl (by decide))
  unfold A
  omega

private theorem squareDigit {h y Z i j : Nat} (hh : 7 ≤ h)
    (sq : Squares h (1 + 3 ^ h * y) Z) (lo : 2 * (Z % 3 ^ h) + 729 ≤ 3 ^ h)
    (hi : i < 6) (hj : j ≤ 6) :
    (Z / 3 ^ h + 2 * A j * y) / 3 ^ i % 3 ≤ 1 := by
  have aj := A_eq j
  have lim : 3 ^ j ≤ 729 := Nat.pow_le_pow_right (by decide : 0 < 3) hj
  have d := sq j hj (h+i) (by omega)
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, squareQuot (by omega)] at d
  obtain ⟨m, hm⟩ : 3 ^ i * 3 ∣ 3 ^ h := by
    rw [← Nat.pow_succ]
    exact Nat.pow_dvd_pow 3 (by omega)
  have e : Z / 3 ^ h + A j * (2*y + 3^h*y^2) =
      Z / 3 ^ h + 2 * A j * y + (3^i * 3) * (m * A j * y^2) := by rw [hm]; grind only
  rw [e, ← Nat.mod_mul_right_div_self, Nat.add_mul_mod_self_left,
    Nat.mod_mul_right_div_self] at d
  exact d

/-- Row six gives a clean candidate. Row i adds one in its i-th column,
so all six digits of the candidate must be zero. Row zero is the base Z. -/
theorem squareWindow {h y Z : Nat} (hh : 7 ≤ h) (hy : y % 3 = 1)
    (sq : Squares h (1 + 3 ^ h * y) Z) : Z / 3 ^ h % 729 = y % 729 := by
  have lo := (squareLow hh sq).2
  let u := Z / 3 ^ h + 728 * y
  have bits (i : Nat) (hi : i < 6) : u / 3 ^ i % 3 = 0 := by
    have r6 : u / 3 ^ i % 3 ≤ 1 := squareDigit hh sq lo hi (j := 6) (by decide)
    have ri := squareDigit hh sq lo hi (j := i) (by omega)
    obtain ⟨m, hm⟩ : 3 ^ i * 3 ∣ 729 := by
      rw [← Nat.pow_succ]
      exact Nat.pow_dvd_pow 3 (show i+1 ≤ 6 by omega)
    have shifted : u + 3 ^ i * y =
        Z / 3 ^ h + 2 * A i * y + (3^i * 3) * (m * y) := by
      rw [← Nat.mul_assoc (3 ^ i * 3), ← hm, ← A_eq i]
      unfold u
      grind only
    have step : (u + 3 ^ i * y) / 3 ^ i % 3 ≤ 1 := by
      rw [shifted, ← Nat.mod_mul_right_div_self, Nat.add_mul_mod_self_left,
        Nat.mod_mul_right_div_self]
      exact ri
    rw [Nat.add_mul_div_left _ _ (Nat.pow_pos_iff.mpr (.inl (by decide)))] at step
    omega
  have zero (n : Nat) (hn : n ≤ 6) : u % 3 ^ n = 0 := by
    induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih => rw [Nat.pow_succ, Nat.mod_mul, bits n (by omega), ih (by omega)]; simp
  have final : (Z / 3 ^ h + 728 * y) % 729 = 0 := zero 6 (by decide)
  omega

theorem cleanDifference {n z f i : Nat} (hb : Clean n z)
    (hf : Clean n (z+f)) (hi : i < n) :
    (2*f + 3^i) / (2 * 3^i) + z / 3^i = (z+f) / 3^i := by
  let P := 3 ^ i
  have b : 2*(z%P) < P := hb.half i (by omega)
  have r : 2*((z+f)%P) < P := hf.half i (by omega)
  have e : 2*f + P + 2*P*(z/P) + 2*(z%P) =
      ((z+f)/P)*(2*P) + 2*((z+f)%P) + P := by
    have b' := Nat.mod_add_div z P
    have r' := Nat.mod_add_div (z+f) P
    grind only
  have div : (2*f + P + 2*P*(z/P)) / (2*P) = (z+f)/P := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul, Nat.one_mul]
      omega
  rw [Nat.add_mul_div_left _ _ (by omega)] at div
  exact div

end Erdos406Runs.FirstZeroLow
