module


@[expose] public section

/-! Packing one inequality per base-2^62 digit. All certificate computations
use natural arithmetic in the kernel. -/
namespace PiPrime
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

abbrev base : Nat := 4611686018427387904
abbrev high : Nat := 2305843009213693952

def pack (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => base * pack f n + f n

def rep (n : Nat) := (base ^ n - 1) / (base - 1)
def packedFloor (d n : Nat) := (base ^ n - 1) / ((base-1) * (base^d - 1))

theorem pack_const (c n : Nat) : pack (fun _ => c) n = c * rep n := by
  have h : pack (fun _ => 1) n * (base - 1) + 1 = base ^ n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pack, Nat.pow_succ, ← ih]
      rw [Nat.add_mul, Nat.add_mul _ 1 base, Nat.one_mul, Nat.one_mul,
        Nat.mul_assoc, Nat.mul_comm base (_ * _), Nat.add_assoc]
      rfl
  have hh : pack (fun _ => 1) n = rep n := by
    unfold rep
    rw [← h, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by decide)]
  rw [← hh]
  clear hh h
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack] at ih ⊢
    rw [ih, Nat.mul_add c, Nat.mul_one, Nat.mul_left_comm c]

theorem pack_step (d n : Nat) :
    pack (fun i => if d ≤ i then 1 else 0) n = rep (n-d) := by
  rw [← Nat.one_mul (rep _), ← pack_const]
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, ih]
    by_cases h : d ≤ n
    · rw [ite_eq_left h, show n+1-d=n-d+1 by (try unfold base at *); (try unfold high at *); omega, pack]
    · rw [ite_eq_right h, show n-d=0 by (try unfold base at *); (try unfold high at *); omega, show n+1-d=0 by (try unfold base at *); (try unfold high at *); omega]; rfl

theorem packedFloor_eq {d n : Nat} (hd : 0 < d) (hn : n ≤ 36000) :
    pack (fun i => i / d) n = packedFloor d n := by
  let D := base^d - 1
  have hD : 1 ≤ D := by
    have : base^1 ≤ base^d := Nat.pow_le_pow_right (by decide) hd
    unfold D
    rw [Nat.pow_one] at this
    (try unfold base at *); (try unfold high at *); omega
  have ident : pack (fun i => i / d) n * ((base-1)*D) + n/d*D + base^(n%d) = base^n := by
    clear hn
    induction n with
    | zero => simp [pack]
    | succ n ih =>
      have shift : (n+1)/d * D + base^((n+1)%d) = n/d * D + base^(n%d)*base := by
        have hb := Nat.mod_lt n hd
        have he := Nat.mod_add_div n d
        by_cases h : n%d + 1 = d
        · have ha : n+1 = d*(n/d+1) := by rw [Nat.mul_add, Nat.mul_one]; (try unfold base at *); (try unfold high at *); omega
          have hq : (n+1)/d = n/d+1 := by
            conv => lhs; rw [ha, Nat.mul_div_cancel_left _ hd]
          have hr : (n+1)%d = 0 := by rw [ha, Nat.mul_mod_right]
          rw [hq, hr, Nat.pow_zero, Nat.add_mul, Nat.one_mul, ← Nat.pow_succ, show (n%d).succ=d by (try unfold base at *); (try unfold high at *); omega]
          unfold D at *
          (try unfold base at *); (try unfold high at *); omega
        · have ha : n+1 = n%d+1 + d*(n/d) := by (try unfold base at *); (try unfold high at *); omega
          have hq : (n+1)/d = n/d := by
            conv => lhs; rw [ha, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt (by (try unfold base at *); (try unfold high at *); omega), Nat.zero_add]
          have hr : (n+1)%d = n%d+1 := by
            rw [ha, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by (try unfold base at *); (try unfold high at *); omega)]
          rw [hq, hr, Nat.pow_succ]
      rw [pack, Nat.pow_succ base n, ← ih, Nat.add_mul, Nat.mul_assoc base,
        ← Nat.mul_assoc (n / d), Nat.mul_right_comm (n / d) (base - 1)]
      (try unfold base at *); (try unfold high at *); omega
  have hq : n/d * D + base^(n%d) ≤ (base-1)*D := by
    have h := Nat.mul_le_mul_right D (Nat.le_trans (Nat.div_le_self n d) hn)
    have h' : base^(n%d) ≤ base^d := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (Nat.mod_lt n hd))
    have h'' : base^d = D+1 := by unfold D at *; (try unfold base at *); (try unfold high at *); omega
    (try unfold base at *); (try unfold high at *); omega
  have hp : 0 < base^(n%d) := Nat.pow_pos (by decide)
  change _ = (base^n-1) / ((base-1)*D)
  symm
  apply Nat.div_eq_of_lt_le
  · (try unfold base at *); (try unfold high at *); omega
  · rw [Nat.add_mul, Nat.one_mul]; (try unfold base at *); (try unfold high at *); omega

theorem packed_le {f g : Nat → Nat} {n w : Nat}
    (hf : ∀ i < n, f i < high) (hg : ∀ i < n, g i < high)
    (hw : w + pack f n = pack g n) (hm : w &&& (high * rep n) = 0) :
    ∀ i < n, f i ≤ g i := by
  rw [← pack_const] at hm
  induction n generalizing w with
  | zero => omega
  | succ n ih =>
    rw [pack] at hm
    rw [pack, pack] at hw
    have top := congrArg (fun t : Nat => t.testBit 61) hm
    rw [Nat.testBit_and] at top
    simp only [Nat.testBit_eq_decide_div_mod_eq] at top
    have h : w % base < high := by
      apply Nat.lt_of_not_ge
      intro h
      have he : w / 2^61 % 2 = 1 := by (try unfold base at *); (try unfold high at *); omega
      have ht : (base * pack (fun _ => high) n + high) / 2^61 % 2 = 1 := by (try unfold base at *); (try unfold high at *); omega
      rw [he, ht] at top
      contradiction
    have hfn := hf n (by (try unfold base at *); (try unfold high at *); omega)
    have hgn := hg n (by (try unfold base at *); (try unfold high at *); omega)
    intro i hi
    by_cases hi' : i = n
    · subst i; (try unfold base at *); (try unfold high at *); omega
    have hb := congrArg (fun t : Nat => t >>> 62) hm
    rw [Nat.shiftRight_and_distrib] at hb
    simp only [Nat.shiftRight_eq_div_pow] at hb
    change w / base &&& ((base * pack (fun _ => high) n + high) / base) = 0 at hb
    rw [show (base * pack (fun _ => high) n + high) / base = pack (fun _ => high) n by (try unfold base at *); (try unfold high at *); omega] at hb
    exact ih (w := w/base) (fun j hj => hf j (by (try unfold base at *); (try unfold high at *); omega)) (fun j hj => hg j (by (try unfold base at *); (try unfold high at *); omega))
      (by (try unfold base at *); (try unfold high at *); omega) hb i (by (try unfold base at *); (try unfold high at *); omega)

example : ((1:Nat) <<< 2232000) % 3 = 1 := by decide +kernel
example : base ^ 36000 % 3 = 1 := by decide +kernel
