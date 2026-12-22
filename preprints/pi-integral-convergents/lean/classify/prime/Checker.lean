module

public import classify.prime.Packed

@[expose] public section

namespace PiPrime

abbrev Row := Nat × Nat × Nat
abbrev Cuts := List (Nat × Nat)
abbrev Rows := List Row
abbrev scale := 10000000000
abbrev K := 36000

def dot {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: as => f a + dot f as

def height (p : Rows) := dot (fun r : Row => r.1 * r.2.1) p
def slope (p : Rows) := dot (fun r : Row => r.2.1) p
def logNum (p : Rows) := dot (fun r : Row => r.2.1 * r.2.2) p
def cnum (c : Cuts) := dot (fun r : Nat × Nat => r.2) c
def cmax (c : Cuts) := dot (fun r : Nat × Nat => r.1 * r.2) c
def Frow (p : Rows) (i : Nat) := dot (fun r : Row => r.1 * r.2.1 * (i/r.1)) p
def Cstep (c : Cuts) (i : Nat) :=
  dot (fun r : Nat × Nat => r.1 * r.2 * (if r.1 ≤ i then 1 else 0)) c
def Fpack (p : Rows) := dot (fun r : Row => r.1 * r.2.1 * packedFloor r.1 K) p
def Cpack (c : Cuts) := dot (fun r : Nat × Nat => r.1 * r.2 * rep (K-r.1)) c
def A (p : Rows) := Fpack p + scale * rep (K-65)
def Z (q : Rows) (c : Cuts) := Fpack q + scale * rep K + Cpack c

theorem pack_add (f g : Nat → Nat) (n : Nat) :
    pack (fun i => f i + g i) n = pack f n + pack g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack, pack, pack, ih, Nat.mul_add]; omega

theorem pack_mul (f : Nat → Nat) (a n : Nat) :
    pack (fun i => a * f i) n = a * pack f n := by
  induction n with
  | zero => simp [pack]
  | succ n ih => rw [pack, pack, ih, Nat.mul_add a, Nat.mul_left_comm a]

theorem pack_zero : ∀ n, pack (fun _ => 0) n = 0 := by
  intro n
  rw [pack_const, Nat.zero_mul]

theorem pack_Frow (p : Rows) (hp : ∀ r ∈ p, 0 < r.1) :
    pack (Frow p) K = Fpack p := by
  induction p with
  | nil => exact pack_zero K
  | cons a p ih =>
    change pack (fun i => a.1 * a.2.1 * (i/a.1) + Frow p i) K =
      a.1 * a.2.1 * packedFloor a.1 K + Fpack p
    rw [pack_add, pack_mul, packedFloor_eq (hp a (by simp)) (by decide),
      ih (fun r hr => hp r (by simp [hr]))]

theorem pack_Cstep (c : Cuts) : pack (Cstep c) K = Cpack c := by
  induction c with
  | nil => exact pack_zero K
  | cons a c ih =>
    change pack (fun i => a.1 * a.2 * (if a.1 ≤ i then 1 else 0) + Cstep c i) K =
      a.1 * a.2 * rep (K-a.1) + Cpack c
    rw [pack_add, pack_mul, pack_step, ih]

theorem Frow_bound (p : Rows) (i : Nat) (hi : i < K) : Frow p i ≤ height p * K := by
  induction p with
  | nil => simp [Frow, height, dot]
  | cons a p ih =>
    change a.1 * a.2.1 * (i/a.1) + Frow p i ≤ (a.1 * a.2.1 + height p) * K
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.div_le_self _ _) (Nat.le_of_lt hi))) ih

theorem Cstep_bound (c : Cuts) (i : Nat) : Cstep c i ≤ cmax c := by
  induction c with
  | nil => exact Nat.le_refl _
  | cons a c ih =>
    change a.1 * a.2 * (if a.1 ≤ i then 1 else 0) + Cstep c i ≤ a.1 * a.2 + cmax c
    split <;> simp [ih] <;> omega

theorem check (p q : Rows) (c : Cuts)
    (hp : ∀ r ∈ p, 0 < r.1) (hq : ∀ r ∈ q, 0 < r.1)
    (hB : (height p + height q) * K + scale + cmax c < high)
    (hs : A p ≤ Z q c) (hw : (Z q c - A p) &&& (high * rep K) = 0) :
    ∀ i < K, Frow p i + scale * (if 65 ≤ i then 1 else 0)
        ≤ Frow q i + scale + Cstep c i := by
  apply packed_le (w := Z q c - A p)
  · intro i hi
    have := Frow_bound p i hi
    unfold high scale K at *
    split <;> omega
  · intro i hi
    have := Frow_bound q i hi
    have hc := Cstep_bound c i
    unfold high scale K at *
    omega
  · rw [pack_add, pack_Frow p hp, pack_mul, pack_step, pack_add, pack_add,
      pack_Frow q hq, pack_const, pack_Cstep]
    exact Nat.sub_add_cancel hs
  · exact hw
