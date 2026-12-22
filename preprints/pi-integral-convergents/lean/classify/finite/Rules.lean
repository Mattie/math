module


@[expose] public section

namespace PiIntegral.Bulk
def packedProd : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, x => x % 4194304 * packedProd n (x / 4194304)

def sorted : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | n+1, x, l, h =>
     decide (l ≤ x % 4194304) && decide (x % 4194304 < h) &&
     sorted n (x / 4194304) (x % 4194304 + 1) h

def fact : Nat → Nat
 | 0 => 1
 | m+1 => (m+1)*fact m

structure Rules where
  span : Nat → Nat → Nat → Prop
  rows : Nat → Nat → Nat → Prop
  good : Nat → Nat → Nat → Nat → Nat → Prop
  cover : Nat → Nat → Prop
  primeSpan : ∀ (n x l h m P F : Nat), fact m = F → sorted n x l h = true →
    2 < l → h ≤ m*m → packedProd n x = P → Nat.gcd P F = 1 → span l h P
  extend : ∀ {i j N M : Nat}, rows i j N → rows (j+1) (j+1) M → rows i (j+1) (N*M)
  useSpan : ∀ {i j N l h P : Nat}, span l h P → rows i j N → ∀ (lo hi w : Nat),
    2 < l ∧ h ≤ lo+1 ∧ hi < l*l ∧ i*(h-1) ≤ lo ∧ hi < (j+1)*l ∧
      2^w * Nat.gcd P N ^ 4 ≤ P^4 → good lo hi l h w
  join : ∀ {lo hi a b l m n h w u : Nat}, good lo hi l m w → good a b n h u →
    ∀ (x y : Nat), l ≤ m ∧ m ≤ n ∧ n ≤ h ∧ lo ≤ x ∧ a ≤ x ∧ y ≤ hi ∧ y ≤ b →
    good x y l h (w+u)
  finish : ∀ {x y l h w : Nat}, good x y l h w → ∀ (lo hi k : Nat),
    x ≤ lo ∧ hi ≤ y ∧ (4*hi)^2*(hi+1) < 2^k ∧ 50*k+138*hi ≤ 25*(2+w) → cover lo hi
  merge : ∀ {l m n h : Nat}, cover l m → cover n h → n ≤ m+1 → cover l h

end PiIntegral.Bulk
