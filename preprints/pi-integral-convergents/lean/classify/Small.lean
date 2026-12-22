module


@[expose] public section

namespace PiSmall

def axis : Nat → Nat → Int
  | _, 0 => 0
  | m, k+1 => ((m / (2*k+1) : Nat) : Int) - axis m k

def axisOK : Nat → Nat → Bool
  | _, 0 => true
  | m, k+1 => m % (2*k+1) == 0 && axisOK m k

def loop (n : Nat) : Nat → Nat → Nat → Nat → Int → Bool
  | 0, _, _, _, _ => true
  | k+1, a, d, y, t =>
    decide (Nat.gcd (4*t.natAbs) d ^ 2 < 2*d*y) &&
    (if a < 4 then true else
    let b := n-a
    let den := a*(a-1)*(a-2)*(a-3)
    let f := (n-1)*(n-2) + 5*(a-2)*(a-3) - 4*(n-1)*(a-3)
    let j := y*(n+1)*n*f
    let h := y*(b+1)*(b+2)*(b+3)*(b+4)
    j % den == 0 && h % den == 0 &&
      loop n k (a-4) (4*d) (h/den) (((j/den : Nat) : Int) - 4*t))

-- Accumulate absolute numerators modulo m. Each gcd test bounds all
-- individual gcds since the previous reset, including the current one.
def batch (n m B : Nat) : Nat → Nat → Nat → Nat → Nat → Int → Bool
  | 0, p, _, _, _, _ => decide (Nat.gcd p m ≤ B)
  | k+1, p, a, d, y, t =>
    let q := p*t.natAbs % m
    let cut := a/4 % (n/12) == 0
    decide ((4*B*(d/m))^2 < 2*d*y) &&
    (!cut || decide (Nat.gcd q m ≤ B)) &&
    (if a < 4 then true else
    let b := n-a
    let den := a*(a-1)*(a-2)*(a-3)
    let f := (n-1)*(n-2) + 5*(a-2)*(a-3) - 4*(n-1)*(a-3)
    let j := y*(n+1)*n*f
    let h := y*(b+1)*(b+2)*(b+3)*(b+4)
    j % den == 0 && h % den == 0 &&
      batch n m B k (if cut then 1 else q) (a-4) (4*d) (h/den) (((j/den : Nat) : Int) - 4*t))

def run (n m k a d y : Nat) (t : Int) : Bool :=
  if n < 400 then loop n k a d y t
  else batch n m (2^(n*2/3)) k 1 a d y t

def test (n m : Nat) : Bool :=
  let d := if n%2 == 0 then m else 2*m
  let a := n-2*(n%2)
  let u := if n%2 == 0 then n+1 else (n+1)*(n*(n-1)/2)
  let t := axis m (n/2)
  let t' := if n%2 == 0 then t else ((m/(n-1) : Nat) : Int) - 2*t
  axisOK m (n/2) && m%u == 0 && run n m (n/4+1) a d (m/u) t'

end PiSmall
