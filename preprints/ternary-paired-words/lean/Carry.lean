module

public import Init

@[expose] public section

/-! A simultaneous carry for rows 2 through J.  The first two input digits
are the digits of the first two rows, so their difference is a signed
digit of the common slope. The stored carry for row j is biased by A j. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Paired

abbrev State := List Nat
abbrev Bundle := List State
abbrev Coeff := List (Nat × Nat)

def constants : Nat → Coeff
  | 0 => []
  | k+1 => let a := (3^(k+2)-1)/2
           (a,a*(a-1)/4) :: constants k

def init (J : Nat) : Bundle := [(constants (J-1)).map Prod.fst]

def tick (c u v : Nat) : Coeff → State → Option State
  | [], [] => some []
  | (a,b)::cs, t::ts =>
    let x := t + (2-u+v)*a + u + b*c
    if x % 3 == 2 then none
    else (tick c u v cs ts).map (fun ys => x / 3 :: ys)
  | _, _ => none

def branch (cs : Coeff) (c : Nat) (s : State) : Bundle :=
  [(0,0), (0,1), (1,0), (1,1)].filterMap fun (u,v) => tick c u v cs s

def squash : Bundle → Bundle
  | [] => []
  | x::xs => if xs.head? == some x then squash xs else x :: squash xs

def order : State → State → Bool
  | [], _ => true
  | _::_, [] => false
  | a::as, b::bs => if a == b then order as bs else a < b

def columnStep (cs : Coeff) (c : Nat) (ss : Bundle) : Bundle :=
  ss.flatMap (branch cs c)

def interleave : Nat → Bundle → Bundle → Bundle
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | k+1, x::xs, y::ys =>
    if order x y then x :: interleave k xs (y::ys)
    else y :: interleave k (x::xs) ys

def pairUp : List Bundle → List Bundle
  | a::b::cs => interleave 2048 a b :: pairUp cs
  | xs => xs

def rounds : Nat → List Bundle → Bundle
  | 0, xs => xs.flatten
  | k+1, xs => rounds k (pairUp xs)

def sorted (xs : Bundle) : Bundle := rounds 11 (xs.map fun x => [x])

def letter (J : Nat) (ss : Bundle) (b : Bool) : Bundle :=
  let step := columnStep (constants (J-1)) (2*b.toNat)
  squash (sorted (step (step ss)))

end Erdos406Runs.Intervals.Paired


