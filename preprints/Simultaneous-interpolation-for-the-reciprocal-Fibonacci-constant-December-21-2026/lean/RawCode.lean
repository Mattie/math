module

public import CodePoly

@[expose] public section

/- Programs computing the integral polynomial matrix.
The row updates are lifted separately in CodeMeaning. -/
set_option autoImplicit false
noncomputable section
namespace FibFrame.Packed
open Code

structure Four where
  a : Code
  b : Code
  c : Code
  d : Code

namespace Four

def eye : Four := ⟨1,0,0,1⟩

def mul (p q : Four) : Four :=
  ⟨p.a*q.a + p.b*q.c,p.a*q.b + p.b*q.d,p.c*q.a + p.d*q.c,p.c*q.b + p.d*q.d⟩

def det (p : Four) := p.a*p.d-p.b*p.c

end Four

def alpha : O := ⟨0,1⟩
def beta : O := 1-alpha
def q : O := -beta^2

/-- X^k times δ times f(i,j). -/
def F (i j k : ℕ) := const (alpha^j) * term (k+i) - const (beta^j) * term (k-i)

/-- X^k times the Lucas expression. -/
def L (i j k : ℕ) := const (alpha^j) * term (k+i) + const (beta^j) * term (k-i)

def edge (i : ℕ) : Four :=
  let s := const ((-1:O)^i)
  let y := F 8 (i+2) 14
  let z := F 14 (2*i+3) 14
  let l := L 7 (i+1) 7
  ⟨-s * term 7 * y,l*y,-s * term 7 * z,l*z + s * F 6 (i+1) 21⟩

def edges : ℕ → Four
  | 0 => Four.eye
  | i+1 => (edge i).mul (edges i)

def Y (j k : ℕ) := F 8 (12+j) k
def Z (j k : ℕ) := F 14 (24+j) k + F 1 (j-1) k
def B (j k : ℕ) := F 7 (11+j) k
def advance (j : ℕ) : Four := ⟨0,Y j 14,-B j 14,Z j 14⟩

def finish : Four :=
  let d := L 7 13 7
  let r (j : ℕ) := Z j 15 + d * Y j 8
  ⟨-(B 4 15 + Y 4 15)*Y 5 14, r 4 * Y 5 14,
   -r 5 * B 4 14, r 5 * Z 4 14 - (B 5 15 + Y 5 15)*Y 4 14⟩

def tail := (finish.mul (advance 3)).mul (advance 2)
def raw := tail.mul (edges 12)
def common := (term 4 - const q)*(term 4 - const (q^3))*
  (term 2 + const q)*(term 2 + const (q^2))
def extra := F 7 13 7 * F 7 14 7
def scalar := extra * common

/-- Determinant of the cleared last four moves. -/
def tailProduct := term 53 * (extra*extra) * L 1 1 1 *
    (Y 2 8 * Y 3 8 * (Y 4 8 * Y 5 8))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem tail_certificate : tail.det.poly = tailProduct.poly :=
  Code.eq (by decide +kernel)

end FibFrame.Packed
