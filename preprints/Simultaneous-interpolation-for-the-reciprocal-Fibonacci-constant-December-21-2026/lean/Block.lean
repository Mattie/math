module

public import Adjacent
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/- Two by two polynomial operations. Entries are explicit so that evaluation
   commutes with each step and the normalization stays visible. -/
set_option autoImplicit false
noncomputable section
open MeasureScout
namespace FibFrame

structure Block (R : Type*) where
  a : R
  b : R
  c : R
  d : R

namespace Block
variable {R S : Type*} [CommRing R] [CommRing S]

def eye : Block R := ⟨1,0,0,1⟩
def mul (M N : Block R) : Block R :=
  ⟨M.a*N.a+M.b*N.c, M.a*N.b+M.b*N.d, M.c*N.a+M.d*N.c, M.c*N.b+M.d*N.d⟩
def scale (k : R) (M : Block R) : Block R := ⟨k*M.a,k*M.b,k*M.c,k*M.d⟩
def det (M : Block R) : R := M.a*M.d-M.b*M.c
def adj (M : Block R) : Block R := ⟨M.d,-M.b,-M.c,M.a⟩
def act (M : Block R) (x : R × R) : R × R := (M.a*x.1+M.b*x.2, M.c*x.1+M.d*x.2)
def map (f : R →+* S) (M : Block R) : Block S := ⟨f M.a,f M.b,f M.c,f M.d⟩
def mat (M : Block R) : Matrix (Fin 2) (Fin 2) R := !![M.a, M.b; M.c, M.d]

theorem det_mat (M : Block R) : M.mat.det = M.det := by
  simp [mat,Matrix.det_fin_two,det]

@[simp] theorem act_eye (x : R × R) : eye.act x = x := by simp [act,eye]
theorem act_mul (M N : Block R) (x : R × R) : (M.mul N).act x = M.act (N.act x) := by
  unfold act mul
  apply Prod.ext <;> dsimp <;> ring
theorem act_smul (M : Block R) (k : R) (x : R × R) : M.act (k • x) = k • M.act x := by
  apply Prod.ext <;> simp [act] <;> ring
theorem act_scale (M : Block R) (k : R) (x : R × R) : (M.scale k).act x = k • M.act x := by
  apply Prod.ext <;> simp [act,scale] <;> ring
theorem adj_act (M : Block R) (x : R × R) : M.adj.act (M.act x) = M.det • x := by
  apply Prod.ext <;> simp [act,adj,det] <;> ring
theorem det_mul (M N : Block R) : (M.mul N).det = M.det * N.det := by
  simp only [det,mul]; ring
theorem det_scale (M : Block R) (k : R) : (M.scale k).det = k^2*M.det := by
  simp only [det,scale]; ring
@[simp] theorem det_eye : (eye : Block R).det = 1 := by simp [eye,det]
@[simp] theorem map_eye (f : R →+* S) : eye.map f = eye := by simp [map,eye]
theorem map_mul (f : R →+* S) (M N : Block R) :
    (M.mul N).map f = (M.map f).mul (N.map f) := by simp [map,mul]
theorem map_scale (f : R →+* S) (k : R) (M : Block R) :
    (M.scale k).map f = (M.map f).scale (f k) := by simp [map,scale]
theorem map_det (f : R →+* S) (M : Block R) : f M.det = (M.map f).det := by simp [map,det]
theorem map_act (f : R →+* S) (M : Block R) (x : R × R) :
    Prod.map f f (M.act x) = (M.map f).act (Prod.map f f x) := by simp [map,act]
theorem map_smul (f : R →+* S) (k : R) (x : R × R) :
    Prod.map f f (k • x) = f k • Prod.map f f x := by
  cases x; simp [Prod.smul_mk]
end Block

structure Values (R : Type*) where
  fib : ℕ → ℕ → R
  lucas : ℕ → ℕ → R

namespace Values
variable {R S : Type*} [CommRing R] [CommRing S]
def map (f : R →+* S) (w : Values R) : Values S :=
  ⟨fun i j => f (w.fib i j),fun i j => f (w.lucas i j)⟩

/-- The increase from a = 6m+i to 6m+i+1. -/
def edge (w : Values R) (i : ℕ) : Block R :=
  let y := w.fib 8 (i+2)
  let z := w.fib 14 (2*i+3)
  let l := w.lucas 7 (i+1)
  let s := (-1:R)^i
  ⟨-s*y,l*y,-s*z,l*z+s*w.fib 6 (i+1)⟩

def edges (w : Values R) : ℕ → Block R
  | 0 => Block.eye
  | i+1 => (w.edge i).mul (w.edges i)

def numProd (w : Values R) : ℕ → R
  | 0 => 1
  | i+1 => w.fib 6 (i+1) * w.fib 8 (i+2) * w.numProd i

def denProd (w : Values R) : ℕ → R
  | 0 => 1
  | i+1 => w.fib 7 (i+1) * w.denProd i

def Y (w : Values R) (j : ℕ) := w.fib 8 (12+j)
def Z (w : Values R) (j : ℕ) := w.fib 14 (24+j) + w.fib 1 (j-1)
def B (w : Values R) (j : ℕ) := w.fib 7 (11+j)

def advance (w : Values R) (j : ℕ) : Block R :=
  ⟨0,w.Y j,-w.B j,w.Z j⟩

/-- Apply the final two prefix shifts and the height change together. -/
def finish (w : Values R) : Block R :=
  let d := w.lucas 7 13
  ⟨-(w.B 4+w.Y 4)*w.Y 5, (w.Z 4+d*w.Y 4)*w.Y 5,
    -(w.Z 5+d*w.Y 5)*w.B 4,(w.Z 5+d*w.Y 5)*w.Z 4-(w.B 5+w.Y 5)*w.Y 4⟩

def tail (w : Values R) := (w.finish.mul (w.advance 3)).mul (w.advance 2)
def tailDen (w : Values R) := w.Y 2 * w.Y 3 * (w.Y 4 * w.Y 5)
def transfer (w : Values R) := w.tail.mul (w.edges 12)
def bigP (w : Values R) := w.numProd 12 * w.tailDen
def bigC (w : Values R) := w.denProd 14
def extra (w : Values R) := w.fib 7 13 * w.fib 7 14

theorem edge_det (w : Values R) (i : ℕ) :
    (w.edge i).det = -(w.fib 6 (i+1)*w.fib 8 (i+2)) := by
  have hs : ((-1:R)^i)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  simp only [Block.det,edge]
  linear_combination -(w.fib 6 (i+1)*w.fib 8 (i+2))*hs

theorem edges_det (w : Values R) (i : ℕ) :
    (w.edges i).det = (-1:R)^i * w.numProd i := by
  induction i with
  | zero => simp [edges,numProd]
  | succ i ih => rw [edges,Block.det_mul,edge_det,ih,numProd,pow_succ]; ring

@[simp] theorem map_edge (f : R →+* S) (w : Values R) (i : ℕ) :
    (w.edge i).map f = (w.map f).edge i := by simp [Block.map,edge,map]
theorem map_edges (f : R →+* S) (w : Values R) (i : ℕ) :
    (w.edges i).map f = (w.map f).edges i := by
  induction i with
  | zero => simp [edges]
  | succ i ih => rw [edges,Block.map_mul,map_edge,ih,edges]
theorem map_advance (f : R →+* S) (w : Values R) (j : ℕ) :
    (w.advance j).map f = (w.map f).advance j := by simp [Block.map,advance,Y,Z,B,map]
theorem map_finish (f : R →+* S) (w : Values R) :
    w.finish.map f = (w.map f).finish := by simp [Block.map,finish,Y,Z,B,map]
theorem map_transfer (f : R →+* S) (w : Values R) :
    w.transfer.map f = (w.map f).transfer := by
  simp only [transfer,tail,Block.map_mul,map_edges,map_advance,map_finish]

theorem map_num (f : R →+* S) (w : Values R) (i : ℕ) :
    f (w.numProd i) = (w.map f).numProd i := by
  induction i with
  | zero => simp [numProd]
  | succ i ih => simp only [numProd,map_mul,ih,map]
theorem map_den (f : R →+* S) (w : Values R) (i : ℕ) :
    f (w.denProd i) = (w.map f).denProd i := by
  induction i with
  | zero => simp [denProd]
  | succ i ih => simp only [denProd,map_mul,ih,map]
theorem map_P (f : R →+* S) (w : Values R) :
    f w.bigP = (w.map f).bigP := by simp only [bigP,map_mul,map_num,tailDen,Y,map]
theorem map_C (f : R →+* S) (w : Values R) :
    f w.bigC = (w.map f).bigC := map_den f w 14

end Values
end FibFrame
