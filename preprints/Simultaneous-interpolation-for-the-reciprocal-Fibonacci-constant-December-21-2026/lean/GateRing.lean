module

public import GateIndependence

@[expose] public section

/- Integral forward and reverse products, with the X^289 factor still
attached. All changes of argument in the products are units of the order. -/
set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass Thin
namespace FibFrame

namespace Block
variable {R S P : Type*} [CommRing R] [CommRing S] [CommRing P]

@[simp] theorem eye_mul (M : Block R) : eye.mul M = M := by cases M; simp [eye,mul]
@[simp] theorem mul_eye (M : Block R) : M.mul eye = M := by cases M; simp [eye,mul]
@[simp] theorem adj_eye : (eye : Block R).adj = eye := by simp [adj,eye]
theorem mul_assoc (M N T : Block R) : (M.mul N).mul T = M.mul (N.mul T) := by
  apply ext_parts <;> simp only [mul] <;> ring

theorem map_map (g : S →+* P) (f : R →+* S) (M : Block R) :
    (M.map f).map g = M.map (g.comp f) := rfl

theorem map_adj (f : R →+* S) (M : Block R) : M.adj.map f = (M.map f).adj := by
  simp [map,adj]

theorem adj_mul (M N : Block R) : (M.mul N).adj = N.adj.mul M.adj := by
  apply ext_parts <;> simp only [mul,adj] <;> ring

theorem det_adj (M : Block R) : M.adj.det = M.det := by simp [det,adj];ring
theorem mul_own_adj (M : Block R) : M.mul M.adj = eye.scale M.det := by
  apply ext_parts <;> simp only [mul,adj,scale,eye,det] <;> ring
theorem adj_mul_own (M : Block R) : M.adj.mul M = eye.scale M.det := by
  apply ext_parts <;> simp only [mul,adj,scale,eye,det] <;> ring
theorem scale_eye_mul (k : R) (M : Block R) : (eye.scale k).mul M = M.scale k := by
  simpa only [scale_one,eye_mul,mul_one] using scale_mul (eye : Block R) M k 1

end Block

namespace Gates
open Packed

def t : O := -(alpha^2)
def advance : O[X] →+* O[X] := compRingHom (C t * X)
variable (M : Block O[X])
def link (pos : Bool) (j : ℕ) : Block O[X] :=
  if pos then M.map (compRingHom (C (q^(j+1))*X))
  else (M.map (compRingHom (C (t^j)*X))).adj

def chain (pos : Bool) : ℕ → Block O[X]
  | 0 => Block.eye
  | h+1 => (chain pos h).mul (link M pos h)

theorem comp_shifts {R : Type*} [CommRing R] (a b : R) :
    (compRingHom (C b*X)).comp (compRingHom (C a*X)) = compRingHom (C (a*b)*X) := by
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply,coe_compRingHom_apply,comp_assoc,mul_comp,
    X_comp,C_comp,C_mul,mul_assoc]

theorem comp_one {R : Type*} [CommRing R] (M : Block R[X]) :
    M.map (compRingHom (C (1:R)*X)) = M := by
  apply Block.ext_parts <;> simp [Block.map]

theorem hop_first : (link M true 0).map advance = M := by
  simp only [link,ite_true,zero_add,pow_one,advance,Block.map_map,comp_shifts,
    mul_comm q t,show t*q=1 from q_inverse,comp_one]

theorem hop_next (n : ℕ) : (link M true (n+1)).map advance = link M true n := by
  simp only [link,ite_true,advance,Block.map_map,comp_shifts]
  rw [pow_succ q (n+1),mul_assoc,show q*t=1 by rw [mul_comm]; exact q_inverse,mul_one]

theorem hop_prev (n : ℕ) : (link M false n).map advance = link M false (n+1) := by
  simp only [link,Bool.false_eq_true,ite_false,advance,Block.map_adj,Block.map_map,
    comp_shifts,pow_succ]

theorem chain_forward (h : ℕ) :
    (chain M true (h+1)).map advance = M.mul (chain M true h) := by
  induction h with
  | zero => simp [chain,hop_first]
  | succ h ih => rw [chain,Block.map_mul,ih,hop_next,Block.mul_assoc,← chain]

theorem chain_reverse (h : ℕ) :
    chain M false (h+1) = M.adj.mul ((chain M false h).map advance) := by
  induction h with
  | zero => simp only [chain,link,Bool.false_eq_true,ite_false,pow_zero,comp_one,Block.map_eye,
      Block.eye_mul,Block.mul_eye]
  | succ h ih => rw [chain,ih,Block.mul_assoc,← hop_prev,← Block.map_mul,← chain,← ih]

theorem advance_under {R : Type*} [CommRing R] (f : O →+* R) (x : R) :
    (eval₂RingHom f x).comp advance = eval₂RingHom f (f t*x) := by
  apply Polynomial.ringHom_ext
  · intro y
    simp [advance]
  · simp [advance]

theorem chain_forward_eval {R : Type*} [CommRing R] (f : O →+* R) (x : R) (h : ℕ) :
    (chain M true (h+1)).map (eval₂RingHom f (f t*x)) =
      (M.map (eval₂RingHom f x)).mul ((chain M true h).map (eval₂RingHom f x)) := by
  rw [← advance_under,← Block.map_map,chain_forward,Block.map_mul]

theorem chain_reverse_eval {R : Type*} [CommRing R] (f : O →+* R) (x : R) (h : ℕ) :
    (chain M false (h+1)).map (eval₂RingHom f x) =
      (M.map (eval₂RingHom f x)).adj.mul
        ((chain M false h).map (eval₂RingHom f (f t*x))) := by
  rw [chain_reverse,Block.map_mul,Block.map_adj,Block.map_map,advance_under]

end Gates
end FibFrame
