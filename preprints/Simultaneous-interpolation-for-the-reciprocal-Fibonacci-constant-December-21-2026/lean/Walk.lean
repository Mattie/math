module

public import Block

@[expose] public section

set_option autoImplicit false
open MeasureScout
noncomputable section
namespace FibFrame

def orbit (m : ℕ) : Values ℚ :=
  ⟨fun i j => e (i*(m/2)) * F (i*m+j),fun i j => e (i*(m/2)) * luc (i*m+j)⟩

def stage (m i t : ℕ) (u v : ℚ) : ℚ × ℚ :=
  (row (6*m+i) (m/2) (m+t) (test u v), row (6*m+i) (m/2) (m+t+1) (test u v))

theorem fib_double (x : ℕ) : F (x+x) = F x * luc x := by
  cases x with
  | zero => simp [F]
  | succ x =>
    rw [show x.succ+x.succ=x+(x+1)+1 by omega, fib_add, luc_succ]
    ring

lemma s6 (k : ℕ) : e (6*k) = 1 := by rw [show 6*k=2*(3*k) by omega,e_twice]
lemma s7 (k : ℕ) : e (7*k) = e k := by rw [show 7*k=6*k+k by omega,e_add,s6,one_mul]
lemma s8 (k : ℕ) : e (8*k) = 1 := by rw [show 8*k=2*(4*k) by omega,e_twice]
lemma s14 (k : ℕ) : e (14*k) = 1 := by rw [show 14*k=2*(7*k) by omega,e_twice]

private theorem pair_alg (x y z l b r s : ℚ) (p q : ℚ × ℚ)
    (hr : r*r=1)
    (h₁ : x*q.1 = b*l*p.2 - s*r*b*p.1)
    (h₂ : y*q.2 = z*q.1 + s*r*b*p.2) :
    (r*b) • (Block.act ⟨-s*y,r*l*y,-s*z,r*l*z+s*x⟩ p) = (x*y) • q := by
  apply Prod.ext <;> simp only [Block.act,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · linear_combination -y*h₁ + b*l*y*p.2*hr
  · linear_combination -z*h₁ - x*h₂ + b*l*z*p.2*hr

theorem stage_edge (m i : ℕ) (hm : 2 ∣ m) (u v : ℚ) :
    (orbit m).fib 7 (i+1) • (((orbit m).edge i).act (stage m i 0 u v)) =
      ((orbit m).fib 6 (i+1) * (orbit m).fib 8 (i+2)) • stage m (i+1) 0 u v := by
  simp only [Values.edge,orbit,s6,s7,s8,s14,one_mul]
  apply pair_alg _ _ _ _ _ _ (e i) _ _ (e_mul (m/2))
  · have h := row_first (6*m+i) (m/2) m (test u v)
    rw [show 6*m+i+(6*m+i+2*(m/2)+m)+2=(7*m+(i+1))+(7*m+(i+1)) by omega,
      fib_double,show 6*m+i+m+1=7*m+(i+1) by omega,
      show 6*m+i+(m/2)=6*m+(i+m/2) by omega, e_add (6*m), s6, one_mul, e_add] at h
    simp only [stage, Nat.add_zero, ← Nat.add_assoc]
    simpa only [← Nat.add_assoc] using h
  · have h := row_second (6*m+i) (m/2) m u v
    rw [show 6*m+i+2*(m/2)+m+2=8*m+(i+2) by omega,
      show 6*m+i+(6*m+i+2*(m/2)+m)+3=14*m+(2*i+3) by omega,
      show 6*m+i+2*(m/2)+1=7*m+(i+1) by omega,
      show 6*m+i+2*(m/2)+m+m/2=8*m+(i+m/2) by omega,e_add (8*m),s8,one_mul,e_add] at h
    simpa only [stage,Nat.add_zero,← Nat.add_assoc] using h

theorem stage_walk (m i : ℕ) (hm : 2 ∣ m) (u v : ℚ) :
    (orbit m).denProd i • (((orbit m).edges i).act (stage m 0 0 u v)) =
      (orbit m).numProd i • stage m i 0 u v := by
  induction i with
  | zero => simp [Values.denProd,Values.numProd,Values.edges]
  | succ i ih =>
    rw [Values.denProd,Values.edges,Block.act_mul,mul_smul,← Block.act_smul,ih,Block.act_smul,
      smul_comm,stage_edge m i hm,Values.numProd,← mul_smul,mul_comm (Values.numProd _ _)]

theorem stage_next (m k : ℕ) (hm : 2 ∣ m) (u v : ℚ) :
    (orbit m).Y (k+2) * (stage m 12 (k+1) u v).2 =
      (orbit m).Z (k+2) * (stage m 12 k u v).2 -
      (orbit m).B (k+2) * (stage m 12 k u v).1 := by
  have h := row_next (6*m+12) (m/2) (m+k) u v
  rw [show 6*m+12+2*(m/2)+(m+k)+2=8*m+(12+(k+2)) by omega,
      show 6*m+12+(6*m+12+2*(m/2)+(m+k))+2=14*m+(24+(k+2)) by omega,
      show 6*m+12+(m+k)+1=7*m+(11+(k+2)) by omega, e_add (6*m+12),
      show e (6*m+12)=1 by rw [e_add,s6]; norm_num [e]] at h
  simpa only [stage,Values.Y,Values.Z,Values.B,orbit,s8,s14,s7,one_mul,
    show k+2-1=k+1 by omega, show m+k+2=m+k+1+1 by omega, ← Nat.add_assoc] using h

theorem stage_advance (m k : ℕ) (hm : 2 ∣ m) (u v : ℚ) :
    ((orbit m).advance (k+2)).act (stage m 12 k u v) =
      (orbit m).Y (k+2) • stage m 12 (k+1) u v := by
  apply Prod.ext <;> simp only [Values.advance,Block.act,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · simp [stage, Nat.add_assoc]
  · rw [stage_next _ _ hm]; ring

end FibFrame
