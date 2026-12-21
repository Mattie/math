module

public import Walk

@[expose] public section

set_option autoImplicit false
open MeasureScout
noncomputable section
namespace FibFrame
variable {K : Type*} [Field K] [CharZero K]

def delta (α : K) : K := 2*α-1
def tau (α : K) : K := -α^2
def point (α : K) (m : ℕ) := (tau α)^(m/2)
def chart (α z : K) : Values K where
  fib := fun i j => (α^j * z^i - (1-α)^j * z⁻¹^i) / delta α
  lucas := fun i j => α^j * z^i + (1-α)^j * z⁻¹^i

variable {α : K}

omit [CharZero K] in
theorem beta_sq (hα : α^2=α+1) : (1-α)^2 = (1-α)+1 := by linear_combination hα

omit [CharZero K] in
theorem pair_mul (hα : α^2=α+1) : α*(1-α) = -1 := by linear_combination -hα

omit [CharZero K] in
theorem delta_sq (hα : α^2=α+1) : (delta α)^2 = 5 := by
  unfold delta; linear_combination 4 * hα

theorem delta_ne (hα : α^2=α+1) : delta α ≠ 0 := by
  intro hz
  have he := delta_sq hα
  rw [hz] at he
  norm_num at he

omit [CharZero K] in
theorem alpha_ne (hα : α^2=α+1) : α ≠ 0 :=
  left_ne_zero_of_mul ((pair_mul hα).trans_ne (neg_ne_zero.mpr one_ne_zero))

omit [CharZero K] in
theorem tau_ne (hα : α^2=α+1) : tau α ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (alpha_ne hα))

omit [CharZero K] in
theorem point_ne (hα : α^2=α+1) (m : ℕ) : point α m ≠ 0 := pow_ne_zero _ (tau_ne hα)

omit [CharZero K] in
theorem point_next (α : K) (m : ℕ) : point α (m+2) = tau α * point α m := by
  rw [point,point,show (m+2)/2=m/2+1 by omega,pow_succ']

omit [CharZero K] in
theorem point_inv (hα : α^2=α+1) (m : ℕ) : (point α m)⁻¹ = point (1-α) m := by
  have ht : (tau α)⁻¹ = tau (1-α) := by
    apply inv_eq_of_mul_eq_one_right
    rw [tau,tau,neg_mul_neg,← mul_pow,pair_mul hα]
    norm_num
  rw [point,point,← inv_pow,ht]

omit [CharZero K] in
theorem point_power (α : K) (m i : ℕ) (hm : 2 ∣ m) :
    (point α m)^i = (-1:K)^(i*(m/2)) * α^(i*m) := by
  rw [point,tau,← pow_mul,mul_comm (m/2),neg_pow, ← pow_mul,
    show 2*(i*(m/2))=i*m by rw [mul_left_comm, Nat.mul_div_cancel' hm]]

theorem binet (hα : α^2=α+1) (n : ℕ) :
    (F n:K) * delta α = α^n - (1-α)^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [F]
  | one => simp [F,delta]; ring
  | more n h₀ h₁ =>
    rw [Fsucc,Rat.cast_add,add_mul,h₀,h₁,pow_add α n 2,pow_add (1-α) n 2,hα,beta_sq hα,
      pow_succ,pow_succ]
    ring

theorem luc_binet (hα : α^2=α+1) (n : ℕ) :
    (luc n:K) = α^n + (1-α)^n := by
  unfold luc
  push_cast
  apply mul_right_cancel₀ (delta_ne hα)
  rw [sub_mul,mul_assoc,binet hα,binet hα,pow_succ,pow_succ,delta]
  ring

theorem chart_fib (hα : α^2=α+1) (m i j : ℕ) (hm : 2 ∣ m) :
    (chart α (point α m)).fib i j = ((orbit m).fib i j : K) := by
  simp only [chart,orbit,point_inv hα,point_power _ _ _ hm,Rat.cast_mul,e,
    Rat.cast_pow,Rat.cast_neg,Rat.cast_one]
  apply (div_eq_iff (delta_ne hα)).mpr
  rw [mul_assoc,binet hα,pow_add α (i*m),pow_add (1-α) (i*m)]
  ring

theorem chart_luc (hα : α^2=α+1) (m i j : ℕ) (hm : 2 ∣ m) :
    (chart α (point α m)).lucas i j = ((orbit m).lucas i j : K) := by
  simp only [chart,orbit,point_inv hα,point_power _ _ _ hm,Rat.cast_mul,e,
    Rat.cast_pow,Rat.cast_neg,Rat.cast_one,luc_binet hα]
  rw [pow_add α (i*m),pow_add (1-α) (i*m)]
  ring

theorem chart_orbit (hα : α^2=α+1) (m : ℕ) (hm : 2 ∣ m) :
    chart α (point α m) = (orbit m).map (Rat.castHom K) := by
  unfold chart Values.map
  congr 1
  · exact funext fun i => funext fun j => chart_fib hα m i j hm
  · exact funext fun i => funext fun j => chart_luc hα m i j hm

end FibFrame
