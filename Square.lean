module

public import Perturb
public import Targets

@[expose] public section

namespace Multiplicity
open PowerSeries
variable {K : Type*} [NormedField K]

theorem euler_add (f g : PowerSeries K) : euler (f+g) = euler f + euler g := by
  simp [euler, mul_add]

theorem euler_mul (f g : PowerSeries K) :
    euler (f*g) = euler f * g + f * euler g := by
  unfold euler
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem wr3 (g f : PowerSeries K) :
    X^3 * wr ![1,g,f] = euler g * euler (euler f) - euler (euler g) * euler f := by
  simp [wr, Matrix.det_fin_three, euler, Derivation.leibniz, smul_eq_mul]
  ring

noncomputable def lo (b u : ℕ) (a : K) := term b (1:K) + term u a
noncomputable def hi (H b u q : ℕ) (a : K) :=
  term (H+b) ((b:K)/(H+b : ℕ)) + term q (1:K) + term (H+u) (a*u/(H+u:ℕ))

variable [CharZero K]

theorem hi_deriv (H b u q : ℕ) (a : K) (hH : 0 < H) :
    euler (hi H b u q a) = term q (q:K) + term H (1:K) * euler (lo b u a) := by
  have hb : ((H+b:ℕ):K) ≠ 0 := by exact_mod_cast (show H+b ≠ 0 by omega)
  have hu : ((H+u:ℕ):K) ≠ 0 := by exact_mod_cast (show H+u ≠ 0 by omega)
  unfold hi lo
  rw [euler_add, euler_add, euler_add, euler_term, euler_term, euler_term,
    euler_term, euler_term, div_mul_cancel₀ _ hb, div_mul_cancel₀ _ hu, mul_add,
    term_mul, term_mul, one_mul, one_mul, one_mul, one_mul, add_comm (term (H+b) _), add_assoc]

omit [CharZero K] in
theorem term_sub (i : ℕ) (a b : K) : term i a - term i b = term i (a-b) := by
  rw [term, term, term, map_sub, mul_sub]

theorem square_wr (H b u q : ℕ) (a : K) (hH : 0 < H) :
    X^3 * wr ![1,lo b u a,hi H b u q a] =
      term (q+u) (q*(a*u)*(q-u:K)) +
        (term (q+b) ((q:K)*b*(q-b:K)) + term H (H:K) * (euler (lo b u a))^2) := by
  rw [wr3, hi_deriv _ _ _ _ _ hH, euler_add, euler_mul, euler_term, euler_term, one_mul]
  have aux : euler (lo b u a) * term q ((q:K)*q) - euler (euler (lo b u a)) * term q (q:K) =
      term (q+u) (q*(a*u)*(q-u:K)) + term (q+b) ((q:K)*b*(q-b:K)) := by
    unfold lo
    rw [euler_add, euler_term, euler_term, one_mul, euler_add, euler_term, euler_term,
        mul_comm _ (term q _), mul_comm _ (term q _), mul_add, mul_add, term_mul,
        term_mul, term_mul, term_mul, add_sub_add_comm, term_sub, term_sub, add_comm]
    congr 2 <;> ring
  rw [← add_assoc (term (q+u) _), ← aux]
  ring
end Multiplicity
