module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped PowerSeries BigOperators

namespace Thin

variable {K : Type*} [NormedField K]

noncomputable def jetEval (p : K⟦X⟧) (x : K) : K :=
  ∑' i : ℕ, PowerSeries.coeff i p*x^i

def JetSummable (p : K⟦X⟧) (x : K) : Prop :=
  Summable fun i : ℕ => ‖PowerSeries.coeff i p*x^i‖

theorem jet_summable_of_geometric {p : K⟦X⟧} {x : K} {M R : ℝ}
    (hR : 0 ≤ R) (hp : ∀ i, ‖PowerSeries.coeff i p‖ ≤ M*R^i)
    (hx : R*‖x‖ < 1) : JetSummable p x := by
  have hgeom := summable_geometric_of_lt_one (mul_nonneg hR (norm_nonneg x)) hx
  refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_) (hgeom.mul_left M)
  rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hp i) (pow_nonneg (norm_nonneg x) _)

theorem jetEval_add [CompleteSpace K] {p q : K⟦X⟧} {x : K}
    (hp : JetSummable p x) (hq : JetSummable q x) :
    jetEval (p+q) x = jetEval p x + jetEval q x := by
  simp only [jetEval, map_add, add_mul]
  exact hp.of_norm.tsum_add hq.of_norm

theorem jetEval_sub [CompleteSpace K] {p q : K⟦X⟧} {x : K}
    (hp : JetSummable p x) (hq : JetSummable q x) :
    jetEval (p-q) x = jetEval p x - jetEval q x := by
  simp only [jetEval, map_sub, sub_mul]
  exact hp.of_norm.tsum_sub hq.of_norm

theorem jetTerm_mul (p q : K⟦X⟧) (x : K) (n : ℕ) :
    PowerSeries.coeff n (p*q)*x^n = ∑ i ∈ Finset.antidiagonal n,
      (PowerSeries.coeff i.1 p*x^i.1)*(PowerSeries.coeff i.2 q*x^i.2) := by
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  nth_rw 1 [← Finset.mem_antidiagonal.mp hi]
  rw [pow_add]
  ring

theorem jet_summable_mul {p q : K⟦X⟧} {x : K}
    (hp : JetSummable p x) (hq : JetSummable q x) : JetSummable (p*q) x := by
  have h := summable_norm_sum_mul_antidiagonal_of_summable_norm
    (f := fun i => PowerSeries.coeff i p*x^i)
    (g := fun i => PowerSeries.coeff i q*x^i) hp hq
  simpa only [JetSummable, jetTerm_mul] using h

theorem jet_summable_add {p q : K⟦X⟧} {x : K}
    (hp : JetSummable p x) (hq : JetSummable q x) : JetSummable (p+q) x := by
  unfold JetSummable at *
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) (hp.add hq)
  simpa only [map_add, add_mul] using
    norm_add_le (PowerSeries.coeff i p*x^i) (PowerSeries.coeff i q*x^i)

theorem jetEval_mul [CompleteSpace K] {p q : K⟦X⟧} {x : K}
    (hp : JetSummable p x) (hq : JetSummable q x) :
    jetEval (p*q) x = jetEval p x * jetEval q x := by
  simp only [jetEval, jetTerm_mul]
  exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hp hq).symm

theorem jetEval_rescale (q : K) (p : K⟦X⟧) (x : K) :
    jetEval (PowerSeries.rescale q p) x = jetEval p (q*x) := by
  unfold jetEval
  apply tsum_congr
  intro n
  rw [PowerSeries.coeff_rescale, mul_pow]
  ring

@[simp] theorem jetEval_zero (x : K) : jetEval (0 : K⟦X⟧) x = 0 := by simp [jetEval]

theorem jetEval_polynomial (p : Polynomial K) (x : K) :
    jetEval (p : K⟦X⟧) x = p.eval x := by
  rw [jetEval, tsum_eq_sum (s := Finset.range (p.natDegree+1)), Polynomial.eval_eq_sum_range]
  · simp only [Polynomial.coeff_coe]
  · intro i hi
    rw [Finset.mem_range, not_lt] at hi
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

theorem jet_summable_rescale (q : K) {p : K⟦X⟧} {x : K}
    (hp : JetSummable p (q*x)) : JetSummable (PowerSeries.rescale q p) x := by
  unfold JetSummable at *
  have he : (fun i : ℕ => ‖PowerSeries.coeff i (PowerSeries.rescale q p)*x^i‖) =
      fun i : ℕ => ‖PowerSeries.coeff i p*(q*x)^i‖ := by
    funext i
    rw [PowerSeries.coeff_rescale, mul_pow]
    congr 1
    ring
  rw [he]
  exact hp

theorem jet_summable_polynomial (p : Polynomial K) (x : K) :
    JetSummable (p : K⟦X⟧) x := by
  unfold JetSummable
  apply summable_of_ne_finset_zero (s := Finset.range (p.natDegree+1))
  intro i hi
  rw [Finset.mem_range, not_lt] at hi
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
    zero_mul, norm_zero]

/-- A zero of order J gives a geometric evaluation tail, with no
convergence assumption outside the displayed disk. -/
theorem jetEval_tail [CompleteSpace K] {p : K⟦X⟧} {x : K} {M R : ℝ} {J : ℕ}
    (_hM : 0 ≤ M) (hR : 0 ≤ R) (hp : ∀ i, ‖PowerSeries.coeff i p‖ ≤ M*R^i)
    (hzero : ∀ i < J, PowerSeries.coeff i p = 0)
    (hx : R*‖x‖ < 1) :
    ‖jetEval p x‖ ≤ M*(R*‖x‖)^J / (1-R*‖x‖) := by
  let f (i : ℕ) := PowerSeries.coeff i p*x^i
  let r := R*‖x‖
  have hr : 0 ≤ r := mul_nonneg hR (norm_nonneg _)
  have hf : Summable (fun i => ‖f i‖) := jet_summable_of_geometric hR hp hx
  have hbound (i : ℕ) : ‖f i‖ ≤ M*r^i := by
    dsimp [r, f]
    rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hp i) (pow_nonneg (norm_nonneg x) _)
  have hshiftnorm : Summable (fun i => ‖f (i+J)‖) := (summable_nat_add_iff J).mpr hf
  have hfirst : ∑ i ∈ Finset.range J, f i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    simp [f, hzero i hi]
  have hs : jetEval p x = ∑' i : ℕ, f (i+J) := by
    unfold jetEval
    change ∑' i, f i = _
    rw [← hf.of_norm.sum_add_tsum_nat_add J, hfirst, zero_add]
  rw [hs]
  apply (norm_tsum_le_tsum_norm hshiftnorm).trans
  have hg := summable_geometric_of_lt_one hr hx
  have hg' := hg.mul_left (M*r^J)
  calc
    _ ≤ ∑' i : ℕ, (M*r^J)*r^i := hshiftnorm.tsum_le_tsum (fun i => by
      simpa only [pow_add, mul_comm (r^i) (r^J), mul_assoc] using hbound (i+J)) hg'
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr hx, div_eq_mul_inv]

end Thin
