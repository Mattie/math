module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Thin

variable {F E : Type*} [NormedField F] [NormedAddCommGroup E] [NormedSpace F E]

/-- Apply the consecutive linear actions starting at index i to a row. -/
def jetIterate (T : ℕ → E →ₗ[F] E) (i : ℕ) : ℕ → E →ₗ[F] E
  | 0 => LinearMap.id
  | n+1 => (jetIterate T (i+1) n).comp (T i)

theorem jetIterate_norm (T : ℕ → E →ₗ[F] E) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ i v, ‖T i v‖ ≤ M*‖v‖) (i n : ℕ) (v : E) :
    ‖jetIterate T i n v‖ ≤ M^n*‖v‖ := by
  induction n generalizing i v with
  | zero => simp [jetIterate]
  | succ n ih =>
    change ‖jetIterate T (i+1) n (T i v)‖ ≤ M^(n+1)*‖v‖
    calc
      _ ≤ M^n*‖T i v‖ := ih _ _
      _ ≤ M^n*(M*‖v‖) := mul_le_mul_of_nonneg_left (hT i v) (pow_nonneg hM _)
      _ = _ := by rw [pow_succ]; ring

/-- A bounded scalar recurrence with additive defects gives an explicit
bound on the iterate. Only the final direction needs a norm bound. -/
theorem jetIterate_defect (T : ℕ → E →ₗ[F] E) (u e : ℕ → E) (α : ℕ → F)
    (M B U : ℝ) (hM : 1 ≤ M) (_hB : 0 ≤ B) (hU : 0 ≤ U)
    (hT : ∀ i v, ‖T i v‖ ≤ M*‖v‖) (i n : ℕ)
    (hterm : ‖u (i+n)‖ ≤ U)
    (hRec : ∀ j, i ≤ j → j < i+n →
      T j (u j) = α j • u (j+1)+e j)
    (hα : ∀ j, i ≤ j → j < i+n → ‖α j‖ ≤ M)
    (he : ∀ j, i ≤ j → j < i+n → ‖e j‖ ≤ B) :
    ‖jetIterate T i n (u i)‖ ≤ (2*M)^n*max U B := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hMax : 0 ≤ max U B := hU.trans (le_max_left _ _)
  induction n generalizing i with
  | zero =>
    simpa only [jetIterate, LinearMap.id_apply, pow_zero, one_mul] using
      (by simpa using hterm : ‖u i‖ ≤ U).trans (le_max_left U B)
  | succ n ih =>
    have hrNi : i+1+n = i+(n+1) := by omega
    have hi : i < i+(n+1) := by omega
    have htail : ‖jetIterate T (i+1) n (u (i+1))‖ ≤ (2*M)^n*max U B := by
      exact ih (i+1) (by simpa only [hrNi] using hterm)
        (fun j hj hj' => hRec j (by omega) (by omega))
        (fun j hj hj' => hα j (by omega) (by omega))
        (fun j hj hj' => he j (by omega) (by omega))
    change ‖jetIterate T (i+1) n (T i (u i))‖ ≤ _
    rw [hRec i le_rfl hi, map_add, map_smul]
    have hm : 0 ≤ (2*M)^n*max U B := mul_nonneg (pow_nonneg (by positivity) _) hMax
    have heTail := jetIterate_norm T M hM0 hT (i+1) n (e i)
    have heB : ‖jetIterate T (i+1) n (e i)‖ ≤ (2*M)^n*max U B := by
      calc
        _ ≤ M^n*‖e i‖ := heTail
        _ ≤ M^n*max U B := mul_le_mul_of_nonneg_left
          ((he i le_rfl hi).trans (le_max_right _ _)) (pow_nonneg hM0 _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM0 (by linarith) _) hMax
    calc
      _ ≤ ‖α i • jetIterate T (i+1) n (u (i+1))‖ + ‖jetIterate T (i+1) n (e i)‖ :=
        norm_add_le .. 
      _ ≤ M*((2*M)^n*max U B)+(2*M)^n*max U B := by
        rw [norm_smul]
        exact add_le_add (mul_le_mul (hα i le_rfl hi) htail (norm_nonneg _) hM0) heB
      _ ≤ (2*M)*((2*M)^n*max U B) := by nlinarith only [mul_nonneg (sub_nonneg.mpr hM) hm]
      _ = _ := by rw [pow_succ]; ring

/-- Quadratic weights telescope for a progression whose log radius
decreases by two each step. The terminal row is left explicit so a
bounded annulus can be handled independently. -/
theorem jetIterate_quadratic (ι : ℝ →+* F) (hι : ∀ r : ℝ, ‖ι r‖ = |r|)
    (T : ℕ → E →ₗ[F] E) (u e : ℕ → E) (α : ℕ → F)
    (A B C M s : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hM : 1 ≤ M)
    (hT : ∀ i v, ‖T i v‖ ≤ M*‖v‖) (n : ℕ)
    (hRec : ∀ i < n, T i (u i) = α i • u (i+1)+e i)
    (hα : ∀ i < n, ‖α i‖ ≤ M*Real.exp (-A*(s-2*i)))
    (he : ∀ i < n, ‖e i‖ ≤ B*Real.exp (-A*(s-2*i)^2/4+C*(s-2*i))) :
    ‖jetIterate T 0 n (u 0)‖ ≤
      (2*M)^n * max (Real.exp (A*(s-2*n)^2/4)*‖u n‖) (B*Real.exp (C*s)) *
        Real.exp (-A*s^2/4) := by
  let v (i : ℕ) := A*(s-2*i)^2/4
  let w (i : ℕ) := Real.exp (v i)
  let U (i : ℕ) := ι (w i) • u i
  let E' (i : ℕ) := ι (w i) • e i
  let alphaScaled (i : ℕ) := α i * ι (Real.exp (v i-v (i+1)))
  have hW (i : ℕ) : 0 < w i := Real.exp_pos _
  have hRec' (i : ℕ) (hi : i < n) : T i (U i) = alphaScaled i • U (i+1)+E' i := by
    change T i (ι (w i) • u i) =
      (α i * ι (Real.exp (v i-v (i+1)))) • (ι (w (i+1)) • u (i+1))+ι (w i) • e i
    rw [map_smul, hRec i hi, smul_add, smul_smul, smul_smul]
    have hh : Real.exp (v i-v (i+1)) * w (i+1) = w i := by
      dsimp [w]
      rw [← Real.exp_add, sub_add_cancel]
    rw [mul_assoc, ← map_mul, hh, mul_comm (α i)]
  have hα' (i : ℕ) (hi : i < n) : ‖alphaScaled i‖ ≤ M := by
    change ‖α i * ι (Real.exp (v i-v (i+1)))‖ ≤ M
    rw [norm_mul, hι, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_right (hα i hi) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    have hh : -A*(s-2*(i : ℝ))+(v i-v (i+1)) = -A := by
      dsimp [v]
      push_cast
      ring
    rw [hh]
    exact mul_le_of_le_one_right (zero_le_one.trans hM) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hA))
  have he' (i : ℕ) (hi : i < n) : ‖E' i‖ ≤ B*Real.exp (C*s) := by
    change ‖ι (w i) • e i‖ ≤ _
    rw [norm_smul, hι, abs_of_pos (hW i)]
    calc
      _ ≤ w i * (B*Real.exp (-A*(s-2*i)^2/4+C*(s-2*i))) :=
        mul_le_mul_of_nonneg_left (he i hi) (hW i).le
      _ = B*Real.exp (C*(s-2*i)) := by
        dsimp [w,v]
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by have := Nat.cast_nonneg (α := ℝ) i; linarith) hC)) hB
  have hTerm : ‖U (0+n)‖ ≤ w n*‖u n‖ := by
    simp only [zero_add, U, norm_smul, hι, abs_of_pos (hW n), le_refl]
  have hBound := jetIterate_defect T U E' alphaScaled M (B*Real.exp (C*s)) (w n*‖u n‖)
    hM (by positivity) (mul_nonneg (hW n).le (norm_nonneg _)) hT 0 n hTerm
    (fun i _ hi => hRec' i (by simpa using hi))
    (fun i _ hi => hα' i (by simpa using hi))
    (fun i _ hi => he' i (by simpa using hi))
  change ‖jetIterate T 0 n (ι (w 0) • u 0)‖ ≤ _ at hBound
  rw [map_smul, norm_smul, hι, abs_of_pos (hW 0), mul_comm (w 0)] at hBound
  have hOut := (le_div_iff₀ (hW 0)).mpr hBound
  rw [div_eq_mul_inv] at hOut
  simpa only [w, v, Nat.cast_zero, mul_zero, sub_zero, ← Real.exp_neg, neg_div,
    neg_mul] using hOut

end Thin
