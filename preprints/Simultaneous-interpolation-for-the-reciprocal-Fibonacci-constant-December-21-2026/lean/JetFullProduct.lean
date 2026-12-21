module

public import JetSuffix
public import JetLaurent
public import JetFactorBounds

@[expose] public section

open scoped BigOperators

namespace Thin

variable {F E : Type*} [NormedField F] [NormedAddCommGroup E] [NormedSpace F E]

theorem jet_radius_full_bound {q x : F} {κ s : ℝ} {i : ℕ}
    (hκ : 0 ≤ κ) (hq : ‖q‖ = Real.exp (2*κ)) (hx : ‖x‖ = Real.exp (-κ*s))
    (hi : (i : ℝ) ≤ s/2+3) :
    ‖jetPoint q x i‖ ≤ Real.exp (6*κ) := by
  rw [jetPoint, norm_mul, norm_pow, hq, hx, ← Real.exp_natCast_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_right hi hκ
  linarith

/-- A uniform polynomial-coordinate prefix estimate extends to the complete
product and allows for the explicit centered Laurent normalization. -/
theorem jet_full_laurent_bound (T : F → E →ₗ[F] E) (u : F → ℝ → E)
    (q : F) (H : ℕ) {κ A S B C M : ℝ} (hκ : 0 ≤ κ) (_hA : 0 ≤ A)
    (hS : 2 ≤ S) (hB : 0 ≤ B) (hC : 0 ≤ C) (hM : 1 ≤ M)
    (hq : ‖q‖ = Real.exp (2*κ))
    (hT : ∀ x : F, ‖x‖ ≤ Real.exp (6*κ) → ∀ v, ‖T x v‖ ≤ M*‖v‖)
    (hPre : ∀ s ≥ S, ∀ x : F, ‖x‖ = Real.exp (-κ*s) →
      ‖jetIterate (fun i => T (jetPoint q x i)) 0 (jetStop s S) (u x s)‖ ≤
        B*Real.exp (-A*s^2/4+C*s)) :
    ∃ B' C' : ℝ, 0 ≤ B' ∧ 0 ≤ C' ∧ ∀ s ≥ S, ∀ x : F, ‖x‖ = Real.exp (-κ*s) →
      ∀ h : ℕ, s/2 ≤ (h : ℝ) → (h : ℝ) ≤ s/2+3 →
      (‖jetIterate (fun i => (jetPoint q x i)⁻¹^H • T (jetPoint q x i)) 0 h (u x s)‖ ≤
        B'*Real.exp (((H:ℝ)*κ-A)*s^2/4+C'*s)) ∧
      (∀ v : E, ‖jetIterate (fun i => (jetPoint q x i)⁻¹^H • T (jetPoint q x i)) 0 h v‖ ≤
        (M^3*Real.exp (3*((H:ℝ)*κ))) *
          Real.exp (((H:ℝ)*κ)*s^2/4+((Real.log M+(H:ℝ)*κ)/2)*s)*‖v‖) := by
  let m := ⌈S/2+4⌉₊
  let K := (H:ℝ)*κ
  have hK : 0 ≤ K := by positivity
  let B' := M^m*B*Real.exp (3*K)
  let C' := C+K/2
  refine ⟨B',C',by positivity,by positivity,fun s hs x hx h hlo hhi => ?_⟩
  let T' (i : ℕ) := T (jetPoint q x i)
  let L (i : ℕ) := (jetPoint q x i)⁻¹^H • T'
      i
  have hh : jetStop s S ≤ h := by
    have hh' := (jetStop_bounds hs).1
    exact_mod_cast (show (jetStop s S : ℝ) ≤ (h : ℝ) by linarith)
  have hhm : h ≤ jetStop s S+m := by
    have hh' := jet_suffix_length hs (C := 3) hhi
    have hm := Nat.le_ceil (S/2+4)
    exact_mod_cast (show (h : ℝ) ≤ (jetStop s S : ℝ)+(m:ℝ) by linarith)
  have hnorm (i : ℕ) (hi : i < h) (v : E) : ‖T' i v‖ ≤ M*‖v‖ :=
    hT _ (jet_radius_full_bound hκ hq hx ((Nat.cast_le.mpr hi.le).trans hhi)) v
  have hup := jetIterate_extend_bound T' (u x s) hM
    (mul_nonneg hB (Real.exp_pos _).le) hh hhm
    (fun j _ hj => hnorm j (by simpa only [Nat.zero_add] using hj)) (hPre s hs x hx)
  have hrestore := jet_restore_laurent_bound T' q x κ s _ H h (u x s) hκ hq hx hup
  have hn (v : E) : ‖jetIterate T' 0 h v‖ ≤ M^h*‖v‖ := by
    let T₀ (i : ℕ) : E →ₗ[F] E := if i < h then T' i else 0
    have hT₀ (i : ℕ) (v : E) : ‖T₀ i v‖ ≤ M*‖v‖ := by
      by_cases hi : i < h
      · simpa only [T₀, ite_eq_left hi] using hnorm i hi v
      · simp only [T₀, ite_eq_right hi, LinearMap.zero_apply, norm_zero]
        positivity
    have heq : jetIterate T₀ 0 h = jetIterate T' 0 h :=
      jetIterate_congr_steps (fun j _ hj => by
        simp only [Nat.zero_add] at hj
        simp only [T₀, ite_eq_left hj])
    exact heq ▸ jetIterate_norm T₀ M (zero_le_one.trans hM) hT₀ 0 h v
  have hrestore' (v : E) := jet_restore_laurent_bound T' q x κ s _ H h v hκ hq hx (hn v)
  have hExp : Real.exp (K*(s^2/4+h)) ≤ Real.exp (K*(s^2/4+s/2+3)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hhi hK
    linarith
  have hexpM : M^h ≤ M^3*Real.exp (Real.log M*s/2) := by
    have hM0 : 0 < M := zero_lt_one.trans_le hM
    rw [← Real.exp_log hM0, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hhi (Real.log_nonneg hM)
    norm_num at *
    linarith
  constructor
  · refine hrestore.trans ((mul_le_mul_of_nonneg_left hExp (by positivity)).trans_eq ?_)
    dsimp [B', C']
    calc
      _ = (M^m*B)*(Real.exp (-A*s^2/4+C*s)*Real.exp (K*(s^2/4+s/2+3))) := by ring
      _ = (M^m*B)*(Real.exp (3*K)*Real.exp ((K-A)*s^2/4+(C+K/2)*s)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
      _ = _ := by dsimp [K]; ring
  · intro v
    refine (hrestore' v).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_right hexpM (norm_nonneg _)) hExp
      (Real.exp_pos _).le (by positivity)).trans_eq ?_)
    calc
      _ = (M^3*‖v‖)*(Real.exp (Real.log M*s/2)*Real.exp (K*(s^2/4+s/2+3))) := by ring
      _ = (M^3*‖v‖)*(Real.exp (3*K)*Real.exp (K*s^2/4+((Real.log M+K)/2)*s)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
      _ = _ := by dsimp [K]; ring

end Thin
