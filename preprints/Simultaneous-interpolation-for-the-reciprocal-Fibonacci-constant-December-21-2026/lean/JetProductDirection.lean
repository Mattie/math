module

public import JetProductCore
public import JetDirection

@[expose] public section

namespace Thin

variable {K : Type*} [NormedField K]

private theorem defect_not_larger_than_linear {A C s : ℝ}
    (hs : 0 ≤ s) (hcut : 4*(A+C) ≤ A*s) :
    Real.exp (-A*s^2/4+C*s) ≤ Real.exp (-A*s) := by
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right hcut hs
  linarith only [h]

theorem reverse_product_direction_bound
    (ι : ℝ →+* K) (hι : ∀ r : ℝ, ‖ι r‖ = |r|)
    (a b c d p : ℕ → K) (n : ℕ) (s A B C K₀ P δ M : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hδ : 0 < δ) (hM : 1 ≤ M)
    (hMK : 2*K₀ ≤ M) (hMP : (P+K₀*B)/δ ≤ M)
    (hS : ∀ i < n, 0 ≤ s-2*i ∧ 4*(A+C) ≤ A*(s-2*i))
    (hEntry : ∀ i < n, ‖a i‖ ≤ K₀ ∧ ‖b i‖ ≤ K₀ ∧ ‖c i‖ ≤ K₀ ∧ ‖d i‖ ≤ K₀)
    (hDet : ∀ i < n, ‖a i*d i-b i*c i‖ ≤ P*Real.exp (-A*(s-2*i)))
    (hDen : ∀ i < n, δ ≤ ‖d i-b i*p (i+1)‖)
    (hRes : ∀ i < n, ‖c i+d i*p i-(a i+b i*p i)*p (i+1)‖ ≤
      B*Real.exp (-A*(s-2*i)^2/4+C*(s-2*i))) :
    ‖jetIterate (fun i => jetMatrixAction (d i) (-b i) (-c i) (a i)) 0 n (-p 0,1)‖ ≤
      (2*M)^n *
        max (Real.exp (A*(s-2*n)^2/4)*‖((-p n,1) : K × K)‖) (B*Real.exp (C*s)) *
          Real.exp (-A*s^2/4) := by
  let T (i : ℕ) := jetMatrixAction (d i) (-b i) (-c i) (a i)
  let u (i : ℕ) : K × K := (-p i,1)
  let α (i : ℕ) := a i+b i*p i
  let R (i : ℕ) := c i+d i*p i-(a i+b i*p i)*p (i+1)
  let e (i : ℕ) : K × K := (-R i,0)
  refine jetIterate_quadratic_prefix ι hι T u e α A B C M s hA hB hC hM n ?_ ?_ ?_ ?_
  · intro i hi v
    obtain ⟨ha, hb, hc, hd⟩ := hEntry i hi
    refine (jetMatrixAction_norm (d i) (-b i) (-c i) (a i) K₀ hd
      (by simpa only [norm_neg] using hb) (by simpa only [norm_neg] using hc) ha v).trans ?_
    exact mul_le_mul_of_nonneg_right hMK (norm_nonneg _)
  · intro i _
    exact reverse_jet_action (a i) (b i) (c i) (d i) (p i) (p (i+1))
  · intro i hi
    obtain ⟨hs₀, hcut⟩ := hS i hi
    have hz : ‖R i‖ ≤ B*Real.exp (-A*(s-2*i)) :=
      (hRes i hi).trans (mul_le_mul_of_nonneg_left (defect_not_larger_than_linear hs₀ hcut) hB)
    have h := jet_direction_scalar hδ (hDen i hi) (hDet i hi) (hEntry i hi).2.1 hz
    change ‖α i‖ ≤ _
    refine h.trans ?_
    calc
      _ = ((P+K₀*B)/δ)*Real.exp (-A*(s-2*i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hMP (Real.exp_pos _).le
  · intro i hi
    exact reverse_jet_defect_norm.trans_le (hRes i hi)

theorem forward_product_direction_bound
    (ι : ℝ →+* K) (hι : ∀ r : ℝ, ‖ι r‖ = |r|)
    (a b c d p : ℕ → K) (n : ℕ) (s A B C K₀ P δ M : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hδ : 0 < δ) (hM : 1 ≤ M)
    (hMK : 2*K₀ ≤ M) (hMP : (P+K₀*B)/δ ≤ M)
    (hS : ∀ i < n, 0 ≤ s-2*i ∧ 4*(A+C) ≤ A*(s-2*i))
    (hEntry : ∀ i < n, ‖a i‖ ≤ K₀ ∧ ‖b i‖ ≤ K₀ ∧ ‖c i‖ ≤ K₀ ∧ ‖d i‖ ≤ K₀)
    (hDet : ∀ i < n, ‖a i*d i-b i*c i‖ ≤ P*Real.exp (-A*(s-2*i)))
    (hDen : ∀ i < n, δ ≤ ‖d i+c i*p (i+1)‖)
    (hRes : ∀ i < n, ‖-b i+d i*p i-(a i-c i*p i)*p (i+1)‖ ≤
      B*Real.exp (-A*(s-2*i)^2/4+C*(s-2*i))) :
    ‖jetIterate (fun i => jetMatrixAction (a i) (b i) (c i) (d i)) 0 n (1,-p 0)‖ ≤
      (2*M)^n *
        max (Real.exp (A*(s-2*n)^2/4)*‖((1,-p n) : K × K)‖) (B*Real.exp (C*s)) *
          Real.exp (-A*s^2/4) := by
  let T (i : ℕ) := jetMatrixAction (a i) (b i) (c i) (d i)
  let u (i : ℕ) : K × K := (1,-p i)
  let α (i : ℕ) := a i-c i*p i
  let R (i : ℕ) := -b i+d i*p i-(a i-c i*p i)*p (i+1)
  let e (i : ℕ) : K × K := (0,-R i)
  refine jetIterate_quadratic_prefix ι hι T u e α A B C M s hA hB hC hM n ?_ ?_ ?_ ?_
  · intro i hi v
    obtain ⟨ha, hb, hc, hd⟩ := hEntry i hi
    exact (jetMatrixAction_norm (a i) (b i) (c i) (d i) K₀ ha hb hc hd v).trans
      (mul_le_mul_of_nonneg_right hMK (norm_nonneg _))
  · intro i _
    exact forward_jet_action (a i) (b i) (c i) (d i) (p i) (p (i+1))
  · intro i hi
    obtain ⟨hs₀, hcut⟩ := hS i hi
    have hz : ‖R i‖ ≤ B*Real.exp (-A*(s-2*i)) :=
      (hRes i hi).trans (mul_le_mul_of_nonneg_left (defect_not_larger_than_linear hs₀ hcut) hB)
    have hdet' : ‖a i*d i-(-c i)*(-b i)‖ ≤ P*Real.exp (-A*(s-2*i)) := by
      rw [show a i*d i-(-c i)*(-b i) = a i*d i-b i*c i by ring]
      exact hDet i hi
    have h := jet_direction_scalar (a := a i) (b := -c i) (c := -b i)
      (d := d i) (p := p i) (p' := p (i+1)) hδ
      (by simpa only [neg_mul, sub_neg_eq_add] using hDen i hi)
      hdet' (by simpa only [norm_neg] using (hEntry i hi).2.2.1)
      (by simpa only [neg_mul, ← sub_eq_add_neg, R] using hz)
    change ‖α i‖ ≤ _
    refine (by simpa only [neg_mul, ← sub_eq_add_neg, α] using h : ‖α i‖ ≤ _).trans ?_
    calc
      _ = ((P+K₀*B)/δ)*Real.exp (-A*(s-2*i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hMP (Real.exp_pos _).le
  · intro i hi
    exact forward_jet_defect_norm.trans_le (hRes i hi)

end Thin
