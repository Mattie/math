module

public import StarAlignTelescope

@[expose] public section

set_option autoImplicit false

open Finset MeasureScout

noncomputable section

namespace FibFrame

private theorem starAlign_det_prod_lt (s : Finset ℕ) {j : ℕ} (h : ∀ k ∈ s, k < j) :
    (∏ k ∈ s, det k j) = (∏ k ∈ s, e k) * (∏ k ∈ s, |det k j|) := by
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun k hk => ?_
  rw [det_abs (h k hk), det_pos_gap (h k hk).le]
  rfl

private theorem starAlign_inv_prod_e (s : Finset ℕ) : (∏ k ∈ s, e k)⁻¹ = ∏ k ∈ s, e k := by
  have h : (∏ k ∈ s, e k) * (∏ k ∈ s, e k) = 1 := by
    rw [← prod_mul_distrib]
    simp
  exact (eq_inv_of_mul_eq_one_left h).symm

def starAlign_sign (a h t r : ℕ) : ℚ :=
  (e (a+2*h+t+(a+1+r)))^h * (∏ k ∈ Ioc (a+2*h+t) (a+2*h+t+a), e k) *
    (∏ k ∈ range (a+2*h+1), e k)

theorem starAlign_term_sign (a h t r : ℕ) :
    term a h t r = starAlign_sign a h t r * |term a h t r| := by
  have ht := row_moment a h t (a+1+r) (by omega)
  change term a h t r = _ at ht
  have habs := congrArg abs ht
  simp only [hom, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_prod,
    abs_of_nonneg (show 0 ≤ facF (a+2*h) from Nat.cast_nonneg _),
    abs_of_nonneg (show 0 ≤ facF a from Nat.cast_nonneg _)] at habs
  rw [habs, ht, starAlign_sign, hom]
  rw [starAlign_det_prod_lt _ (fun k hk => by have := (mem_Ioc.mp hk).2; omega),
    starAlign_det_prod_lt _ (fun k hk => by have := mem_range.mp hk; omega)]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, starAlign_inv_prod_e]
  unfold e
  ring

theorem starAlign_signed_ratio (a h t r : ℕ) :
    term a h t (r+1) = (e h) * term a h t r *
      (F (a+r+1) / F (r+1) * (F (a+t+r+1) / F (a+2*h+t+(a+1+r)+1))) := by
  let w := F (a+r+1) / F (r+1) * (F (a+t+r+1) / F (a+2*h+t+(a+1+r)+1))
  change term a h t (r+1) = e h * term a h t r * w
  calc
    term a h t (r+1) = starAlign_sign a h t (r+1) * |term a h t (r+1)| :=
      starAlign_term_sign _ _ _ _
    _ = starAlign_sign a h t (r+1) * (|term a h t r| * w) := by rw [term_ratio]
    _ = e h * (starAlign_sign a h t r * |term a h t r|) * w := by
      unfold starAlign_sign
      rw [show a+2*h+t+(a+1+(r+1)) = (a+2*h+t+(a+1+r))+1 by omega, e_add, mul_pow]
      norm_num only [show e 1 = -1 by norm_num [e]]
      unfold e
      ring
    _ = e h * term a h t r * w := by rw [← starAlign_term_sign]

private theorem starAlign_prod_e (L a : ℕ) :
    (∏ k ∈ Ioc L (L+a), e k) = e (L+1)^a * (∏ k ∈ range a, e k) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show L+(a+1) = L+a+1 by omega, prod_Ioc_succ_top (Nat.le_add_right L a),
      ih, prod_range_succ, show e (L+a+1) = e (L+1)*e a by rw [← e_add]; congr 1; omega,
      pow_succ]
    ring

theorem starAlign_first_pair (a h t : ℕ) (ha : Even a) :
    term a h (t+1) 0 = e h * term a h t 0 *
      (F (a+t+1) / F (a+2*h+t+(a+1)+1)) := by
  have hs : starAlign_sign a h (t+1) 0 = e h * starAlign_sign a h t 0 := by
    unfold starAlign_sign
    rw [starAlign_prod_e, starAlign_prod_e]
    rw [show e (a+2*h+(t+1)+(a+1+0)) = e (a+2*h+t+(a+1+0))*e 1 by rw [← e_add]; congr 1; omega,
      show e (a+2*h+(t+1)+1) = e (a+2*h+t+1)*e 1 by rw [← e_add]; congr 1,
      mul_pow, mul_pow]
    have h₁ : e 1 ^ a = 1 := by obtain ⟨n, hn⟩ := ha; rw [hn, ← two_mul, e_even]
    rw [h₁, mul_one]
    norm_num only [show e 1 = -1 by norm_num [e]]
    unfold e
    ring
  have hp : lead a h (t+1) = lead a h t * (F (a+t+1) / F (a+2*h+t+(a+1)+1)) := by
    unfold lead
    rw [show a+(t+1) = a+t+1 by omega,
      show a+2*h+(t+1)+(a+1) = a+2*h+t+(a+1)+1 by omega, fac_step (a+t), fac_step (a+2*h+t+(a+1))]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  nth_rw 1 [starAlign_term_sign]
  rw [lead_term, hs, hp, ← lead_term a h t]
  linear_combination -(e h * (F (a+t+1) / F (a+2*h+t+(a+1)+1))) * starAlign_term_sign a h t 0


end FibFrame
