module

public import StrongOverlapLift

@[expose] public section

open scoped PowerSeries
open Finset Polynomial

namespace Thin

noncomputable def overlapGaussian (κ A L : ℝ) (i : ℕ) : ℝ :=
  Real.exp (A*(i:ℝ)-κ*(i:ℝ)^2/L)

theorem overlap_gaussian_step {κ A L : ℝ} (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hL : 0 < L)
    {i n : ℕ} (hin : i < n) (hni : (n:ℝ)-i ≤ L) :
    Real.exp (-2*κ*(i:ℝ))*overlapGaussian κ A L i ≤
      Real.exp (-A+κ*L)*overlapGaussian κ A L n := by
  have hni' : 1 ≤ (n:ℝ)-i := by
    have h : (i:ℝ)+1 ≤ n := by exact_mod_cast hin
    linarith
  simp only [overlapGaussian,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs := pow_le_pow_left₀ (show 0 ≤ (n:ℝ)-i by linarith) hni 2
  have hp := mul_nonneg (show 0 ≤ L-((n:ℝ)-i) by linarith) (Nat.cast_nonneg (α:=ℝ) i)
  have h : -2*(i:ℝ)*L+(n:ℝ)^2-(i:ℝ)^2 ≤ L^2 := by nlinarith only [hs,hp]
  have h' := mul_le_mul_of_nonneg_left h hκ
  have h'' := mul_le_mul_of_nonneg_left hni' (mul_nonneg hA hL.le)
  suffices hh : (-2*κ*(i:ℝ)+(A*i-κ*(i:ℝ)^2/L))*L ≤
      (-A+κ*L+(A*n-κ*(n:ℝ)^2/L))*L by
    by_contra! hc
    have hcc := mul_lt_mul_of_pos_right hc hL
    linarith only [hcc,hh]
  calc
    _ = (-2*κ*(i:ℝ)+A*i)*L-κ*(i:ℝ)^2 := by field_simp; ring
    _ ≤ ((-A+κ*L)+A*n)*L-κ*(n:ℝ)^2 := by nlinarith only [h',h'']
    _ = _ := by field_simp; ring

section analytic
variable {K : Type*} [NormedField K]

theorem overlap_gaussian_bound (q : K) (a b c d : K[X]) (L : ℕ) (κ : ℝ)
    (hκ : 0 < κ) (hq : ‖q‖ = Real.exp (-2*κ)) (hL : 0 < L)
    (ha : a.natDegree ≤ L) (hb : b.natDegree ≤ L)
    (hc : c.natDegree ≤ L) (hd : d.natDegree ≤ L) :
    ∃ A ≥ (0:ℝ), ∀ n : ℕ,
      ‖(overlapLift q a b c d n).1‖ ≤ overlapGaussian κ A L n ∧
      ‖(overlapLift q a b c d n).2‖ ≤ overlapGaussian κ A L n := by
  let M := max 1 (∑ i ∈ range (L+1), (‖a.coeff i‖+‖b.coeff i‖+‖c.coeff i‖+‖d.coeff i‖))
  have hM : 1 ≤ M := le_max_left ..
  let σ := 1-‖q‖
  have hσ : 0 < σ := by
    unfold σ
    rw [hq,sub_pos,← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hσ₁ : σ ≤ 1 := by unfold σ; linarith [norm_nonneg q]
  have hFac : 1 ≤ 2*M*((L:ℝ)+1)/σ := by
    apply (le_div_iff₀ hσ).mpr
    have hML := mul_le_mul_of_nonneg_right hM (show 0 ≤ (L:ℝ)+1 by positivity)
    linarith [Nat.cast_nonneg (α:=ℝ) L]
  let A := Real.log (2*M*((L:ℝ)+1)/σ)+κ*L
  have hA : 0 ≤ A := add_nonneg (Real.log_nonneg hFac) (by positivity)
  have hFac' : 0 < 2*M*((L:ℝ)+1)/σ := zero_lt_one.trans_le hFac
  have hAeq : Real.exp (-A+κ*L)*(2*M*((L:ℝ)+1)) = σ := by
    have he : -A+κ*L = -Real.log (2*M*((L:ℝ)+1)/σ) := by unfold A; ring
    rw [he,Real.exp_neg,Real.exp_log hFac']
    field_simp
  have hcoef {p : K[X]} (hp : p=a ∨ p=b ∨ p=c ∨ p=d) {k : ℕ} (hk : k ≤ L) :
      ‖p.coeff k‖ ≤ M := by
    have h : ‖p.coeff k‖ ≤ ‖a.coeff k‖+‖b.coeff k‖+‖c.coeff k‖+‖d.coeff k‖ := by
      have h₁ := norm_nonneg (a.coeff k)
      have h₂ := norm_nonneg (b.coeff k)
      have h₃ := norm_nonneg (c.coeff k)
      have h₄ := norm_nonneg (d.coeff k)
      rcases hp with rfl|rfl|rfl|rfl <;> linarith only [h₁,h₂,h₃,h₄]
    exact h.trans ((single_le_sum (f:=fun i => ‖a.coeff i‖+‖b.coeff i‖+‖c.coeff i‖+‖d.coeff i‖)
      (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_right ..))
  have hqpow (i : ℕ) : ‖q^i‖ = Real.exp (-2*κ*(i:ℝ)) := by
    rw [norm_pow,hq,← Real.exp_natCast_mul]
    congr 1
    ring
  refine ⟨A,hA,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simp [overlapGaussian]
    rw [overlapLift_step q a b c d hn]
    let S : Finset (Fin n) := univ.filter fun i => n-i.val ≤ L
    have hSm : (S.card:ℝ) ≤ (L:ℝ)+1 := by
      have hInj : Set.InjOn (fun i : Fin n => n-i.val) S := by
        intro i hi k hk h
        change n-i.val=n-k.val at h
        apply Fin.ext
        have h₁ := i.isLt
        have h₂ := k.isLt
        omega
      have hsub : S.image (fun i : Fin n => n-i.val) ⊆ range (L+1) := by
        intro k hk
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
        exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
      have hf := card_le_card hsub
      rw [card_image_of_injOn hInj,card_range] at hf
      exact_mod_cast hf
    have hsum (p r : K[X]) (hp : p=a ∨ p=b ∨ p=c ∨ p=d)
        (hr : r=a ∨ r=b ∨ r=c ∨ r=d) (hpL : p.natDegree ≤ L) (hrL : r.natDegree ≤ L)
        (v w : Fin n → K) (hv : ∀ i, ‖v i‖ ≤ overlapGaussian κ A L i)
        (hw : ∀ i, ‖w i‖ ≤ overlapGaussian κ A L i) :
        ‖∑ i : Fin n, q^(i:ℕ)*(p.coeff (n-i)*v i-r.coeff (n-i)*w i)‖ ≤
          σ*overlapGaussian κ A L n := by
      let F (i : Fin n) := q^(i:ℕ)*(p.coeff (n-i)*v i-r.coeff (n-i)*w i)
      have hS : (∑ i ∈ S, F i) = ∑ i : Fin n, F i := by
        unfold S
        rw [sum_filter]
        apply sum_congr rfl
        intro i _
        split_ifs with h
        · rfl
        · unfold F
          rw [coeff_eq_zero_of_natDegree_lt (hpL.trans_lt (lt_of_not_ge h)),
            coeff_eq_zero_of_natDegree_lt (hrL.trans_lt (lt_of_not_ge h))]
          ring
      change ‖∑ i : Fin n, F i‖ ≤ _
      rw [← hS]
      calc
        _ ≤ ∑ i ∈ S, ‖F i‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ S, 2*M*(Real.exp (-A+κ*L)*overlapGaussian κ A L n) := by
          apply sum_le_sum
          intro i hi
          have hik := (mem_filter.mp hi).2
          have hik' : (n:ℝ)-i.val ≤ L := by
            rw [← Nat.cast_sub i.isLt.le]
            exact_mod_cast hik
          have hlocal := overlap_gaussian_step hκ.le hA (by exact_mod_cast hL) i.isLt hik'
          unfold F
          rw [norm_mul,hqpow]
          have hnorm := norm_sub_le (p.coeff (n-i)*v i) (r.coeff (n-i)*w i)
          rw [norm_mul,norm_mul] at hnorm
          have hp' := mul_le_mul (hcoef hp hik) (hv i) (norm_nonneg _) (show 0 ≤ M by linarith)
          have hr' := mul_le_mul (hcoef hr hik) (hw i) (norm_nonneg _) (show 0 ≤ M by linarith)
          have hA' := mul_le_mul_of_nonneg_left (hnorm.trans (add_le_add hp' hr'))
            (Real.exp_pos (-2*κ*(i:ℝ))).le
          have hB' := mul_le_mul_of_nonneg_left hlocal (show 0 ≤ 2*M by linarith)
          calc
            _ ≤ _ := hA'
            _ = (2*M)*(Real.exp (-2*κ*(i:ℝ))*overlapGaussian κ A L i) := by ring
            _ ≤ _ := hB'
        _ ≤ ((L:ℝ)+1)*(2*M*(Real.exp (-A+κ*L)*overlapGaussian κ A L n)) := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hSm (by unfold overlapGaussian; positivity)
        _ = _ := by rw [← hAeq]; ring
    have hq₁ : ‖q‖ ≤ 1 := by unfold σ at hσ; linarith
    have hq_n : ‖q^n‖ ≤ ‖q‖ := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [norm_pow,pow_succ]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq₁)
    have hden : σ ≤ ‖1-q^n‖ := by
      unfold σ
      have hh := norm_sub_rev (1:K) (q^n)
      have ht := norm_sub_norm_le (1:K) (q^n)
      rw [norm_one] at ht
      linarith
    have hs₁ := hsum d b (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) hd hb
      (fun i => (overlapLift q a b c d i).1) (fun i => (overlapLift q a b c d i).2)
      (fun i => (ih i i.isLt).1) (fun i => (ih i i.isLt).2)
    have hs₂ := hsum a c (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) ha hc
      (fun i => (overlapLift q a b c d i).2) (fun i => (overlapLift q a b c d i).1)
      (fun i => (ih i i.isLt).2) (fun i => (ih i i.isLt).1)
    constructor
    · simp only
      rw [norm_div]
      apply (div_le_iff₀ (hσ.trans_le hden)).mpr
      exact hs₁.trans (by
        rw [mul_comm _ ‖1-q^n‖]
        exact mul_le_mul_of_nonneg_right hden (by unfold overlapGaussian; positivity))
    · exact hs₂.trans (mul_le_of_le_one_left (Real.exp_pos _).le hσ₁)

end analytic
end Thin
