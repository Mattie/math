/- Modified from Mick Darling, PiExchangeComplexity ebcafabf (Apache-2.0).
Bound the initial jet cost directly. Its degree weight may be larger than all the other weights. -/
import PiExchangeComplexity.Tuples
import PiExchangeComplexity.RatioRigidity
import PiExchangeComplexity.PreciseMargins

namespace PiExchange
open OAI PiExponent Real

private theorem logK (m : ℕ) (C : ℝ) (h1 : 1 < C) (h2 : C ≤ 2) :
    log (dimensionK C m) ≤ m := by
  have hK : (1:ℝ) ≤ dimensionK C m := by exact_mod_cast dimensionK_one_le C h1.le m
  have h := Real.log_le_log (by linarith : (0:ℝ) < dimensionK C m)
    (dimensionK_le C (by linarith) m)
  rw [Real.log_pow] at h
  exact h.trans (mul_le_of_le_one_right (by positivity)
    ((Real.log_le_sub_one_of_pos (by linarith : 0 < C)).trans (by linarith)))

set_option maxHeartbeats 1600000 in
theorem admissible (a b : ℕ) (δ Λ : ℝ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hΛ : 0 < Λ) (hΛ' : Λ ≤ 6) (p : Fin (dim a) → ℤ) (q : Fin (dim a) → ℕ)
    (bad : ∀ i, Exceptional a b δ (p i) (q i)) (chain : Chain a q) :
    ∃ d : AdmissibleParameters (1+δ+u a) Λ (log 2 / 4),
      (∀ j, ∃ c n : ℕ, 1 ≤ c ∧ d.q j = c * b ^ n ∧ (c:ℝ) ≤ (d.q j:ℝ)^δ) ∧
      d.base.tau = (1-δ)*(d.base.B:ℝ) + δ*(d.base.theta:ℝ) - 2*t a^2 ∧
      2*((d.m:ℝ)+1)*(d.K:ℝ)*(d.base.B:ℝ)^d.m < t a^2 ∧ 1/d.wstar ≤ t a^2 := by
  obtain ⟨θ,A,B,C,hθe,_,hBe,hCe,hθ,hθA,hAB,hB,hC,hCB,_,hv,hr,gap,gap'⟩ :=
    margins a δ hd hd'
  obtain ⟨tp,ts,ut⟩ := t_bounds a
  have t2 : 0 < t a^2 := by positivity
  have tsmall : t a^2 ≤ 1/2 := by nlinarith
  have nu : 1+δ+u a ≤ 3 := by linarith
  have nup : 0 < 1+δ+u a := by linarith
  have θp : 0 < (θ:ℝ) := by linarith
  have Ap : 0 < (A:ℝ) := by linarith
  have Bp : 0 < (B:ℝ) := by linarith
  have Cp : 0 < (C:ℝ) := by linarith
  have CB : (B:ℝ) < (C:ℝ)*θ :=
    (lt_div_iff₀ Bp).mp (show 1 < (C:ℝ)*θ/B by linarith) |> fun h => by simpa using h
  let P : Parameters (1+δ+u a) := ⟨θ,A,B,C,t a^2,(1-δ)*(B:ℝ)+δ*(θ:ℝ)-2*t a^2,
    θp,hθA,hAB,hB,by linarith,hC,(lt_div_iff₀ Cp).mpr (by linarith),CB,
    by linarith,t2,by linarith,by linarith⟩
  let m := dim a
  let K := dimensionK C m
  let w : ℚ := (B^m)⁻¹
  let v : ℚ := 2 * (K:ℚ) * θ^m * w
  have wp : (64:ℝ) ≤ W a := by exact_mod_cast W64 a
  have w1 : (1:ℝ) ≤ W a := by linarith
  have wells : (1:ℝ)/(W a:ℝ)^100 ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num)
      (by linarith [le_self_pow₀ w1 (by decide : (100:ℕ) ≠ 0)])
  have ke : 1 ≤ K := dimensionK_one_le _ hC.le _
  have we : (w:ℝ) = dimensionW B m := by simp [w,dimensionW]
  have ve : (v:ℝ) = dimensionV θ B C m := by simp [v,dimensionV,K,we]
  have wpos : 0 < (w:ℝ) := we.symm ▸ dimensionW_pos B Bp m
  have vpos : 0 < (v:ℝ) := ve.symm ▸ dimensionV_pos θ B C θp Bp hC.le m
  have vol : (K:ℝ)*((w:ℝ)/v)*(θ:ℝ)^m = 1/2 := by
    rw [we,ve]; exact dimension_volume θ B C θp Bp hC.le m
  have vol' : (K:ℝ)*(θ:ℝ)^m ≤ 1/2 := by
    refine le_trans (mul_le_mul_of_nonneg_right (dimensionK_le C Cp.le m) (pow_pos θp m).le) ?_
    rw [← mul_pow]
    rw [hCe,hθe]
    exact ((jetDecay a).2.1.trans (jetDecay a).2.2).trans wells
  have vbound : (v:ℝ) ≤ 2 * (W a:ℝ)^200 := by
    have hz : (C:ℝ)*θ/B ≤ 1 + t a^2 := by
      rw [div_le_iff₀ Bp]
      have hz0 : (C:ℝ)*θ = (B:ℝ) + t a^2/2 := by rw [hCe, hθe, hBe]; ring
      have hhalf : (1:ℝ)/2 ≤ B := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hhalf t2.le]
    rw [ve, dimensionV, dimensionW]
    calc
      _ ≤ 2 * ((C:ℝ) ^ m) * (θ:ℝ) ^ m * ((B:ℝ) ^ m)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (dimensionK_le C Cp.le m) (by norm_num))
            (by positivity)) (by positivity)
      _ = 2 * ((C:ℝ)*θ/B)^m := by rw [div_pow, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (upper_jet_power a _ (div_pos (mul_pos Cp θp) Bp) hz) (by norm_num)
  have largeC : 2 ≤ (C:ℝ)^m := by
    have lower := scale_growth a C (by rw [hCe]; nlinarith)
    exact le_trans (by linarith [le_self_pow₀ w1 (by decide : (25:ℕ) ≠ 0)]) lower
  have dimerr : (Λ * (16/t a^2) * m + 2 * log 2) / (v:ℝ) + 100*(K:ℝ)/w < t a^2/3 := by
    rw [we,ve]
    have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
    refine lt_of_le_of_lt (dimension_error_le θ B C (Λ*(16/t a^2)) (2*log 2)
      θp Bp Cp.le (by positivity) (by positivity) m largeC) ?_
    refine lt_of_le_of_lt (add_le_add ?_ (mul_le_mul_of_nonneg_left
      (scale_decay a _ (mul_pos Cp Bp) hCB) (by norm_num))) (reserves a).1
    refine div_le_div₀ (by positivity) ?_ (by positivity) (scale_growth a _ hv)
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hΛ' (by positivity)) (by positivity)) (by linarith [log_two_lt_d9])
  have col : 2 < log 2/4 * ((t a^2)^2 * (K:ℝ) * (θ:ℝ)^m /
      (((m:ℝ)+1)*(v:ℝ)*(A:ℝ)^m)) := by
    rw [ve, show K = dimensionK C m from rfl,
      dimension_collision_identity θ A B C _ θp Ap Bp hC.le]
    exact lt_of_lt_of_le (reserves a).2.2.1 (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ w1 (by decide : (25:ℕ) ≤ 50)).trans
            (collisionGrowth a _ hr)) (by positivity))
        (by positivity)) (by linarith [log_two_gt_d9]))
  have label : 2*((m:ℝ)+1)*(K:ℝ)*(B:ℝ)^m < t a^2 := by
    rw [mul_assoc]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) (reserves a).2.1
    have h := dimensionK_div_W_le B C Bp Cp.le m
    rw [dimensionW,div_inv_eq_mul] at h
    exact h.trans (scale_decay a _ (mul_pos Cp Bp) hCB)
  obtain ⟨sp,sv,st⟩ := sigma_margins a
  have sc : (1+3*(sig a:ℝ))^m * ((K:ℝ)*(θ:ℝ)^m) < 1 := by
    have h := pow_le_pow_right₀ (show 1 ≤ 1+3*(sig a:ℝ) by linarith) (Nat.le_succ m)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left vol' (by positivity))
      (lt_of_lt_of_eq (mul_lt_mul_of_pos_right (h.trans_lt sv)
        (by norm_num : (0:ℝ) < 1/2)) (by norm_num))
  let pad : ℕ → Fin m := fun j => ⟨min j (m-1), by have : 0 < m := dim_pos a; omega⟩
  let x : ℕ → ℝ := fun n => Nat.casesOn n 1 (fun j => weight (q (pad j)))
  have xe (j : ℕ) : x (j+1) = weight (q (pad j)) := rfl
  have xf (i : Fin m) : x (i.val+1) = weight (q i) := by
    rw [xe,show pad i.val = i by ext; simp [pad, Nat.min_eq_left (show i.val ≤ m-1 by omega)]]
  have lo (i : Fin m) : (D a:ℝ) < x (i.val+1) := by rw [xf]; exact chain.1 i
  have sep (j i : Fin m) (ji : j < i) : (D a:ℝ)*x (j.val+1) < x (i.val+1) := by
    rw [xf,xf]; exact chain.2 j i ji
  have hD : (1:ℝ) ≤ D a := by exact_mod_cast (show 1 ≤ D a from (Hpos a).trans_le (D_large a).2)
  have hx (j : ℕ) : 1 ≤ x j := by
    cases j with
    | zero => exact le_rfl
    | succ j => exact hD.trans (chain.1 (pad j)).le
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun i : Fin m => x (i.val+1))
    ⟨⟨0,dim_pos a⟩,Finset.mem_univ _⟩
  let ws := x (i.val+1)
  have low (j : Fin m) : ws ≤ x (j.val+1) := hi j (Finset.mem_univ _)
  have wslo : (D a:ℝ) < ws := lo i
  have hws : 1/ws ≤ t a^2 := by
    exact (reciprocalMargin a ws wslo).le.trans
      (pow_le_pow_of_le_one tp.le (by linarith) (by decide : (2:ℕ) ≤ 10))
  have hne (j : ℕ) : p (pad j) ≠ 0 := by
    intro e
    have h := bad (pad j)
    have r := Real.rpow_le_one_of_one_le_of_nonpos
      (show (1:ℝ) ≤ q (pad j) by exact_mod_cast (le_trans (by decide : 1 ≤ 2) h.1))
      (neg_nonpos.mpr nup.le)
    have absurd := h.2.2.trans r
    simp [e, abs_of_pos Real.pi_pos] at absurd
    linarith [Real.pi_gt_three]
  have hm := ratioData a x w v θ vpos vbound hθ hx lo sep
  have budget := weightBudget a _ θ Λ K ws x nu (by linarith) hΛ hΛ' ke
    (logK m C hC (by linarith)) wslo low
  have init : (1+δ+u a)/(16/t a^2) < t a^2/3 := by
    rw [div_div_eq_mul_div]
    linarith [mul_le_mul_of_nonneg_right nu t2.le]
  have scale : 2/(θ:ℝ) < 16/t a^2 := by
    apply (div_lt_div_iff₀ θp t2).2; linarith
  have vσ : (1+3*(sig a:ℝ))^(m+1)*((K:ℝ)*((w:ℝ)/v)*(θ:ℝ)^m) < 1 := by
    rw [vol]; change (1+3*(sig a:ℝ))^(m+1) < 2 at sv; linarith
  refine ⟨⟨P,t a^2,16/t a^2,m,K,w,v,sig a,fun j => p (pad j),fun j => q (pad j),x,ws,
    t2,?_,tsmall,by positivity,scale,init,dim_pos a,rfl,ke,we,ve,wpos,vpos,vol,
    vol'.trans_lt (by norm_num),dimerr,col,sp,vσ,sc,?_,rfl,fun j => xe j,
    fun j => ⟨(bad (pad j)).1,hne j,(bad (pad j)).2.2⟩,hx,.inr hm,
    zero_lt_one.trans_le (hx (i.val+1)),low,⟨i,rfl⟩,budget⟩,
    fun j => (bad (pad j)).2.1,rfl,label,hws⟩
  · dsimp only [P]; linarith
  · dsimp only [P]; rwa [hθe]

end PiExchange
