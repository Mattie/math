import LeadingScale

/-! Scale and height estimates for binary approximations with a sparse correction. -/

noncomputable section
namespace BinaryRank
open Filter Topology
variable {F : Ultrafilter ℕ} {C E : ℕ}

def ratio (p : ℤ) (q n : ℕ) := (p:ℝ) / ((q:ℝ) * 2^n)

def exceptional (x : ℝ) (C M q : ℕ) (p : ℤ) (n : ℕ) (a : Fin E → ℤ) (s : Fin E → ℕ) :=
  1 ≤ q ∧ q ≤ 2^(C*M) ∧ n ≤ C*M ∧ (∀ i, s i ≤ C*M) ∧
    (2:ℝ)^M * q * |(q:ℝ) * 2^n * (x - ∑ i, (a i:ℝ)/2^(s i)) - (p:ℝ)| < 1

theorem witnesses {x : ℝ} (h : ¬ SparseLower x) :
    ∃ (C E : ℕ) (F : Ultrafilter ℕ) (a : Fin E → ℤ)
      (q : ℕ → ℕ) (p : ℕ → ℤ) (n : ℕ → ℕ) (s : ℕ → Fin E → ℕ),
      (F : Filter ℕ) ≤ atTop ∧ ∀ᶠ m in F, exceptional x C m (q m) (p m) (n m) a (s m) := by
  classical
  unfold SparseLower at h
  obtain ⟨C,h⟩ := not_forall.mp h
  obtain ⟨E,h⟩ := not_forall.mp h
  let P (m : ℕ) := ∃ (q : ℕ) (p : ℤ) (n : ℕ) (a : Fin E → ℤ) (s : Fin E → ℕ),
    (∀ i, |a i| ≤ 1) ∧ exceptional x C m q p n a s
  have hf : ∃ᶠ m in atTop, P m := by
    intro h'
    apply h
    filter_upwards [h'] with m hm
    intro q p n a s hq hq' hn ha hs
    exact le_of_not_gt (fun e => hm ⟨q, p, n, a, s, ha, hq, hq', hn, hs, e⟩)
  obtain ⟨F, hF⟩ := exists_ultrafilter_iff.mpr (frequently_iff_neBot.mp hf)
  have hP : ∀ᶠ m in F, P m := le_principal_iff.mp (hF.trans inf_le_right)
  have hall (m : ℕ) : ∃ (q : ℕ) (p : ℤ) (n : ℕ) (a : Fin E → ℤ) (s : Fin E → ℕ),
      P m → (∀ i, |a i| ≤ 1) ∧ exceptional x C m q p n a s := by
    by_cases hm : P m
    · obtain ⟨q,p,n,a,s,ha⟩ := hm
      exact ⟨q,p,n,a,s,fun _ => ha⟩
    · exact ⟨0,0,0,0,0,fun he => (hm he).elim⟩
  choose q p n a s ha using hall
  have hev : ∀ᶠ m in F, ∃ v : Fin E → Set.Icc (-1:ℤ) 1, ∀ i, a m i = (v i).val := by
    filter_upwards [hP] with m hm
    exact ⟨fun i => ⟨_,abs_le.mp ((ha m hm).1 i)⟩, fun _ => rfl⟩
  obtain ⟨v, hv⟩ := (Ultrafilter.eventually_exists_iff (f := F)
    (P := fun (v : Fin E → Set.Icc (-1:ℤ) 1) m => ∀ i, a m i = (v i).val)).mp hev
  refine ⟨C,E,F,fun i => (v i).val,q,p,n,s,hF.trans inf_le_left,?_⟩
  filter_upwards [hP,hv] with m hm he
  exact (funext he : a m = fun i => (v i).val) ▸ (ha m hm).2

theorem small_residual {m q n : ℕ} {p : ℤ} {w : ℝ} (hq : 1 ≤ q)
    (h : (2:ℝ)^m * q * |(q:ℝ)*2^n*w - p| < 1) :
    |w - ratio p q n| ≤ ((2:ℝ)^m)⁻¹ := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hn : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have hp : (1:ℝ) ≤ q*2^n := one_le_mul_of_one_le_of_one_le hq' hn
  have hpos : 0 < (q:ℝ)*2^n := by linarith
  have he : w - ratio p q n = ((q:ℝ)*2^n*w - p)/(q*2^n) := by
    unfold ratio
    rw [sub_div, mul_div_cancel_left₀ _ hpos.ne']
  have hh : (2:ℝ)^m * |(q:ℝ)*2^n*w - p| ≤ 1 := by
    apply le_trans _ h.le
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hq')
      (abs_nonneg _)
  rw [he,abs_div, abs_of_pos hpos]
  exact (div_le_self (abs_nonneg _) hp).trans ((le_inv_mul_iff₀ (by positivity :
    (0:ℝ) < 2^m)).mpr hh |>.trans (by simp))

variable {x : ℝ} {a : Fin E → ℤ} {q n : ℕ → ℕ} {p : ℕ → ℤ} {s : ℕ → Fin E → ℕ}

theorem slope_limit (hx : Irrational x) (ht : (F : Filter ℕ) ≤ atTop)
    (h : ∀ᶠ m in F, exceptional x C m (q m) (p m) (n m) a (s m)) :
    ∃ y : ℝ, Irrational y ∧ Tendsto (fun m => ratio (p m) (q m) (n m)) F (𝓝 y) := by
  obtain ⟨v, hv⟩ := shift_limit F a s
  refine ⟨x - v, hx.sub_ratCast v, ?_⟩
  have h0 : Tendsto (fun m => x - correction a s m - ratio (p m) (q m) (n m)) F (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (inverse_powers (fun m => m) (tendsto_id.mono_left ht))
    · exact Eventually.of_forall fun _ => norm_nonneg _
    · filter_upwards [h] with m hm
      rw [Real.norm_eq_abs]
      exact small_residual hm.1 hm.2.2.2.2
  simpa only [sub_sub_cancel, sub_zero] using (hv.const_sub x).sub h0

theorem numerator_bound {y : ℝ} (ht : (F : Filter ℕ) ≤ atTop)
    (hy : Tendsto (fun m => ratio (p m) (q m) (n m)) F (𝓝 y))
    (h : ∀ᶠ m in F, exceptional x C m (q m) (p m) (n m) a (s m)) :
    ∀ᶠ m in F, |p m| ≤ (2:ℤ)^((C + C + 1) * m) := by
  have ht' := (tendsto_pow_atTop_atTop_of_one_lt (r := (2:ℝ)) (by norm_num)).mono_left ht
  filter_upwards [hy.abs.eventually (gt_mem_nhds (show |y| < |y|+1 by linarith)),
      ht'.eventually (eventually_ge_atTop (|y|+1)), h] with m hm hm' ex
  have hr : |ratio (p m) (q m) (n m)| ≤ (2:ℝ)^m := (le_of_lt hm).trans hm'
  have hq : (1:ℝ) ≤ q m := by exact_mod_cast ex.1
  have hq2 : (q m:ℝ) ≤ 2^(C*m) := by exact_mod_cast ex.2.1
  have hpow : (2:ℝ)^n m ≤ 2^(C*m) := pow_le_pow_right₀ (by norm_num) ex.2.2.1
  have hpos : 0 < (q m:ℝ) * 2^n m := mul_pos (by linarith) (by positivity)
  unfold ratio at hr
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at hr
  have ub : |(p m:ℝ)| ≤ (2:ℝ)^((C+C+1)*m) := by
    apply hr.trans
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, pow_add, pow_add, mul_comm _ ((2:ℝ)^m)]
    gcongr
  exact_mod_cast ub

theorem power_budget {m q A B : ℕ} {e : ℝ} (hq : q ≤ 2^(C*m))
    (he : 0 ≤ e) (h : (2:ℝ)^m * q * e ≤ 1)
    (hAB : A ≤ B) (hstep : C * (B - A) + 1 ≤ A) :
    (2:ℝ)^m * (q:ℝ)^B * e^A ≤ 1 := by
  have hq' : (q:ℝ) ≤ 2^(C*m) := by exact_mod_cast hq
  have hpow := pow_le_pow_left₀ (by positivity) hq' (B-A)
  have hb : (2:ℝ)^m * (q:ℝ)^(B-A) ≤ ((2:ℝ)^m)^A := by
    refine (mul_le_mul_of_nonneg_left hpow (by positivity)).trans ?_
    rw [← pow_mul, ← pow_add, ← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    nlinarith [Nat.mul_le_mul_left m hstep]
  calc
    _ = ((2:ℝ)^m * (q:ℝ)^(B-A)) * (q:ℝ)^A * e^A := by
      rw [mul_assoc ((2:ℝ)^m) ((q:ℝ)^(B-A)) ((q:ℝ)^A), ← pow_add, Nat.sub_add_cancel hAB]
    _ ≤ ((2:ℝ)^m * q * e)^A := by rw [mul_pow, mul_pow]; gcongr
    _ ≤ 1 := pow_le_one₀ (by positivity) h

end BinaryRank
