import PiExchangeComplexity.DigitCounts
import PiExchangeComplexity.Optimize
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.InnerProductSpace.Basic

namespace PiExchange
open Real Filter Finset

noncomputable def phase (x : ℝ) : ℂ := Complex.exp (x * (2 * π * Complex.I))
noncomputable def wave (m : ℤ) (b n : ℕ) := phase (m * (b:ℝ)^n * π)
noncomputable def weyl (m : ℤ) (b N : ℕ) := ∑ i ∈ range N, wave m b i

private theorem phase_unit (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase,Complex.norm_exp]

private theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase, Complex.ofReal_add,add_mul,Complex.exp_add]; rfl

private theorem splitPhase (x : ℝ) : phase x = phase (x-⌊x⌋) := by
  have h : phase (⌊x⌋:ℝ) = 1 := by
    simp only [phase,Complex.ofReal_intCast, Complex.exp_int_mul_two_pi_mul_I]
  have e := phase_add (x-⌊x⌋) ⌊x⌋
  rwa [sub_add_cancel,h,mul_one] at e

private theorem phase_separation (b : ℕ) (hb : 2 ≤ b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, ‖1+phase x‖ > 2-ε →
      ∃ p : ℤ, |x-p| < 1/(2*b) := by
  let d := 1/(2*(b:ℝ))
  have br : (2:ℝ) ≤ b := by exact_mod_cast hb
  have dp : 0 < d := by unfold d; positivity
  have hd : d ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have cont : Continuous fun t : ℝ => ‖1 + phase t‖ := by unfold phase; fun_prop
  obtain ⟨y,⟨yl,yu⟩,hy⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc d (1-d)).Nonempty from ⟨d,le_rfl,by linarith⟩) cont.continuousOn
  have ne : phase y ≠ 1 := by
    intro e
    obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp e
    have he : y = k := by
      have eq := mul_right_cancel₀
        (show (2:ℂ)*π*Complex.I ≠ 0 by simp [Real.pi_ne_zero]) hk
      exact_mod_cast eq
    have k0 : (0:ℤ) < k := by exact_mod_cast (by linarith : (0:ℝ) < k)
    have k1 : (k:ℤ) < 1 := by exact_mod_cast (by linarith : (k:ℝ) < 1)
    omega
  have lt : ‖(1:ℂ)+phase y‖ < 2 := by
    have e := parallelogram_law_with_norm ℝ (1:ℂ) (phase y)
    rw [norm_one,phase_unit] at e
    have h := norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm)
    nlinarith
  refine ⟨2-‖1+phase y‖,by linarith,?_⟩
  intro x h
  have l := Int.floor_le x
  have u := Int.lt_floor_add_one x
  by_contra! no
  have mem : x-⌊x⌋ ∈ Set.Icc d (1-d) := by
    have a := no ⌊x⌋
    have c := no (⌊x⌋+1)
    rw [abs_of_nonneg (sub_nonneg.mpr l)] at a
    push_cast at c
    rw [abs_of_neg (sub_neg.mpr u)] at c
    exact ⟨a,by unfold d; linarith⟩
  rw [splitPhase x] at h
  have hx : ‖1 + phase (x-⌊x⌋)‖ ≤ ‖1+phase y‖ := hy mem
  linarith

private theorem propagate (b : ℕ) (hb : 2 ≤ b) (L : ℕ) (x : ℝ)
    (h : ∀ k ≤ L, ∃ p : ℤ, |(b:ℝ)^k*x - p| < 1/(2*b)) :
    ∃ p : ℤ, (b:ℝ)^L * |x-p| < 1 := by
  have hbr : (2:ℝ) ≤ b := by exact_mod_cast hb
  have bp : (0:ℝ) < b := by linarith
  have half : 1/(2*(b:ℝ)) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  choose p hp using h
  let z := p 0 (Nat.zero_le _)
  have step (k : ℕ) (hk : k ≤ L) : (p k hk:ℝ) = (b:ℝ)^k*z := by
    induction k with
    | zero => simp [z]
    | succ k ih =>
      have kl : k ≤ L := by omega
      let r : ℤ := p (k+1) hk - b*p k kl
      have e : (r:ℝ) = -((b:ℝ)^(k+1)*x - p (k+1) hk) + b*((b:ℝ)^k*x-p k kl) := by
        unfold r; push_cast; ring
      have hr : |(r:ℝ)| < 1 := by
        rw [e]
        refine lt_of_le_of_lt (abs_add_le ..) ?_
        rw [abs_neg, abs_mul,abs_of_pos bp]
        have hh := mul_lt_mul_of_pos_left (hp k kl) bp
        rw [show (b:ℝ)*(1/(2*b)) = 1/2 by field_simp] at hh
        linarith [hp _ hk]
      have r0 : r = 0 := by
        have hri : |r| < (1:ℤ) := by exact_mod_cast hr
        rw [abs_lt] at hri
        omega
      have hr' := congrArg (Int.cast : ℤ → ℝ) r0
      unfold r at hr'
      push_cast at hr'
      rw [pow_succ',mul_assoc,← ih kl]
      exact sub_eq_zero.mp hr'
  have last := hp L le_rfl
  rw [step L le_rfl,← mul_sub,abs_mul,abs_of_pos (pow_pos bp _)] at last
  exact ⟨z, by linarith⟩

private theorem sumLoss (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ = 1) (N : ℕ)
    (ε : ℝ) (S : Finset ℕ) (sub : S ⊆ range (N-1))
    (hit : ∀ i ∈ S, ‖z i + z (i+1)‖ ≤ 2-ε) :
    ε*S.card ≤ 2*((N:ℝ)-‖∑ i ∈ range N,z i‖) := by
  cases N with
  | zero =>
    have he : S = ∅ := by simpa using sub
    simp [he]
  | succ n =>
    let w := fun i => z i + z (i+1)
    have id (k : ℕ) : (∑ i ∈ range (k+1), z i) + (∑ i ∈ range (k+1), z i) =
        z 0 + z k + ∑ i ∈ range k,w i := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ _ (k+1),sum_range_succ w k]
        unfold w at *
        linear_combination ih
    have est : (∑ i ∈ range n, ‖w i‖) + S.card*ε ≤ (n:ℝ)*2 := by
      have e := sum_le_sum (s := range n) (f := fun i => ‖w i‖ + if i ∈ S then ε else 0)
        (g := fun _ => (2:ℝ)) (by
          intro i _
          by_cases h : i ∈ S
          · simp only [h, ite_true]; exact add_le_of_le_sub_right (hit i h)
          simp only [h, ite_false,add_zero]
          exact (norm_add_le ..).trans (by rw [hz,hz]; norm_num))
      have hS : (range n).filter (· ∈ S) = S :=
        filter_mem_eq_inter .. |>.trans (inter_eq_right.mpr sub)
      simpa only [sum_add_distrib,← sum_filter, hS,sum_const,nsmul_eq_mul,card_range] using e
    have l := norm_add_le (z 0 + z n) (∑ i ∈ range n,w i)
    rw [← id, ← two_mul, norm_mul, Complex.norm_ofNat] at l
    have e := norm_add_le (z 0) (z n)
    rw [hz,hz] at e
    push_cast
    linarith [norm_sum_le (range n) (fun i => w i)]

private theorem wave_diff (m : ℤ) (b n : ℕ) (_hb : 2 ≤ b) :
    ‖wave m b n + wave m b (n+1)‖ =
      ‖1 + phase ((m:ℝ)*(b-1)*(b:ℝ)^n*π)‖ := by
  have e : wave m b (n+1) = wave m b n * phase ((m:ℝ)*(b-1)*(b:ℝ)^n*π) := by
    unfold wave
    rw [← phase_add]; congr 1; ring
  rw [e]
  rw [show wave m b n + wave m b n * phase ((m:ℝ)*(b-1)*(b:ℝ)^n*π) =
      wave m b n * (1 + phase ((m:ℝ)*(b-1)*(b:ℝ)^n*π)) by ring,
    norm_mul, wave,phase_unit,one_mul]

private theorem waveMark (m : ℤ) (b a j n r : ℕ) (hb : 2 ≤ b) (hm : m ≠ 0)
    (hr : 1 ≤ r) (sc : H a * r = 2^j) (big : m.natAbs*(b-1) ≤ r)
    (lo : 2^j ≤ n) (hi : n < 2*2^j)
    (h : ∀ k < 8*r, ∃ p : ℤ,
      |(m:ℝ)*(b-1)*(b:ℝ)^(n+k)*π-p| < 1/(2*b)) :
    Marked a b (u a) j := by
  have hv : (0:ℝ) < H a := by exact_mod_cast Hpos a
  have br : (2:ℝ) ≤ b := by exact_mod_cast hb
  have bp : (0:ℝ) < b := by linarith
  have hH := Hpos a
  have hmr := Int.natAbs_pos.mpr hm
  let c := m.natAbs*(b-1)
  have cp : 0 < c := Nat.mul_pos hmr (by omega)
  let q := c*b^n
  have aux : c ≤ b^r := big.trans (Nat.lt_pow_self (by omega : 1 < b)).le
  have lower : b^(2^j) ≤ q :=
    (Nat.pow_le_pow_right (by omega) lo).trans (Nat.le_mul_of_pos_left _ cp)
  have upper : q ≤ b^(3*2^j) := by
    have rr : r ≤ 2^j := by rw [← sc]; exact Nat.le_mul_of_pos_left r hH
    refine (Nat.mul_le_mul_right _ aux).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hq : 2 ≤ q := hb.trans ((Nat.le_self_pow (by positivity) _).trans lower)
  have qp : (0:ℝ) < q := by positivity
  have up : 0 ≤ u a := by unfold u; positivity
  have top : (q:ℝ)^(u a+u a) ≤ (b:ℝ)^(6*r) := by
    refine le_trans (Real.rpow_le_rpow qp.le (show (q:ℝ) ≤ (b:ℝ)^(3*2^j:ℕ) by
      exact_mod_cast upper) (add_nonneg up up)) ?_
    rw [← sc,← Real.rpow_natCast_mul bp.le,← Real.rpow_natCast _ (6*r)]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    unfold u
    push_cast
    field_simp
    linarith
  have cf : (c:ℝ) ≤ (q:ℝ)^u a := by
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity)
      (show (b:ℝ)^(2^j : ℕ) ≤ q by exact_mod_cast lower) up)
    rw [← sc,← Real.rpow_natCast_mul bp.le]
    have : ((H a*r:ℕ):ℝ)*u a = r := by rw [u,Nat.cast_mul]; field_simp
    rw [this,Real.rpow_natCast]
    exact_mod_cast aux
  let x := (m:ℝ)*(b-1)*(b:ℝ)^n*π
  obtain ⟨p,hp⟩ := propagate b hb (6*r) x (by
    intro k hk
    obtain ⟨p,hp⟩ := h k (by omega)
    exact ⟨p, by rw [show (b:ℝ)^k*x = (m:ℝ)*(b-1)*(b:ℝ)^(n+k)*π by unfold x; ring]; exact hp⟩)
  have ex : (q:ℝ)*π = |x| := by
    have non : 0 ≤ (b:ℝ)-1 := by linarith
    unfold q c x
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ b)]
    simp only [Nat.cast_pow,Nat.cast_one,Nat.cast_natAbs, Int.cast_abs,abs_mul,abs_of_nonneg non,
      abs_of_pos (pow_pos bp n),abs_of_pos Real.pi_pos]
  refine .inr ⟨(p.natAbs:ℤ),q,exceptional_of_close a b q c n _ (u a) hq cp rfl cf ?_,lower,upper⟩
  rw [ex, Int.cast_natCast,Nat.cast_natAbs, Int.cast_abs]
  exact (mul_le_mul top (abs_abs_sub_abs_le ..) (abs_nonneg _) (by positivity)).trans hp.le

theorem weylSaving (ex : Exclusion) (m : ℤ) (b : ℕ) (hb : 2 ≤ b) (hm : m ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c*F N ≤ (N:ℝ) - ‖weyl m b N‖ := by
  obtain ⟨ε,ep,sep⟩ := phase_separation b hb
  obtain ⟨C,cp,ev⟩ := optimize 1 (5+m.natAbs*(b-1)) (by decide)
  refine ⟨ε/(72*C),by positivity,?_⟩
  filter_upwards [ev,eventually_ge_atTop 1] with N h hN
  obtain ⟨a,ha,cap,est⟩ := h
  let S := (range (N-1)).filter (fun i => ‖wave m b i + wave m b (i+1)‖ ≤ 2-ε)
  have loss := sumLoss (wave m b) (fun _ => phase_unit _) N ε S (filter_subset ..)
    (fun i hi => (mem_filter.mp hi).2)
  have high : 32 ≤ H a := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ a)
  have cnt : H a / 9 * (Nat.log 2 N - dim a * ell a) ≤ S.card := by
    classical
    have hp : (0:ℝ) < H a := by exact_mod_cast Hpos a
    have hu : u a ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast (show 1 ≤ H a from Hpos a))
    have hu0 : 0 ≤ u a := by unfold u; positivity
    let J := Nat.log 2 N
    let bad := (range J).filter (Marked a b (u a))
    let G := range J \ bad
    let r := fun j : ℕ => 2^(j-a)
    have count : J - dim a*ell a ≤ G.card := by
      have h := markingBound ex a b hb _ hu0 hu bad (fun _ hh => (mem_filter.mp hh).2)
      rw [show G = range J \ bad from rfl, card_sdiff_of_subset (filter_subset ..), card_range]
      exact Nat.sub_le_sub_left h J
    have good (j : ℕ) (hj : j ∈ G) : ¬ Marked a b (u a) j :=
      fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,h⟩)
    have sc (j : ℕ) (hj : j ∈ G) : H a*r j = 2^j := by
      have ej : ell a ≤ j := le_of_not_gt fun h => good j hj (.inl h)
      have h : H a ≤ 2^j := (D_large a).2.trans ((by omega : D a ≤ 8*D a).trans
        ((ell_spec a).trans (Nat.pow_le_pow_right (by decide) ej)))
      have le : a ≤ j := by
        by_contra! lt
        exact (Nat.pow_lt_pow_right (by decide : 1 < 2) lt).not_ge h
      unfold r H
      rw [← pow_add,Nat.add_sub_of_le le]
    have fit (j : ℕ) (hj : j ∈ G) : H a / 9 * (8*r j) ≤ 2^j := by
      rw [← sc j hj, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    refine (Nat.mul_le_mul_left _ count).trans (cells N _ G S (fun j => 8*r j) fit ?_ ?_)
    · intro j hj i hi
      have lt := mem_range.mp (mem_sdiff.mp hj).1
      have hjN : 2*2^j ≤ N := by
        rw [← pow_succ']
        exact (Nat.le_log_iff_pow_le (by decide) (by omega : N ≠ 0)).mp lt
      have rp : 0 < r j := by unfold r; positivity
      have endpt : (i+1)*(8*r j) < 2^j := by
        rw [← sc j hj, ← mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right (by omega) rp
      rw [Nat.succ_mul] at endpt
      let n := 2^j+i*(8*r j)
      have nn : 2^j ≤ n := Nat.le_add_right _ _
      have nn' : n < 2*2^j := by unfold n; omega
      by_contra miss
      apply good j hj
      have big : m.natAbs * (b-1) ≤ r j := by
        have le : m.natAbs*(b-1) ≤ H a := by
          have h := Nat.lt_two_pow_self (n := a)
          unfold H
          omega
        have dd : H a^2 ≤ D a := by
          have hw : H a ≤ W a := by rw [W_eq]; omega
          exact (Nat.pow_le_pow_left hw _).trans ((Nat.pow_le_pow_right
            (by have := W64 a; omega : 0 < W a) (by decide : 2 ≤ (10:ℕ))).trans (D_large a).1.le)
        have ej : ell a ≤ j := le_of_not_gt fun h => good j hj (.inl h)
        have hrr : H a^2 ≤ 2^j := dd.trans ((by omega : D a ≤ 8*D a).trans
          ((ell_spec a).trans (Nat.pow_le_pow_right (by decide) ej)))
        rw [sq,← sc j hj] at hrr
        exact le.trans (Nat.le_of_mul_le_mul_left hrr (Hpos a))
      apply waveMark m b a j n (r j) hb hm rp (sc j hj) big nn nn'
      intro k hk
      apply sep
      rw [← wave_diff m b (n+k) hb]
      by_contra! hbad
      have inside : n+k < N-1 := by unfold n; omega
      apply miss
      exact ⟨n+k,mem_filter.mpr ⟨mem_range.mpr inside,hbad⟩,Nat.le_add_right _ _,
        by rw [Nat.succ_mul]; unfold n; omega⟩
    · intro n hn
      exact lt_of_lt_of_le (mem_range.mp (mem_filter.mp hn).1) (Nat.sub_le ..)
  have ht : H a ≤ 18*(H a/9) := by omega
  have jt : Nat.log 2 N ≤ 2*(Nat.log 2 N-dim a*ell a) := by omega
  have le : H a * Nat.log 2 N ≤ 36*S.card := by
    refine (Nat.mul_le_mul ht jt).trans ?_
    rw [show 18*(H a/9)*(2*(Nat.log 2 N-dim a*ell a)) =
      36*(H a/9*(Nat.log 2 N-dim a*ell a)) by ring]
    exact Nat.mul_le_mul_left _ cnt
  have ler : (H a:ℝ)*Nat.log 2 N ≤ 36*(S.card:ℝ) := by exact_mod_cast le
  unfold weyl
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left est ep.le,
    mul_le_mul_of_nonneg_left ler (mul_pos cp ep).le,
    mul_le_mul_of_nonneg_left loss cp.le]

end PiExchange
