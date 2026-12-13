module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

@[expose] public section

/-! The limiting mean of the summatory totient function. -/
namespace LambertGap

open Filter Finset
open scoped BigOperators Topology ArithmeticFunction.Moebius ArithmeticFunction.zeta LSeries.notation

private theorem totient_eq_moebius (k : ℕ) (hk : 0 < k) :
    (k.totient : ℝ) = ∑ d ∈ k.divisorsAntidiagonal, (μ d.1 : ℝ) * d.2 := by
  symm
  exact (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun k => (k.totient : ℝ)) (g := fun k => (k : ℝ))).mp
      (fun n _ => by exact_mod_cast Nat.sum_totient n) k hk

private theorem sum_weighted_totient_swap (N : ℕ) (w : ℕ → ℝ) :
    (∑ k ∈ Icc 1 N, w k * (k.totient : ℝ)) =
      ∑ d ∈ Icc 1 N, ∑ j ∈ Icc 1 (N/d), w (d*j) * ((μ d : ℝ) * j) := by
  calc
    _ = ∑ k ∈ Icc 1 N, ∑ pr ∈ k.divisorsAntidiagonal, w k * ((μ pr.1 : ℝ) * pr.2) := by
      apply sum_congr rfl
      intro k hk
      rw [totient_eq_moebius k (mem_Icc.mp hk).1, mul_sum]
    _ = _ := by
      rw [sum_sigma', sum_sigma']
      apply sum_bij (fun x _ => (⟨x.2.1, x.2.2⟩ : Σ _ : ℕ, ℕ))
      · rintro ⟨k,d,j⟩ hx
        obtain ⟨hk, hp⟩ := mem_sigma.mp hx
        have heq := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hd := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hp)
        have hj := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hp)
        have hprod : j*d ≤ N := by rw [Nat.mul_comm, heq]; exact (mem_Icc.mp hk).2
        exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd, (Nat.le_mul_of_pos_right _ hj).trans (by
            rw [heq]; exact (mem_Icc.mp hk).2)⟩,
          mem_Icc.mpr ⟨hj, (Nat.le_div_iff_mul_le hd).mpr hprod⟩⟩
      · rintro ⟨k,d,j⟩ hx ⟨k',d',j'⟩ hy heq
        have hd : d = d' := congrArg Sigma.fst heq
        have hj : j = j' := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) heq
        have hk := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hx).2).1
        have hk' := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hy).2).1
        change d*j = k at hk
        change d'*j' = k' at hk'
        have hkk' : k = k' := by rw [← hk, ← hk', hd, hj]
        subst d' j'
        exact congrArg (fun u => (⟨u, (d,j)⟩ : Σ _ : ℕ, ℕ × ℕ)) hkk'
      · rintro ⟨d,j⟩ hx
        obtain ⟨hd, hj⟩ := mem_sigma.mp hx
        obtain ⟨hd0, _⟩ := mem_Icc.mp hd
        obtain ⟨hj0, hjN⟩ := mem_Icc.mp hj
        have hk : 0 < d*j := Nat.mul_pos hd0 hj0
        have hkN : d*j ≤ N := by
          rw [Nat.mul_comm]
          exact (Nat.le_div_iff_mul_le hd0).mp hjN
        exact ⟨⟨d*j,d,j⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hk, hkN⟩,
          Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hk.ne'⟩⟩, rfl⟩
      · rintro ⟨k,j,d⟩ hp
        have hk := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hp).2).1
        change j*d = k at hk
        change w k * ((μ j : ℝ)*d) = w (j*d) * ((μ j : ℝ)*d)
        rw [hk]

private theorem sum_totient_swap (N : ℕ) :
    (∑ k ∈ Icc 1 N, (k.totient : ℝ)) =
      ∑ d ∈ Icc 1 N, ∑ j ∈ Icc 1 (N/d), (μ d : ℝ) * j := by
  simpa only [one_mul] using sum_weighted_totient_swap N (fun _ => 1)

private theorem sum_Icc_nat (m : ℕ) :
    (∑ j ∈ Icc 1 m, (j : ℝ)) = m*(m+1)/2 := by
  have he : Icc (1 : ℕ) m = Ioc 0 m := by
    ext j
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [he]
  clear he
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le m), ih]
    push_cast
    ring

private noncomputable def totientTerm (N d : ℕ) : ℝ :=
  (μ d : ℝ) * ((N/d : ℕ) : ℝ) * (((N/d : ℕ) : ℝ) + 1) / 2 / (N : ℝ)^2

private theorem normalized_sum_totient_eq_tsum (N : ℕ) :
    (∑ k ∈ Icc 1 N, (k.totient : ℝ)) / (N : ℝ)^2 = ∑' d, totientTerm N d := by
  rw [tsum_eq_sum (s := Icc 1 N), sum_totient_swap, div_eq_mul_inv, sum_mul]
  · apply sum_congr rfl
    intro d _
    rw [← mul_sum, sum_Icc_nat]
    unfold totientTerm
    ring
  · intro d hd
    by_cases hd0 : d = 0
    · simp [hd0, totientTerm]
    have hN : N < d := by rw [mem_Icc] at hd; omega
    simp [totientTerm, Nat.div_eq_of_lt hN]

private theorem tendsto_cast_nat_div_ratio (d : ℕ) (hd : 0 < d) :
    Tendsto (fun N : ℕ => ((N/d : ℕ) : ℝ)/(N : ℝ)) atTop (𝓝 (1/(d : ℝ))) := by
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hlow : ∀ᶠ N : ℕ in atTop, 1/(d : ℝ) - (N : ℝ)⁻¹ ≤ ((N/d : ℕ) : ℝ)/(N : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
    have he : ((N % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt N hd
    have hmod := congrArg (fun x : ℕ => (x : ℝ)) (Nat.mod_add_div N d)
    push_cast at hmod
    apply (le_div_iff₀ hN0).mpr
    field_simp
    nlinarith only [hmod, he]
  have hupp : ∀ᶠ N : ℕ in atTop, ((N/d : ℕ) : ℝ)/(N : ℝ) ≤ 1/(d : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
    have he : ((N/d : ℕ) : ℝ) * d ≤ N := by exact_mod_cast Nat.div_mul_le_self N d
    exact (div_le_div_iff₀ hN0 hd0).mpr (by simpa only [one_mul] using he)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))) tendsto_const_nhds hlow hupp

private theorem tendsto_totientTerm (d : ℕ) :
    Tendsto (fun N => totientTerm N d) atTop (𝓝 ((μ d : ℝ)/(2*(d : ℝ)^2))) := by
  by_cases hd : d = 0
  · simp [totientTerm, hd]
  let u := fun N : ℕ => ((N/d : ℕ) : ℝ)/(N : ℝ)
  have hu := tendsto_cast_nat_div_ratio d (Nat.pos_of_ne_zero hd)
  have hv := hu.add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht := (tendsto_const_nhds (x := (μ d : ℝ)/2)).mul (hu.mul hv)
  have he (N : ℕ) : totientTerm N d = (μ d : ℝ)/2 * (u N * (u N + (N : ℝ)⁻¹)) := by
    unfold totientTerm u
    ring
  simp_rw [he]
  convert ht using 2
  ring

private theorem totientTerm_norm_le (N d : ℕ) :
    ‖totientTerm N d‖ ≤ 1/(d : ℝ)^2 := by
  by_cases hq : N/d = 0
  · simp [totientTerm, hq]
  have hd : 0 < d := by
    by_contra! he
    interval_cases d
    simp at hq
  have hN : 0 < N := (Nat.pos_of_ne_zero hq).trans_le (Nat.div_le_self N d)
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have ha : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  let q := ((N/d : ℕ) : ℝ)
  have hq1 : 1 ≤ q := by
    dsimp [q]
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hq)
  have hb : q * d ≤ N := by
    dsimp [q]
    exact_mod_cast Nat.div_mul_le_self N d
  have hc : q ≤ (N : ℝ)/d := (le_div_iff₀ hd0).mpr hb
  have he : q*(q+1) ≤ 2*((N : ℝ)/d)^2 := by
    nlinarith only [hq1, hc, mul_nonneg (show 0 ≤ q by linarith) (show 0 ≤ q-1 by linarith),
      mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ q + (N : ℝ)/d by positivity)]
  change ‖(μ d : ℝ) * q * (q+1) / 2 / (N : ℝ)^2‖ ≤ _
  simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg (show 0 ≤ q by linarith),
    abs_of_nonneg (show 0 ≤ q+1 by linarith), abs_of_pos hN0, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  change |(μ d : ℝ)| * q * (q+1) / 2 / (N : ℝ)^2 ≤ _
  calc
    _ ≤ 1 * q * (q+1) / 2 / (N : ℝ)^2 := by gcongr
    _ ≤ (2*((N : ℝ)/d)^2) / 2 / (N : ℝ)^2 := by
      rw [one_mul]
      gcongr
    _ = _ := by field_simp

private theorem tsum_moebius_weight :
    (∑' d : ℕ, (μ d : ℝ)/(2*(d : ℝ)^2)) = 3/Real.pi^2 := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have hm := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs, riemannZeta_two] at hm
  have hsum : LSeries (fun d => (μ d : ℂ)) 2 =
      2 * ((∑' d : ℕ, (μ d : ℝ)/(2*(d : ℝ)^2)) : ℂ) := by
    rw [LSeries, ← tsum_mul_left]
    apply tsum_congr
    intro d
    rw [LSeries.term_def]
    by_cases hd : d = 0
    · simp [hd]
    · rw [ite_eq_right hd, Complex.cpow_two]
      push_cast
      have hc : (d : ℂ) ≠ 0 := by exact_mod_cast hd
      field_simp
  rw [hsum] at hm
  have he : (Real.pi^2/6) * (2 * (∑' d : ℕ, (μ d : ℝ)/(2*(d : ℝ)^2))) = 1 := by
    exact_mod_cast hm
  apply (eq_div_iff (pow_ne_zero _ Real.pi_ne_zero)).mpr
  linarith only [he]

/-- The leading constant of the summatory totient function on natural cutoffs. -/
theorem tendsto_totient_sum_div_sq :
    Tendsto (fun N : ℕ => (∑ k ∈ Icc 1 N, (k.totient : ℝ)) / (N : ℝ)^2)
      atTop (𝓝 (3/Real.pi^2)) := by
  simp_rw [normalized_sum_totient_eq_tsum]
  rw [← tsum_moebius_weight]
  apply tendsto_tsum_of_dominated_convergence _ tendsto_totientTerm
    (Filter.Eventually.of_forall totientTerm_norm_le)
  simpa only [one_div] using (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))

/-- Summatory totient mass up to a real multiple of the scaling parameter. -/
theorem tendsto_totient_sum_scaled {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 ⌊x * n⌋₊, (k.totient : ℝ)) / (n : ℝ)^2)
      atTop (𝓝 (3/Real.pi^2 * x^2)) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp
  have htop := tendsto_nat_floor_mul_atTop x h
  have h1 := tendsto_totient_sum_div_sq.comp htop
  have h2 := (tendsto_nat_floor_mul_div_atTop hx).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine (h1.mul (h2.pow 2)).congr' ?_
  filter_upwards [htop.eventually (eventually_gt_atTop (0 : ℕ))] with n hn
  change ((∑ k ∈ Icc 1 ⌊x * n⌋₊, (k.totient : ℝ)) / (⌊x * n⌋₊ : ℝ)^2) *
    ((⌊x * n⌋₊ : ℝ)/(n : ℝ))^2 =
      (∑ k ∈ Icc 1 ⌊x * n⌋₊, (k.totient : ℝ)) / (n : ℝ)^2
  have hn0 : (⌊x * n⌋₊ : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [div_pow]
  exact div_mul_div_cancel₀ (pow_ne_zero _ hn0)

/-- Limiting totient mass on a scaled interval, the step-function case of the
weighted sum used by the signed clearer. -/
theorem tendsto_totient_sum_panel {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Tendsto (fun n : ℕ =>
      (∑ k ∈ Ioc ⌊a * n⌋₊ ⌊b * n⌋₊, (k.totient : ℝ)) / (n : ℝ)^2)
      atTop (𝓝 (3/Real.pi^2 * (b^2-a^2))) := by
  rw [mul_sub]
  refine ((tendsto_totient_sum_scaled (ha.trans hab)).sub
    (tendsto_totient_sum_scaled ha)).congr fun n => ?_
  have hle : ⌊a * n⌋₊ ≤ ⌊b * n⌋₊ := Nat.floor_mono
    (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg n))
  have hsum := sum_Ioc_consecutive (fun k : ℕ => (k.totient : ℝ))
    (Nat.zero_le ⌊a * n⌋₊) hle
  have hIoc (m : ℕ) : Ioc 0 m = Icc 1 m := by
    ext j
    simp only [mem_Ioc, mem_Icc]
    omega
  simp only [hIoc] at hsum
  rw [← sub_div, ← hsum]
  ring

private theorem sum_sq_Icc_nat (m : ℕ) :
    (∑ j ∈ Icc 1 m, (j : ℝ)^2) = m*(m+1)*(2*m+1)/6 := by
  have he : Icc (1 : ℕ) m = Ioc 0 m := by
    ext j
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [he]
  clear he
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le m), ih]
    push_cast
    ring

private noncomputable def totientMomentTerm (N d : ℕ) : ℝ :=
  let q := ((N/d : ℕ) : ℝ)
  (μ d : ℝ) * d * (q*(q+1)*(2*q+1)/6) / (N : ℝ)^3

private theorem normalized_moment_eq_tsum (N : ℕ) :
    (∑ k ∈ Icc 1 N, (k : ℝ)*k.totient) / (N : ℝ)^3 = ∑' d, totientMomentTerm N d := by
  rw [tsum_eq_sum (s := Icc 1 N), sum_weighted_totient_swap, div_eq_mul_inv, sum_mul]
  · apply sum_congr rfl
    intro d _
    have he : (∑ j ∈ Icc 1 (N/d), ((d*j : ℕ) : ℝ) * ((μ d : ℝ)*j)) =
        ((μ d : ℝ)*d) * ∑ j ∈ Icc 1 (N/d), (j : ℝ)^2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      push_cast
      ring
    rw [he, sum_sq_Icc_nat]
    unfold totientMomentTerm
    ring
  · intro d hd
    by_cases hd0 : d = 0
    · simp [hd0, totientMomentTerm]
    have hN : N < d := by rw [mem_Icc] at hd; omega
    simp [totientMomentTerm, Nat.div_eq_of_lt hN]

private theorem tendsto_totientMomentTerm (d : ℕ) :
    Tendsto (fun N => totientMomentTerm N d) atTop (𝓝 ((μ d : ℝ)/(3*(d : ℝ)^2))) := by
  by_cases hd : d = 0
  · simp [totientMomentTerm, hd]
  let u := fun N : ℕ => ((N/d : ℕ) : ℝ)/(N : ℝ)
  have hu := tendsto_cast_nat_div_ratio d (Nat.pos_of_ne_zero hd)
  have hi := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hv := hu.add hi
  have hw := (hu.const_mul 2).add hi
  have ht := (tendsto_const_nhds (x := (μ d : ℝ)*d/6)).mul ((hu.mul hv).mul hw)
  have he (N : ℕ) : totientMomentTerm N d = ((μ d : ℝ)*d/6) *
      ((u N * (u N + (N : ℝ)⁻¹)) * (2*u N + (N : ℝ)⁻¹)) := by
    unfold totientMomentTerm u
    ring
  simp_rw [he]
  convert ht using 2
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  field_simp
  ring

private theorem totientMomentTerm_norm_le (N d : ℕ) :
    ‖totientMomentTerm N d‖ ≤ 1/(d : ℝ)^2 := by
  by_cases hq : N/d = 0
  · simp [totientMomentTerm, hq]
  have hd : 0 < d := by
    by_contra! he
    interval_cases d
    simp at hq
  have hN : 0 < N := (Nat.pos_of_ne_zero hq).trans_le (Nat.div_le_self N d)
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have ha : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  let q := ((N/d : ℕ) : ℝ)
  have hq1 : 1 ≤ q := by
    dsimp [q]
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hq)
  have hb : q * d ≤ N := by
    dsimp [q]
    exact_mod_cast Nat.div_mul_le_self N d
  have hc : q ≤ (N : ℝ)/d := (le_div_iff₀ hd0).mpr hb
  have he : q*(q+1)*(2*q+1)/6 ≤ ((N : ℝ)/d)^3 := by
    refine (show q*(q+1)*(2*q+1)/6 ≤ q^3 by
      nlinarith only [hq1, mul_nonneg (show 0 ≤ q-1 by linarith) (sq_nonneg q),
        mul_nonneg (show 0 ≤ q-1 by linarith) (show 0 ≤ q by linarith)]).trans ?_
    gcongr
  change ‖(μ d : ℝ) * d * (q*(q+1)*(2*q+1)/6) / (N : ℝ)^3‖ ≤ _
  have hpoly : 0 ≤ q*(q+1)*(2*q+1)/6 :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by norm_num)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_nonneg hpoly, abs_pow, abs_of_pos hd0,
    abs_of_pos hN0]
  calc
    _ ≤ 1 * d * ((N : ℝ)/d)^3 / (N : ℝ)^3 := by gcongr
    _ = _ := by field_simp

/-- The first moment of totient mass. Together with the zeroth moment this
computes the limit of every affine profile on a fixed panel. -/
theorem tendsto_totient_moment_div_cube :
    Tendsto (fun N : ℕ => (∑ k ∈ Icc 1 N, (k : ℝ)*k.totient) / (N : ℝ)^3)
      atTop (𝓝 (2/Real.pi^2)) := by
  have hweight : (∑' d : ℕ, (μ d : ℝ)/(3*(d : ℝ)^2)) = 2/Real.pi^2 := by
    calc
      _ = (2/3 : ℝ) * (∑' d : ℕ, (μ d : ℝ)/(2*(d : ℝ)^2)) := by
        rw [← tsum_mul_left]
        exact tsum_congr (fun _ => by ring)
      _ = _ := by rw [tsum_moebius_weight]; ring
  simp_rw [normalized_moment_eq_tsum]
  rw [← hweight]
  apply tendsto_tsum_of_dominated_convergence _ tendsto_totientMomentTerm
    (Filter.Eventually.of_forall totientMomentTerm_norm_le)
  simpa only [one_div] using (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))

theorem tendsto_totient_moment_scaled {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 ⌊x*n⌋₊, (k : ℝ)*k.totient) / (n : ℝ)^3)
      atTop (𝓝 (2/Real.pi^2*x^3)) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp
  have htop := tendsto_nat_floor_mul_atTop x h
  have h1 := tendsto_totient_moment_div_cube.comp htop
  have h2 := (tendsto_nat_floor_mul_div_atTop hx).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine (h1.mul (h2.pow 3)).congr' ?_
  filter_upwards [htop.eventually (eventually_gt_atTop (0 : ℕ))] with n hn
  change ((∑ k ∈ Icc 1 ⌊x*n⌋₊, (k : ℝ)*k.totient) / (⌊x*n⌋₊ : ℝ)^3) *
    ((⌊x*n⌋₊ : ℝ)/(n : ℝ))^3 =
      (∑ k ∈ Icc 1 ⌊x*n⌋₊, (k : ℝ)*k.totient) / (n : ℝ)^3
  have hn0 : (⌊x*n⌋₊ : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [div_pow]
  exact div_mul_div_cancel₀ (pow_ne_zero _ hn0)

theorem tendsto_totient_moment_panel {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Tendsto (fun n : ℕ =>
      (∑ k ∈ Ioc ⌊a*n⌋₊ ⌊b*n⌋₊, (k : ℝ)*k.totient) / (n : ℝ)^3)
      atTop (𝓝 (2/Real.pi^2 * (b^3-a^3))) := by
  rw [mul_sub]
  refine ((tendsto_totient_moment_scaled (ha.trans hab)).sub
    (tendsto_totient_moment_scaled ha)).congr fun n => ?_
  have hle : ⌊a*n⌋₊ ≤ ⌊b*n⌋₊ := Nat.floor_mono
    (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg n))
  have hsum := sum_Ioc_consecutive (fun k : ℕ => (k : ℝ)*k.totient)
    (Nat.zero_le ⌊a*n⌋₊) hle
  have hIoc (m : ℕ) : Ioc 0 m = Icc 1 m := by
    ext j
    simp only [mem_Ioc, mem_Icc]
    omega
  simp only [hIoc] at hsum
  rw [← sub_div, ← hsum]
  ring

/-- Totient-weighted limit of an affine profile on one panel. -/
theorem tendsto_totient_affine_panel {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (u v : ℝ) :
    Tendsto (fun n : ℕ => (∑ k ∈ Ioc ⌊a*n⌋₊ ⌊b*n⌋₊,
      (k.totient : ℝ)*(u*((k : ℝ)/n)+v))/(n : ℝ)^2) atTop
      (𝓝 (u * (2/Real.pi^2 * (b^3-a^3)) + v * (3/Real.pi^2 * (b^2-a^2)))) := by
  refine (((tendsto_totient_moment_panel ha hab).const_mul u).add
    ((tendsto_totient_sum_panel ha hab).const_mul v)).congr (fun n => ?_)
  simp only [div_eq_mul_inv, mul_sum, sum_mul, mul_add, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring

private noncomputable def inverseMomentTerm (N d : ℕ) : ℝ :=
  ((μ d : ℝ)/d) * (((N/d : ℕ) : ℝ)/N)

private theorem normalized_inverseMoment_eq_tsum (N : ℕ) :
    (∑ k ∈ Icc 1 N, (k.totient : ℝ)/k)/(N : ℝ) = ∑' d, inverseMomentTerm N d := by
  have hW := sum_weighted_totient_swap N (fun k => (k : ℝ)⁻¹)
  have hleft : (∑ k ∈ Icc 1 N, (k.totient : ℝ)/k) =
      ∑ k ∈ Icc 1 N, (k : ℝ)⁻¹ * k.totient := by
    apply sum_congr rfl
    intro k _
    rw [div_eq_mul_inv, mul_comm]
  rw [hleft, hW, tsum_eq_sum (s := Icc 1 N), div_eq_mul_inv, sum_mul]
  · apply sum_congr rfl
    intro d hd
    have hsum : (∑ j ∈ Icc 1 (N/d), ((d*j : ℕ) : ℝ)⁻¹ * ((μ d : ℝ)*j)) =
        (μ d : ℝ)/d * ((N/d : ℕ) : ℝ) := by
      have he : (∑ j ∈ Icc 1 (N/d), ((d*j : ℕ) : ℝ)⁻¹ * ((μ d : ℝ)*j)) =
          ∑ _j ∈ Icc 1 (N/d), (μ d : ℝ)/d := by
        apply sum_congr rfl
        intro j hj
        have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (mem_Icc.mp hd).1)
        have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (mem_Icc.mp hj).1)
        push_cast
        field_simp
      rw [he, sum_const, nsmul_eq_mul]
      have hc : (Icc 1 (N/d)).card = N/d := by simp
      rw [hc, mul_comm]
    rw [hsum, inverseMomentTerm, div_eq_mul_inv, mul_assoc]
    rfl
  · intro d hd
    by_cases hd0 : d = 0
    · simp [hd0, inverseMomentTerm]
    have hN : N < d := by rw [mem_Icc] at hd; omega
    simp [inverseMomentTerm, Nat.div_eq_of_lt hN]

private theorem tendsto_inverseMomentTerm (d : ℕ) :
    Tendsto (fun N => inverseMomentTerm N d) atTop (𝓝 ((μ d : ℝ)/(d : ℝ)^2)) := by
  by_cases hd : d = 0
  · simp [inverseMomentTerm, hd]
  have h := (tendsto_cast_nat_div_ratio d (Nat.pos_of_ne_zero hd)).const_mul ((μ d : ℝ)/d)
  have he : ((μ d : ℝ)/d)*(1/(d : ℝ)) = (μ d : ℝ)/(d : ℝ)^2 := by ring
  rw [he] at h
  exact h

private theorem inverseMomentTerm_norm_le (N d : ℕ) :
    ‖inverseMomentTerm N d‖ ≤ 1/(d : ℝ)^2 := by
  by_cases hq : N/d = 0
  · simp [inverseMomentTerm, hq]
  have hd : 0 < d := by
    by_contra! he
    interval_cases d
    simp at hq
  have hN : 0 < N := (Nat.pos_of_ne_zero hq).trans_le (Nat.div_le_self N d)
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hdM : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hcast : ((N/d : ℕ) : ℝ)*d ≤ N := by exact_mod_cast Nat.div_mul_le_self N d
  have hQ : ((N/d : ℕ) : ℝ)/(N : ℝ) ≤ 1/(d : ℝ) :=
    (div_le_div_iff₀ hN0 hd0).mpr (by simpa only [one_mul] using hcast)
  unfold inverseMomentTerm
  simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hd0, abs_of_pos hN0,
    abs_of_nonneg (show 0 ≤ ((N/d : ℕ) : ℝ) from Nat.cast_nonneg _)]
  calc
    _ ≤ (1/(d : ℝ)) * (1/(d : ℝ)) := mul_le_mul
      (div_le_div_of_nonneg_right hdM hd0.le) hQ (by positivity) (by positivity)
    _ = _ := by ring

/-- The mean of the ratio of a totient to its argument. This handles the
reciprocal-order term in the small-order collision bound. -/
theorem tendsto_totient_inverseMoment_div :
    Tendsto (fun N : ℕ => (∑ k ∈ Icc 1 N, (k.totient : ℝ)/k)/(N : ℝ))
      atTop (𝓝 (6/Real.pi^2)) := by
  have hweight : (∑' d : ℕ, (μ d : ℝ)/(d : ℝ)^2) = 6/Real.pi^2 := by
    calc
      _ = (2 : ℝ) * (∑' d : ℕ, (μ d : ℝ)/(2*(d : ℝ)^2)) := by
        rw [← tsum_mul_left]
        exact tsum_congr (fun _ => by ring)
      _ = _ := by rw [tsum_moebius_weight]; ring
  simp_rw [normalized_inverseMoment_eq_tsum]
  rw [← hweight]
  apply tendsto_tsum_of_dominated_convergence _ tendsto_inverseMomentTerm
    (Filter.Eventually.of_forall inverseMomentTerm_norm_le)
  simpa only [one_div] using (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))

theorem tendsto_totient_inverseMoment_scaled {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ => (∑ k ∈ Icc 1 ⌊x*N⌋₊, (k.totient : ℝ)/k)/(N : ℝ))
      atTop (𝓝 (6/Real.pi^2*x)) := by
  have htop := tendsto_nat_floor_mul_atTop x hx
  have h₁ := tendsto_totient_inverseMoment_div.comp htop
  have h₂ := (tendsto_nat_floor_mul_div_atTop hx.le).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine (h₁.mul h₂).congr' ?_
  filter_upwards [htop.eventually (eventually_gt_atTop (0 : ℕ))] with N hN
  change ((∑ k ∈ Icc 1 ⌊x*N⌋₊, (k.totient : ℝ)/k)/(⌊x*N⌋₊ : ℝ)) *
    ((⌊x*N⌋₊ : ℝ)/(N : ℝ)) = _
  exact div_mul_div_cancel₀ (by exact_mod_cast hN.ne')

end LambertGap
