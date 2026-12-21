module

public import Cost

/- Apply the asymptotic multiplier to the established raw linear forms. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Finset Filter Topology
namespace MeasureScout.Exact

open Density Savings Clearing
open scoped goldenRatio

lemma C_lt : C < 49 := by
  have h : C ≤ c*64 := by
    refine le_of_tendsto_of_tendsto' mult_asymp base_limit (fun n => ?_)
    exact div_le_div_of_nonneg_right (by simpa using partial_bound n 0) (sq_nonneg _)
  refine h.trans_lt ?_
  unfold c
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_gt_d2]

theorem forms (D : ℝ) (r : ℕ) (hD : lg (mult (4*r)) ≤ D * ((4*r:ℕ):ℝ)^2) :
    ∃ A B : ℤ, 0 < (A:ℝ)*xi-B ∧
      (A:ℝ)*xi-B ≤ phiExp (-(16*(49-D))*(r:ℝ)^2 + 8*r + 3) ∧
      |(A:ℝ)| ≤ ((A:ℝ)*xi-B) * phiExp (1556*(r:ℝ)^2 + 2200*r) := by
  obtain ⟨A,B,hA,hB⟩ := Clearing.integer (4*r)
  have ha : (mult (4*r) : ℝ) * (coeff (4*r) : ℝ) = A := by
    rw [← Rat.cast_mul]
    exact_mod_cast hA
  have hb : (mult (4*r) : ℝ) * (finitePart (4*r) : ℝ) = B := by
    rw [← Rat.cast_mul]
    exact_mod_cast hB
  have hp : 0 < (mult (4*r) : ℝ) := by exact_mod_cast mult_pos _
  have hm := phiExp_mono hD
  rw [phiExp_lg_pos (mult_pos _)] at hm
  have hu := raw_remainder (n := 4*r) (by omega)
  have hv := raw_coefficient (4*r)
  push_cast at hu hv hm
  have he := lt_of_lt_of_le (phiExp_pos _) hu.1
  refine ⟨A,B,?_⟩
  rw [← ha, ← hb, mul_assoc, ← mul_sub, abs_mul, abs_of_pos hp]
  refine ⟨mul_pos hp he,?_,?_⟩
  · refine le_trans (mul_le_mul hm hu.2 he.le (phiExp_pos _).le) ?_
    rw [phiExp_mul]
    apply phiExp_mono
    linarith [Nat.cast_nonneg (α := ℝ) r]
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    refine hv.trans ?_
    have hh : (7:ℝ)*(4*r)+1 ≤ phiExp (2000*r) := by linarith [absorb_linear r,Nat.cast_nonneg (α := ℝ) r]
    refine (mul_le_mul_of_nonneg_right hh (phiExp_pos _).le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hu.1 (phiExp_pos _).le)
    rw [phiExp_mul,phiExp_mul]
    apply phiExp_mono
    linarith [Nat.cast_nonneg (α := ℝ) r]

theorem at_cost {D : ℝ} (hD : C < D) (hc : D < 49)
    (w : ℝ) (hw : 1556 / (16*(49-D)) < w) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q → ∀ p : ℤ, (q:ℝ)^(-w) < |xi - p/q| := by
  obtain ⟨L,hL⟩ := choose_index (by linarith : 0 < 16*(49-D))
    (le_refl (8:ℝ)) hw
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((mult_asymp.eventually (gt_mem_nhds hD)).and
    (eventually_gt_atTop (0:ℕ)))
  let a := 16*(49-D)
  have ha : 0 < a := by unfold a; linarith
  let L' := max L (a*(K:ℝ)^2)
  obtain ⟨N,hN⟩ := exists_nat_gt (phiExp L')
  refine ⟨N,?_⟩
  intro q hq p
  have hqt : phiExp L' < (q:ℝ) := hN.trans_le (by exact_mod_cast hq)
  have hq0 := (phiExp_pos L').trans hqt
  let t := Real.log (q:ℝ) / Real.log φ
  have he : phiExp t = (q:ℝ) := by
    unfold phiExp t
    rw [div_mul_cancel₀ _ (Real.log_pos Real.one_lt_goldenRatio).ne',Real.exp_log hq0]
  have ht : L' ≤ t := (phiExp_strict.lt_iff_lt.mp (he.symm ▸ hqt : phiExp L' < phiExp t)).le
  obtain ⟨r,hr,hcost⟩ := hL t ((le_max_left _ _).trans ht)
  have hkr : K ≤ r := by
    by_contra! h
    have h' : (r:ℝ) ≤ (K:ℝ) := by exact_mod_cast h.le
    have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h' 2) ha.le
    have hl : a*(K:ℝ)^2 ≤ t := (le_max_right _ _).trans ht
    change t < spacing a 8 r at hr
    unfold spacing at hr
    linarith [Nat.cast_nonneg (α:=ℝ) r]
  obtain ⟨hlt,hp⟩ := hK (4*r) (by omega)
  have hh := (div_lt_iff₀ (pow_pos (show (0:ℝ) < ((4*r:ℕ):ℝ) by exact_mod_cast hp) 2)).mp hlt
  obtain ⟨A,B,hpos,herr,hsize⟩ := forms D r hh.le
  have hsmall : 2*(q:ℝ)*(A*xi-B) < 1 := by
    have hle := mul_le_mul (mul_le_mul_of_nonneg_right phiExp_two.le hq0.le) herr hpos.le
      (mul_pos (phiExp_pos _) hq0).le
    rw [← he,phiExp_mul,phiExp_mul] at hle
    rw [he] at hle
    apply lt_of_le_of_lt hle
    unfold phiExp
    apply Real.exp_lt_one_iff.mpr
    apply mul_neg_of_neg_of_pos _ (Real.log_pos Real.one_lt_goldenRatio)
    unfold spacing at hr
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hD := separate (p := p) hq0 hpos hsmall
  have hd := hD.trans (mul_le_mul_of_nonneg_right hsize (abs_nonneg _))
  have hratio : 1 ≤ phiExp (1556*(r:ℝ)^2+2200*r) * |xi-p/q| := by
    rw [mul_assoc] at hd
    exact (le_mul_iff_one_le_right hpos).mp hd
  have hexp : phiExp (t*w) = (q:ℝ) ^ w := by
    unfold phiExp t
    rw [Real.rpow_def_of_pos hq0]
    congr 1
    field_simp [(Real.log_pos Real.one_lt_goldenRatio).ne']
  rw [Real.rpow_neg hq0.le,← hexp]
  have ha : 0 < |xi-p/q| := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (phiExp_pos (1556*(r:ℝ)^2+2200*r)).le h
    linarith
  rw [← one_div, div_lt_iff₀ (phiExp_pos _),mul_comm]
  exact hratio.trans_lt (mul_lt_mul_of_pos_right (phiExp_strict hcost) ha)


theorem bound (w : ℝ) (hw : 1556 / (16 * (49-C)) < w) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q → ∀ p : ℤ, (q:ℝ)^(-w) < |xi - p/q| := by
  have hm : 0 < 16 * (49-C) := by linarith [C_lt]
  have hwpos : 0 < w := lt_trans (by positivity) hw
  have h1 : C < 49 - 1556/(16*w) := by
    rw [lt_sub_comm, div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hm).mp hw]
  obtain ⟨D,hD,hD'⟩ := exists_between h1
  have hc : D < 49 := by linarith [show 0 < 1556/(16*w) by positivity]
  apply at_cost hD hc
  rw [div_lt_iff₀ (by linarith)]
  rw [lt_sub_comm, div_lt_iff₀ (by positivity)] at hD'
  linarith

theorem exponent_bound :
    let x := ∑' j : ℕ, 1 / (Nat.fib (j+1) : ℝ)
    Irrational x ∧
      (⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ p : ℤ,
        x ≠ p/q ∧ |x-p/q| < q^(-w)), (w : EReal)) ≤ ((1556 / (16*(49-C)):ℝ) : EReal) := by
  dsimp only
  rw [← xi_series]
  refine ⟨irrational_of_bound _ (bound _ (lt_add_one _)), iSup_le ?_⟩
  intro w
  apply iSup_le
  intro hf
  rw [EReal.coe_le_coe_iff]
  by_contra! hw
  obtain ⟨N,hN⟩ := bound w hw
  obtain ⟨q,hq,p,_,hp⟩ := frequently_atTop.mp hf N
  exact (hN q hq p).asymm hp

end MeasureScout.Exact
