module

public import FibonacciBound.Sieve
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic

@[expose] public section

/- Final comparison for the ordinary irrationality exponent.
   Neither the exponent convention nor any analytic estimate is postulated. -/
set_option autoImplicit false
open Finset Filter
open scoped goldenRatio
noncomputable section
namespace MeasureScout
open Sieve

lemma phiExp_pos (x : ℝ) : 0 < phiExp x := Real.exp_pos _
lemma phiExp_mul (x y : ℝ) : phiExp x * phiExp y = phiExp (x+y) := by
  unfold phiExp
  rw [add_mul, Real.exp_add]

lemma phiExp_strict : StrictMono phiExp :=
  fun _ _ h => Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right h (Real.log_pos Real.one_lt_goldenRatio))

lemma phiExp_two : 2 < phiExp 2 := by
  unfold phiExp
  rw [two_mul, Real.exp_add, Real.exp_log Real.goldenRatio_pos, ← pow_two, Real.goldenRatio_sq]
  linarith [Real.one_lt_goldenRatio]

lemma phiExp_lg_pos {x : ℚ} (hx : 0 < x) : phiExp (lg x) = (x:ℝ) := by
  unfold phiExp lg
  rw [div_mul_cancel₀ _ (Real.log_pos Real.one_lt_goldenRatio).ne', Real.exp_log]
  exact_mod_cast hx

lemma absorb_linear (r : ℕ) : 420*(r:ℝ)+1 ≤ phiExp (2000*r) := by
  have hφ : (3:ℝ)/2 ≤ φ := by
    nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  have hi : φ⁻¹ ≤ (2:ℝ)/3 := by
    rw [inv_eq_one_div,div_le_iff₀ Real.goldenRatio_pos]
    linarith
  have hl : 1/3 ≤ Real.log φ := by
    linarith [Real.one_sub_inv_le_log_of_pos Real.goldenRatio_pos]
  refine le_trans ?_ (Real.add_one_le_exp _)
  nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) r)]

/-- The second estimate controls the ratio directly. No lower bound for the multiplier is used. -/
theorem certified_forms {P M : List ℕ} (h : Certificate P M) (r : ℕ) :
    ∃ A B : ℤ, 0 < (A:ℝ)*xi-B ∧
      (A:ℝ)*xi-B ≤ phiExp (-(16*(49-(cost P-cost M)))*(r:ℝ)^2 + (80*M.length+8)*r + 3) ∧
      |(A:ℝ)| ≤ ((A:ℝ)*xi-B) * phiExp (1556*(r:ℝ)^2 + 2200*r) := by
  obtain ⟨A,B,hA,hB⟩ := Sieve.integer h (4*r)
  have ha : (multiplier P M (4*r) : ℝ) * (coeff (4*r) : ℝ) = A := by
    rw [← Rat.cast_mul]
    exact_mod_cast hA
  have hb : (multiplier P M (4*r) : ℝ) * (finitePart (4*r) : ℝ) = B := by
    rw [← Rat.cast_mul]
    exact_mod_cast hB
  have hp : 0 < (multiplier P M (4*r) : ℝ) := by exact_mod_cast multiplier_pos P M _
  have hm := phiExp_mono (multiplier_cost h (4*r))
  rw [phiExp_lg_pos (multiplier_pos _ _ _)] at hm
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

/-- If an integer linear form is small enough, even its own slope is harmless. -/
theorem separate {x : ℝ} {A B p : ℤ} {q : ℕ} (hq : 0 < (q:ℝ))
    (hpos : 0 < (A:ℝ)*x - B) (hsmall : 2 * (q:ℝ) * (A*x-B) < 1) :
    (A:ℝ)*x - B ≤ |(A:ℝ)| * |x - (p:ℝ)/q| := by
  rw [← abs_mul]
  have he : (q:ℝ) * ((A:ℝ)*x-B) - q * (A * (x - (p:ℝ)/q)) = ↑(A*p - (q:ℤ)*B) := by
    push_cast
    field_simp
    ring
  by_cases h : A*p - (q:ℤ)*B = 0
  · rw [h, Int.cast_zero] at he
    rw [← mul_left_cancel₀ hq.ne' (sub_eq_zero.mp he), abs_of_pos hpos]
  · have hv : 1 ≤ |(↑(A*p - (q:ℤ)*B) : ℝ)| := by exact_mod_cast Int.one_le_abs h
    rw [← he] at hv
    have hd := hv.trans (abs_sub _ _)
    rw [abs_of_pos (mul_pos hq hpos), abs_mul, abs_of_pos hq] at hd
    exact le_of_mul_le_mul_left (by linarith) hq

def spacing (a b r : ℝ) := a*r^2-b*r-8

theorem choose_index {a b w : ℝ} (ha : 0 < a) (hb : 8 ≤ b) (hw : 1556/a < w) :
    ∃ L : ℝ, ∀ t : ℝ, L ≤ t → ∃ r : ℕ, t < spacing a b r ∧
      1556*(r:ℝ)^2+2200*r < t*w := by
  classical
  have hgap : 0 < a*w - 1556 := by linarith [(div_lt_iff₀ ha).mp hw]
  have hw0 : 0 < w := lt_trans (by positivity) hw
  obtain ⟨R,hR⟩ := exists_nat_gt (((2*a+b)*w+2200)/(a*w - 1556))
  replace hR := (div_lt_iff₀ hgap).mp hR
  refine ⟨a*(R:ℝ)^2, ?_⟩
  intro t ht
  have he : ∃ r : ℕ, t < spacing a b r := by
    obtain ⟨r,hr⟩ := exists_nat_gt (|(|t|+9+b)/a|+1)
    have hl : (|t|+9+b)/a < (r:ℝ) := by linarith [le_abs_self ((|t|+9+b)/a)]
    have h1 : 1 < (r:ℝ) := by linarith [abs_nonneg ((|t|+9+b)/a)]
    refine ⟨r,?_⟩
    unfold spacing
    have hm := mul_lt_mul_of_pos_right ((div_lt_iff₀ ha).mp hl) (show (0:ℝ) < r by linarith)
    have hk := mul_le_mul_of_nonneg_left h1.le (abs_nonneg t)
    linarith [le_abs_self t]
  let r : ℕ := Nat.find he
  have hr : t < spacing a b r := Nat.find_spec he
  have hRr : R < r := by
    by_contra! h
    have hl : (r:ℝ) ≤ (R:ℝ) := by exact_mod_cast h
    have hp : (0:ℝ) ≤ r := by positivity
    unfold spacing at hr
    linarith [mul_le_mul_of_nonneg_left ((sq_le_sq₀ hp (by positivity)).mpr hl) ha.le,
      mul_nonneg (show 0 ≤ b by linarith) hp]
  have hs : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hprev : spacing a b ((r-1:ℕ):ℝ) ≤ t :=
    le_of_not_gt (Nat.find_min he (show r-1 < r by omega))
  rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hprev
  have hh : ((2*a+b)*w+2200)*(r:ℝ) < r*(a*w-1556)*r := by
    have hR' : (R:ℝ) < r := by exact_mod_cast hRr
    exact mul_lt_mul_of_pos_right (hR.trans (mul_lt_mul_of_pos_right hR' hgap)) hs
  refine ⟨r,hr,?_⟩
  unfold spacing at hprev
  linarith only [mul_le_mul_of_nonneg_right hprev hw0.le,hh,
    mul_pos (show 0 < a+b-8 by linarith) hw0]


/-- This lower bound holds for all integer numerators. Reduction is unnecessary. -/
theorem denominator_bound {P M : List ℕ} (h : Certificate P M) (hc : cost P-cost M < 49)
    (w : ℝ) (hw : 1556 / (16*(49-(cost P-cost M))) < w) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q → ∀ p : ℤ, (q:ℝ)^(-w) < |xi - p/q| := by
  obtain ⟨L,hL⟩ := choose_index (by linarith : 0 < 16*(49-(cost P-cost M)))
    (by linarith [Nat.cast_nonneg (α := ℝ) M.length] : (8:ℝ) ≤ 80*M.length+8) hw
  obtain ⟨N,hN⟩ := exists_nat_gt (phiExp L)
  refine ⟨N,?_⟩
  intro q hq p
  have hqt : phiExp L < (q:ℝ) := hN.trans_le (by exact_mod_cast hq)
  have hq0 := (phiExp_pos L).trans hqt
  let t := Real.log (q:ℝ) / Real.log φ
  have he : phiExp t = (q:ℝ) := by
    unfold phiExp t
    rw [div_mul_cancel₀ _ (Real.log_pos Real.one_lt_goldenRatio).ne',Real.exp_log hq0]
  have ht : L ≤ t := (phiExp_strict.lt_iff_lt.mp (he.symm ▸ hqt : phiExp L < phiExp t)).le
  obtain ⟨r,hr,hcost⟩ := hL t ht
  obtain ⟨A,B,hpos,herr,hsize⟩ := certified_forms h r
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


theorem xi_series : xi = ∑' i : ℕ, 1 / (Nat.fib (i+1) : ℝ) := by
  have h := reciprocal_summable.sum_add_tsum_nat_add 1
  rw [sum_range_one, show reciprocal 0 = 0 by simp [reciprocal,F], zero_add] at h
  simpa [xi,reciprocal,F] using h.symm

theorem irrational_of_bound (w : ℝ) (h : ∃ N : ℕ, ∀ q : ℕ, N ≤ q → ∀ p : ℤ,
    (q:ℝ)^(-w) < |xi - p/q|) : Irrational xi := by
  rw [irrational_iff_ne_rational]
  intro a b hb hz
  obtain ⟨N,hN⟩ := h
  let q := (N+1)*b.natAbs^2
  let p := ((N:ℤ)+1)*b*a
  have hq : N+1 ≤ q := Nat.le_mul_of_pos_right _ (pow_pos (Int.natAbs_pos.mpr hb) 2)
  have hpos : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hd := hN q (by omega) p
  have he : xi = (p:ℝ)/q := by
    rw [hz]
    unfold p q
    have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    field_simp
  rw [he, sub_self, abs_zero] at hd
  exact (Real.rpow_pos_of_pos hpos _).not_gt hd

/-- Upper bound using the same frequent-denominator convention as the
    curve-period theorem, with the target written out starting at F₁. -/
theorem certified_exponent {P M : List ℕ} (h : Certificate P M) (hc : cost P-cost M < 49) :
    let x := ∑' j : ℕ, 1 / (Nat.fib (j+1) : ℝ)
    Irrational x ∧
      (⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ p : ℤ,
        x ≠ p/q ∧ |x-p/q| < q^(-w)), (w : EReal)) ≤ ((1556 / (16*(49-(cost P-cost M))):ℝ) : EReal) := by
  dsimp only
  rw [← xi_series]
  refine ⟨irrational_of_bound _ (denominator_bound h hc _ (lt_add_one _)), iSup_le ?_⟩
  intro w
  apply iSup_le
  intro hf
  rw [EReal.coe_le_coe_iff]
  by_contra! hw
  obtain ⟨N,hN⟩ := denominator_bound h hc w hw
  obtain ⟨q,hq,p,_,hp⟩ := frequently_atTop.mp hf N
  exact (hN q hq p).asymm hp

end MeasureScout
