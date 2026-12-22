module

public import classify.Effective
public import classify.Fast
public import classify.SmallCert

@[expose] public section

noncomputable section
namespace PiSmall
open PiFractions PiIntegral Polynomial Real

def Valid (m a B : ℕ) (t : ℤ) : Prop :=
  ∃ (S : ℤ[X]) (c : ℤ), X^a * (1-X)^B = (1+X^2)*S + C c ∧
    (t : ℝ) = m * (J a B - (c:ℝ)*J 0 0)

def Scale (m a B y : ℕ) : Prop :=
  (y:ℝ) * (a+B+1).factorial = (m:ℝ) * a.factorial * B.factorial

theorem scaled {m a B y : ℕ} (h : Scale m a B y) :
    (y:ℝ) * (((a+B : ℕ) : ℝ)+1) * (a+B).choose B = m := by
  unfold Scale at h
  rw [Nat.factorial_succ, ← Nat.add_choose_mul_factorial_mul_factorial a B] at h
  push_cast at h ⊢
  have h1 : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos a).ne'
  have h2 : (B.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos B).ne'
  apply mul_right_cancel₀ h1
  apply mul_right_cancel₀ h2
  linear_combination h

theorem Jzero : J 0 0 = π/4 := by
  simp [J, kernel, Real.arctan_one]

theorem single {m a b d y : ℕ} {t : ℤ}
    (hm : 0 < m) (hn : 0 < a+2*b) (hd : d = m*2^b)
    (hv : Valid m a (2*b) t) (hy : Scale m a (2*b) y)
    (hg : Nat.gcd (4*t.natAbs) d ^ 2 < 2*d*y)
    {S : ℤ[X]} {c : ℤ} (he : X^a * (1-X)^(2*b) = (1+X^2)*S + C c) :
    let r := PiFractions.fraction (a+2*b) S.coeff c
    1 < (r.den:ℝ)^2 * |π - (r:ℝ)| := by
  obtain ⟨T,z,hT,ht⟩ := hv
  obtain ⟨h1,h2⟩ := PiDyadicParity.quotient_unique (PiDyadicParity.parity_of_identity T z hT) T z hT
  obtain ⟨h3,h4⟩ := PiDyadicParity.quotient_unique (PiDyadicParity.parity_of_identity S c he) S c he
  rw [h2, ← h4, Jzero] at ht
  let r := PiFractions.fraction (a+2*b) S.coeff c
  have hp : DividesOut a b S.coeff c := evaluate_all hn S c he
  have hc := PiDyadicParity.constant_abs (R := ℝ) S c he
  have ht' := ht
  unfold J at ht'
  rw [quotient_integral hp, add_sub_cancel_right] at ht'
  have hd' : (d:ℝ) = (m:ℝ)*|(c:ℝ)| := by rw [hc,hd]; push_cast; rfl
  have hr : |(r:ℝ)| * d = 4 * (t.natAbs:ℝ) := by
    have hnz : |(c:ℝ)| ≠ 0 := by rw [hc]; positivity
    dsimp [r, PiFractions.fraction]
    have habs : (t.natAbs:ℝ) = |(t:ℝ)| := by rw [← Int.cast_abs, ← Nat.cast_natAbs]
    rw [hd', habs, ht']
    push_cast
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<4), abs_mul (m:ℝ),
        show |(m:ℝ)| = (m:ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
    field_simp
  have hcross : r.num.natAbs * d = 4*t.natAbs * r.den := by
    rw [Rat.cast_def, abs_div, ← Int.cast_abs, ← Nat.cast_natAbs,
        abs_of_nonneg (Nat.cast_nonneg _), div_mul_eq_mul_div,
        div_eq_iff (by exact_mod_cast r.den_nz)] at hr
    exact_mod_cast hr
  have hdpos : 0 < d := by rw [hd]; positivity
  have hgd : d ∣ Nat.gcd (4*t.natAbs) d * r.den := by
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd (by rw [← hcross]; exact dvd_mul_left _ _) (dvd_mul_right _ _)
  have hq := Nat.le_of_dvd (mul_pos (Nat.gcd_pos_of_pos_right _ hdpos) r.den_pos) hgd
  have hq' : d < 2 * r.den^2 * y := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le d)
    calc
      d*d ≤ (Nat.gcd (4*t.natAbs) d * r.den)^2 := by rw [sq]; exact Nat.mul_le_mul hq hq
      _ < (2*d*y)*r.den^2 := by rw [mul_pow]; exact Nat.mul_lt_mul_of_pos_right hg (pow_pos r.den_pos _)
      _ = _ := by ring
  have eq : (2:ℝ)^b * |π - (r:ℝ)| = 4 * J a (2*b) := error_identity hp hc
  have hk : 1 / (((a+2*b : ℕ) : ℝ)+1) / ((a+2*b).choose (2*b) : ℝ) ≤ 2 * J a (2*b) :=
    kernel_bound a (2*b)
  have hc' : (0:ℝ) < (a+2*b).choose (2*b) := by exact_mod_cast Nat.choose_pos (by omega : 2*b ≤ a+2*b)
  have hscale : (y:ℝ) ≤ (m:ℝ) * (2 * J a (2*b)) := by
    convert mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg m) using 1
    rw [← mul_div_assoc, ← mul_div_assoc, mul_one, eq_div_iff hc'.ne', eq_div_iff (by positivity)]
    rw [mul_right_comm]
    exact scaled hy
  have hq'' : (d:ℝ) < 2 * (r.den:ℝ)^2 * y := by exact_mod_cast hq'
  change 1 < (r.den:ℝ)^2 * |π - (r:ℝ)|
  apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg d : (0:ℝ) ≤ d)
  rw [one_mul]
  refine hq''.trans_le ((mul_le_mul_of_nonneg_left hscale (by positivity : (0:ℝ) ≤ 2*(r.den:ℝ)^2)).trans_eq ?_)
  rw [hd', hc]
  linear_combination -(r.den:ℝ)^2 * m * eq

end PiSmall
