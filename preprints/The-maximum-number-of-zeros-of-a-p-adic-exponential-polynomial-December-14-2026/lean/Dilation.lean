module

public import FieldBlock
public import Winner

@[expose] public section

/-!
# Dilation of a winning recurrence

Substitute `(X ^ q - X) / u` in the transformed recurrence and multiply
by `X ^ r`. Each occurrence of a root contributes its own linear factor.
The binomial coefficients compensate for carries in the digit sums of
the lower terms, so only the top monomial determines the winning norm.
-/

namespace Expo.Third

open Polynomial Finset Ball Recurrence

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] {R : Type*} [CommRing R]

/-- A factor for every occurrence of a root, including repetitions. -/
private theorem pullback_factors (ι : R →+* K) (l : List R) (z : R → R) (P : K[X])
    (hz : ∀ x ∈ l, P.eval (ι x) = ι (z x)) :
    (l.map (fun x => X - C x)).prod.map ι ∣
      aeval P (((l.map z).map (fun x => X - C x)).prod.map ι) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, Polynomial.map_mul, List.map_cons, List.map_cons,
      List.prod_cons, Polynomial.map_mul, map_mul]
    refine mul_dvd_mul ?_ (ih fun a ha => hz a (List.mem_cons_of_mem _ ha))
    rw [Polynomial.map_sub, map_X, map_C, Polynomial.map_sub, map_X, map_C,
      map_sub, aeval_X, aeval_C]
    change X - C (ι x) ∣ P - C (ι (z x))
    rw [← hz x (by simp)]
    exact X_sub_C_dvd_sub_C_eval

/-- Compose the original functional with substitution and multiplication
by a fixed monomial. -/
private theorem pullback_recurs (ι : R →+* K) (l : List R) (z : R → R) (P : K[X])
    (hz : ∀ x ∈ l, P.eval (ι x) = ι (z x)) (A : ℕ → K)
    (hrec : Endpoint.Recurs (functional A) ((l.map (fun x => X - C x)).prod.map ι))
    (r : ℕ) :
    Endpoint.Recurs (functional (fun j : ℕ => functional A (X ^ r * P ^ j)))
      (((l.map z).map (fun x => X - C x)).prod.map ι) := by
  intro Q hQ
  have hh : functional A (X ^ r * aeval P Q) = 0 := by
    apply hrec
    apply dvd_mul_of_dvd_right
    apply (pullback_factors ι l z P hz).trans
    obtain ⟨W, rfl⟩ := hQ
    rw [map_mul]
    exact dvd_mul_right _ _
  refine Eq.trans ?_ hh
  conv => rhs; rw [Q.as_sum_range_C_mul_X_pow]
  rw [Endpoint.apply_eq_sum, map_sum, mul_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [functional_pow, aeval_mul, aeval_C, map_pow (aeval P : K[X] →ₐ[K] K[X]), aeval_X,
    algebraMap_eq, mul_left_comm, ← smul_eq_C_mul, map_smul, smul_eq_mul]

private theorem block_sum (A : ℕ → K) (q r j : ℕ) :
    functional A (X ^ r * (X ^ q - X) ^ j) =
      ∑ i ∈ range (j + 1), ((-1 : K) ^ (j - i) * (j.choose i : K)) *
        A (q * i + r + (j - i)) := by
  rw [sub_eq_add_neg, add_pow, mul_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  have he : X ^ r * ((X ^ q) ^ i * (-X) ^ (j - i) * (j.choose i : K[X])) =
      C ((-1 : K) ^ (j - i) * (j.choose i : K)) * X ^ (q * i + r + (j - i)) := by
    rw [map_mul, map_pow, map_neg, map_one, map_natCast, pow_add, pow_add, pow_mul,
      neg_eq_neg_one_mul (X : K[X]), mul_pow]
    ring
  rw [he, ← smul_eq_C_mul, map_smul, smul_eq_mul, functional_pow]

variable [IsUltrametricDist K] {p q f d r : ℕ} {ρ : ℝ}

/-- Legendre's formula converts the `p`-part of the binomial coefficient
into the precise digit-sum correction for the two parts of `j`. -/
private theorem choose_norm (hp : p.Prime) (hρ : 0 < ρ)
    (hrad : ρ ^ (p - 1) = ‖(p : K)‖) {i j : ℕ} (hi : i ≤ j) :
    ρ ^ (Nat.digits p j).sum * ‖(j.choose i : K)‖ ≤
      ρ ^ ((Nat.digits p i).sum + (Nat.digits p (j - i)).sum) := by
  have hk := (Nat.choose_pos hi).ne'
  have hfac := congrArg (fun n : ℕ => (p - 1) * n.factorization p)
    (Nat.choose_mul_factorial_mul_factorial hi)
  simp only [Nat.factorization_mul (mul_ne_zero hk i.factorial_ne_zero)
    (j - i).factorial_ne_zero, Nat.factorization_mul hk i.factorial_ne_zero,
    Finsupp.add_apply, Nat.mul_add, Nat.sub_one_mul_factorization_factorial hp] at hfac
  have hd : (Nat.digits p j).sum + (p - 1) * (j.choose i).factorization p =
      (Nat.digits p i).sum + (Nat.digits p (j - i)).sum := by
    have := Nat.digit_sum_le p i
    have := Nat.digit_sum_le p (j - i)
    have := Nat.digit_sum_le p j
    omega
  have hn (n e : ℕ) (h : p ^ e ∣ n) : ‖(n : K)‖ ≤ ρ ^ ((p - 1) * e) := by
    obtain ⟨m, rfl⟩ := h
    rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, pow_mul, hrad]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _)
      (IsUltrametricDist.norm_natCast_le_one K _)
  refine (mul_le_mul_of_nonneg_left (hn _ ((j.choose i).factorization p)
    (Nat.ordProj_dvd _ _)) (pow_nonneg hρ.le _)).trans ?_
  rw [← pow_add, hd]

/-- All lower terms in the triangular change of basis are strictly
dominated. At the top index the leading coefficient is exactly one. -/
private theorem block_record (hp : p.Prime) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hrad : ρ ^ (p - 1) = ‖(p : K)‖) (hq : q = p ^ f) (hq1 : 1 < q) (hr : r < q)
    (A : ℕ → K) (hw : Winner.Wins p ρ A (q * d + r)) :
    ‖functional A (X ^ r * (X ^ q - X) ^ d)‖ = ‖A (q * d + r)‖ ∧
    ∀ j < d, ρ ^ (Nat.digits p j).sum * ‖functional A (X ^ r * (X ^ q - X) ^ j)‖ <
      ρ ^ (Nat.digits p d).sum * ‖A (q * d + r)‖ := by
  let y (j i : ℕ) := ((-1 : K) ^ (j - i) * (j.choose i : K)) * A (q * i + r + (j - i))
  let w (j : ℕ) := ρ ^ (Nat.digits p (q * j + r)).sum
  have hwpos (j : ℕ) : 0 < w j := pow_pos hρ _
  have single (j i : ℕ) (hi : i ≤ j) (hm : q * i + r + (j - i) < q * d + r) :
      w j * ‖y j i‖ < w d * ‖A (q * d + r)‖ := by
    refine lt_of_le_of_lt ?_ (hw.2.1 _ hm)
    dsimp only [w, y, Winner.weight]
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [FieldBlock.digit_sum_block hp hq hr, pow_add, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (choose_norm hp hρ hrad hi) (pow_pos hρ _).le).trans ?_
    rw [← pow_add, ← Nat.add_assoc, ← FieldBlock.digit_sum_block hp hq hr]
    exact pow_le_pow_of_le_one hρ.le hρ1.le (Weighted.digit_sum_add_le hp _ _)
  have small (j n : ℕ) (hj : j ≤ d) (hn : n ≤ j + 1) (hnd : n ≤ d) :
      w j * ‖∑ i ∈ range n, y j i‖ < w d * ‖A (q * d + r)‖ := by
    rcases (range n).eq_empty_or_nonempty with hem | hne
    · rw [hem, sum_empty, norm_zero, mul_zero]
      exact mul_pos (hwpos d) (norm_pos_iff.mpr hw.1)
    obtain ⟨i, hi, hs⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne (y j)
    rw [mem_range] at hi
    refine (mul_le_mul_of_nonneg_left hs (hwpos j).le).trans_lt (single j i (by omega) ?_)
    have hm : d - i < q * (d - i) := by
      simpa using Nat.mul_lt_mul_of_pos_right hq1 (show 0 < d - i by omega)
    rw [Nat.mul_sub] at hm
    omega
  constructor
  · have hlt := (mul_lt_mul_iff_right₀ (hwpos d)).mp (small d d le_rfl (by omega) le_rfl)
    rw [block_sum]
    change ‖∑ i ∈ range (d + 1), y d i‖ = _
    rw [sum_range_succ, show y d d = A (q * d + r) by simp [y],
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le]
  · intro j hj
    rw [block_sum]
    have hlt := small j (j + 1) hj.le le_rfl hj
    dsimp only [w] at hlt
    rw [FieldBlock.digit_sum_block hp hq hr, FieldBlock.digit_sum_block hp hq hr,
      pow_add, pow_add, mul_assoc, mul_assoc] at hlt
    exact (mul_lt_mul_iff_right₀ (pow_pos hρ _)).mp hlt

/-- Dilation by `(X ^ q - X) / u` sends a first maximum at `q * d + r` to a
strict record at `d`, with each weight multiplied by the norm of `u ^ j`.
The transformed roots are prescribed occurrence by occurrence. -/
theorem dilation {p q f d r : ℕ} {ρ : ℝ}
    (hp : p.Prime) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hrad : ρ ^ (p - 1) = ‖(p : K)‖)
    (hq : q = p ^ f) (hq1 : 1 < q) (hr : r < q) (u : K) (hu : u ≠ 0)
    (l : List (integers K)) (z : integers K → integers K)
    (hz : ∀ x ∈ l, u * (z x : K) = (x : K) ^ q - x)
    (A : ℕ → integers K)
    (hrec : Endpoint.Recurs (functional A) (l.map (fun x => X - C x)).prod)
    (hw : Winner.Wins p ρ (fun j => (A j : K)) (q * d + r)) :
    ∃ a : ℕ → K, Endpoint.Recurs (functional a)
      (((l.map z).map (fun x => X - C x)).prod.map (integers K).subtype) ∧
      a d ≠ 0 ∧ ∀ j < d, ρ ^ (Nat.digits p j).sum * ‖u‖ ^ j * ‖a j‖ <
        ρ ^ (Nat.digits p d).sum * ‖u‖ ^ d * ‖a d‖ := by
  let ι := (integers K).subtype
  let P : K[X] := C (u⁻¹) * (X ^ q - X)
  let B := ι ∘ A
  let a (j : ℕ) := functional B (X ^ r * P ^ j)
  have hpz (x : integers K) (hx : x ∈ l) : P.eval (ι x) = ι (z x) := by
    have hzx : u * ι (z x) = ι x ^ q - ι x := hz x hx
    rw [show P = C (u⁻¹) * (X ^ q - X) from rfl, eval_mul, eval_C, eval_sub, eval_X_pow,
      eval_X, ← hzx, inv_mul_cancel_left₀ hu]
  have he : C u * P = (X : K[X]) ^ q - X := by
    unfold P
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul]
  have hscale (j : ℕ) : ‖u‖ ^ j * ‖a j‖ =
      ‖functional B (X ^ r * (X ^ q - X) ^ j)‖ := by
    rw [← norm_pow, ← norm_mul]
    unfold a
    rw [← smul_eq_mul, ← map_smul, smul_eq_C_mul, map_pow, mul_left_comm, ← mul_pow, he]
  obtain ⟨hd, hlt⟩ := block_record hp hρ hρ1 hrad hq hq1 hr B (d := d) hw
  refine ⟨a, pullback_recurs ι l z P hpz B (recurs_map ι hrec) r, ?_, ?_⟩
  · intro h
    have hn := hscale d
    rw [h, norm_zero, mul_zero, hd] at hn
    exact hw.1 (norm_eq_zero.mp hn.symm)
  · intro j hj
    rw [mul_assoc, hscale j, mul_assoc, hscale d, hd]
    exact hlt j hj

end
end Expo.Third
