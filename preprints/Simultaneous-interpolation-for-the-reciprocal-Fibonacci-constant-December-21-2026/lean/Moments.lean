module

public import Frame

@[expose] public section

set_option autoImplicit false
open Finset MeasureScout
noncomputable section
namespace FibFrame

theorem det_lower (k : ℕ) :
    ∏ i ∈ range k, det i k = (∏ i ∈ range k, e i) * facF k := by
  rw [show facF k = ∏ i ∈ range k, |det i k| from (dets_lt k).symm, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  rw [det_abs (mem_range.mp hi), det_pos_gap (mem_range.mp hi).le]
  rfl

theorem det_upper {k L a : ℕ} (hk : k ≤ L) :
    (∏ i ∈ Ioc L (L+a), det i k) = (-e k)^a * (facF (L+a-k) / facF (L-k)) := by
  have hu : (∏ i ∈ Ioc L (L+a), |det i k|) = facF (L+a-k) / facF (L-k) := by
    rw [eq_div_iff (fac_ne _), ← show (∏ i ∈ Ioc k L, |det i k|) = facF (L-k) from dets_gt k L,
        mul_comm, Finset.prod_Ioc_consecutive _ hk (by omega)]
    exact dets_gt _ _
  rw [← hu, show (-e k)^a = ∏ _i ∈ Ioc L (L+a), (-e k) by simp, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have hki := lt_of_le_of_lt hk (mem_Ioc.mp hi).1
  rw [det_rev, abs_neg, det_abs hki, det_pos_gap hki.le, neg_mul]
  rfl

theorem det_omit {k c : ℕ} (hk : k ≤ c) :
    ∏ i ∈ (range (c+1)).erase k, det i k =
      ((∏ i ∈ range k, e i) * facF k) * ((-e k)^(c-k) * facF (c-k)) := by
  have hu : (range (c+1)).erase k = range k ∪ Ioc k c := by
    ext i
    simp only [mem_erase, mem_range, mem_union, mem_Ioc]
    omega
  have hd : Disjoint (range k) (Ioc k c) := Finset.disjoint_left.mpr (by
    intro i hi hi'
    exact (mem_range.mp hi).asymm (mem_Ioc.mp hi').1)
  have h := det_upper (a := c-k) (le_refl k)
  rw [Nat.add_sub_of_le hk, Nat.sub_self, fac_zero, div_one] at h
  rw [hu, prod_union hd, det_lower, h]

theorem weight_det {a h t k : ℕ} (hk : k ≤ a+2*h) :
    weight a h t k =
      facF (a+2*h) / facF a *
      (hom h (Ioc (a+2*h+t) (a+2*h+t+a)) k /
        ∏ i ∈ (range (a+2*h+1)).erase k, det i k) * e k := by
  have hs : (-e k)^(a+2*h-k) = (-e k)^a := by
    calc
      _ = (-e k)^(a+2*h-k) * (-e k)^k := by rw [alt_pow, mul_one]
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hk, pow_add, ← e_succ, e_even, mul_one]
  have hh : (∏ i ∈ range k, e i) * (∏ i ∈ range k, e i) = 1 := by
    rw [← prod_mul_distrib]; simp
  rw [weight, band, ite_eq_left hk, rise, sign, hom, det_upper (by omega : k ≤ a+2*h+t),
      det_omit hk, hs, show a+2*h+t+a-k = a+(a+2*h+t-k) by omega]
  change _ = _ * ((e k ^ h * _) / _) * e k
  rw [pow_succ]
  field_simp [fac_ne, e_ne, left_ne_zero_of_mul (hh.trans_ne one_ne_zero)]
  ring_nf
  simp only [sq, hh, one_mul]

theorem row_moment (a h t j : ℕ) (hj : 0 < j) :
    row a h t (fun i => 1 / F (i+j)) =
      facF (a+2*h) / facF a *
      (hom h (Ioc (a+2*h+t) (a+2*h+t+a)) (a+2*h+t+j) /
         ∏ i ∈ range (a+2*h+1), det i (a+2*h+t+j)) := by
  rw [range_expansion h a _ _ _ (by omega : 2*h+a=a+2*h) (by omega) (by omega),
      mul_sum, row]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ a+2*h := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [weight_det hk', det_pos_gap (by omega : k ≤ a+2*h+t+j),
      show a+2*h+t+j-k=a+2*h+t-k+j by omega]
  have hi : ((-1:ℚ)^k)⁻¹ = e k := by rw [← inv_pow]; simp [e]
  simp only [div_eq_mul_inv, mul_inv_rev, hi]
  ring

theorem row_zero (a h t j : ℕ) (hj : 0 < j) (ha : j ≤ a) :
    row a h t (fun i => 1 / F (i+j)) = 0 := by
  rw [row_moment _ _ _ _ hj, hom,
      prod_eq_zero (f := fun i => det i (a+2*h+t+j)) (mem_Ioc.mpr (show a+2*h+t < a+2*h+t+j ∧ a+2*h+t+j ≤ a+2*h+t+a by omega))
        (show det (a+2*h+t+j) (a+2*h+t+j) = 0 by simp [det, mul_comm])]
  simp

theorem row_shift (a h t : ℕ) (u v : ℚ) (ha : 0 < a) :
    row a h t (fun i => test u v (i+1)) = row a h t (test u v) := by
  have hp (i : ℕ) : test u v (i+1) = test u v i - v * (1 / F (i+1)) := by
    unfold test partialSum
    rw [sum_Ioc_succ_top (by omega : 0 ≤ i)]
    ring
  have hz := row_zero a h t 1 (by decide) ha
  simp only [row, hp, mul_sub, sum_sub_distrib, mul_left_comm _ v, ← mul_sum] at hz ⊢
  rw [hz, mul_zero, sub_zero]

theorem weight_special {n k : ℕ} (hn : 2 ∣ n) (hk : k ≤ 7*n) :
    weight (6*n) (n/2) n k = MeasureScout.weight n k := by
  rw [weight_det (by omega : k ≤ 6*n+2*(n/2)), show 6*n+2*(n/2)=7*n by omega,
    show 7*n+n=8*n by omega, show 8*n+6*n=14*n by omega]
  rfl

theorem test_special {n : ℕ} (hn : 2 ∣ n) (u v : ℚ) :
    row (6*n) (n/2) n (test u v) = u * coeff n - v * finitePart n := by
  rw [row, show 6*n+2*(n/2)=7*n by omega, show 7*n+n=8*n by omega, coeff, finitePart,
      mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [weight_special hn (Nat.le_of_lt_succ (mem_range.mp hk)), test, partialSum]
  ring

end FibFrame
