module

public import Adjacent

@[expose] public section

/- The tail formulas use absolute values. They apply to odd h as well. -/
set_option autoImplicit false
open Finset MeasureScout
open scoped goldenRatio
noncomputable section
namespace FibFrame

def term (a h t j : ℕ) : ℚ := row a h t (fun i => 1 / F (i+(a+1+j)))
def err (a h t : ℕ) : ℝ := (Q a h t : ℝ) * xi - P a h t

theorem det_block (m L k : ℕ) (hm : L+k ≤ m) :
    ∏ i ∈ range k, |det (L+i) m| = facF (m-L) / facF (m-L-k) := by
  induction k with
  | zero => simp [(ff_pos _).ne']
  | succ k ih =>
    rw [prod_range_succ, ih (by omega), det_abs (by omega : L+k < m)]
    rw [show m-L-k=m-L-(k+1)+1 by omega,
      show m-(L+k)=m-L-(k+1)+1 by omega, fac_step]
    field_simp [fac_ne, (Fpos (Nat.succ_pos (m-L-(k+1)))).ne']

theorem det_interval (m L a : ℕ) (hm : L+a < m) :
    ∏ i ∈ Ioc L (L+a), |det i m| = facF (m-(L+1)) / facF (m-(L+1)-a) := by
  rw [← det_block m (L+1) a (by omega)]
  symm
  apply prod_bij (fun i _ => L+1+i)
  · intro i hi
    have := mem_range.mp hi
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro i hi j hj h
    omega
  · intro i hi
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hi
    exact ⟨i-(L+1),mem_range.mpr (by omega),by omega⟩
  · intros; rfl

theorem term_abs (a h t j : ℕ) :
    |term a h t j| = facF (a+2*h) / facF a *
      (facF (a+j) / facF j / (facF (a+2*h+t+(a+1+j)) / facF (a+t+j))) := by
  rw [term, row_moment _ _ _ _ (by omega), hom]
  simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_prod, abs_of_nonneg (show 0 ≤ facF (a+2*h) from Nat.cast_nonneg _),
    abs_of_nonneg (show 0 ≤ facF a from Nat.cast_nonneg _)]
  have hd := det_block (a+2*h+t+(a+1+j)) 0 (a+2*h+1) (by omega)
  simp only [zero_add,Nat.sub_zero] at hd
  rw [det_interval _ _ _ (by omega), hd, show a+2*h+t+(a+1+j)-(a+2*h+t+1)=a+j by omega,
    Nat.add_sub_cancel_left, show a+2*h+t+(a+1+j)-(a+2*h+1)=a+t+j by omega]

def lead (a h t : ℕ) := facF (a+2*h) * facF (a+t) / facF (a+2*h+t+(a+1))

theorem lead_pos (a h t : ℕ) : 0 < lead a h t := by
  have hp (k : ℕ) : 0 < facF k := by exact_mod_cast ff_pos k
  exact div_pos (mul_pos (hp _) (hp _)) (hp _)

theorem lead_term (a h t : ℕ) : |term a h t 0| = lead a h t := by
  simp only [term_abs, fac_zero, lead, Nat.add_zero, div_one, div_div_eq_mul_div]
  have hn := fac_ne a
  field_simp [hn]

theorem term_ratio (a h t j : ℕ) :
    |term a h t (j+1)| = |term a h t j| *
      (F (a+j+1) / F (j+1) * (F (a+t+j+1) / F (a+2*h+t+(a+1+j)+1))) := by
  rw [term_abs, term_abs, show a+(j+1)=a+j+1 by omega, show a+t+(j+1)=a+t+j+1 by omega,
    show a+2*h+t+(a+1+(j+1))=a+2*h+t+(a+1+j)+1 by omega,
    fac_step (a+j), fac_step j, fac_step (a+t+j), fac_step (a+2*h+t+(a+1+j))]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem err_sum (a h t : ℕ) :
    HasSum (fun j => (term a h t j : ℝ)) (err a h t) := by
  let c := a+2*h
  let L := c+t
  let u (j : ℕ) := row a h t (fun i => 1 / F (i+(j+1)))
  have hs : HasSum (fun j => (u j : ℝ)) (err a h t) := by
    let f (k j : ℕ) := (weight a h t k : ℝ) * reciprocal (j+(L-k+1))
    let g (k : ℕ) := (weight a h t k : ℝ) * (xi - ∑ i ∈ range (L-k+1), reciprocal i)
    have hf (k : ℕ) (_ : k ∈ range (c+1)) : HasSum (f k) (g k) :=
      ((hasSum_nat_add_iff' _).mpr reciprocal_summable.hasSum).mul_left (weight a h t k : ℝ)
    have hu : (fun j => (u j : ℝ)) = fun j => ∑ k ∈ range (c+1), f k j := by
      funext j
      unfold u row
      rw [Rat.cast_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [f,reciprocal,L,c,Rat.cast_mul,Rat.cast_div,Rat.cast_one,
        show a+2*h+t-k+(j+1)=j+(a+2*h+t-k+1) by omega]
    have hv : err a h t = ∑ k ∈ range (c+1), g k := by
      unfold err Q P row
      rw [Rat.cast_sum, Rat.cast_sum, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      have hI : range (L-k+1) = insert 0 (Ioc 0 (L-k)) := by
        ext j; simp only [mem_range,mem_insert,mem_Ioc]; omega
      have hz : reciprocal 0 = 0 := by simp [reciprocal,F]
      unfold g
      rw [hI, sum_insert (by simp), hz, zero_add, mul_sub]
      simp only [test, partialSum, zero_mul, sub_zero, neg_mul, one_mul, sub_neg_eq_add, zero_add,
        mul_one, Rat.cast_mul,Rat.cast_sum,Rat.cast_div,Rat.cast_one, L, c, reciprocal]
    rw [hu,hv]
    exact hasSum_sum hf
  have ht := (hasSum_nat_add_iff' a).mpr hs
  have hz : ∑ i ∈ range a, (u i:ℝ) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have := mem_range.mp hi
    rw [show u i = 0 from row_zero _ _ _ _ (by omega) (by omega), Rat.cast_zero]
  rw [hz,sub_zero] at ht
  have hr : (fun j => (term a h t j : ℝ)) = fun j => (u (j+a) : ℝ) := by
    funext j; unfold term u; rw [show a+1+j=j+a+1 by omega]
  rw [hr]
  exact ht

end FibFrame
