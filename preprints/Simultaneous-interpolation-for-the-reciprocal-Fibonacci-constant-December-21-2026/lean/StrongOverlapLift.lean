module

public import JetFibonacciPade

@[expose] public section

open scoped PowerSeries
open Finset Polynomial

namespace Thin

section algebra
variable {K : Type*} [Field K]

noncomputable def overlapLift (q : K) (a b c d : K[X]) (n : ℕ) : K × K :=
  Nat.strongRecOn n fun n prev =>
    if n = 0 then (1,0)
    else
      ((∑ i : Fin n, q^(i:ℕ)*(d.coeff (n-i)*(prev i i.isLt).1 -
          b.coeff (n-i)*(prev i i.isLt).2))/(1-q^n),
        ∑ i : Fin n, q^(i:ℕ)*(a.coeff (n-i)*(prev i i.isLt).2 -
          c.coeff (n-i)*(prev i i.isLt).1))

@[simp] theorem overlapLift_zero (q : K) (a b c d : K[X]) :
    overlapLift q a b c d 0 = (1,0) := by rw [overlapLift,Nat.strongRecOn_eq]; simp

theorem overlapLift_step (q : K) (a b c d : K[X]) {n : ℕ} (hn : n ≠ 0) :
    overlapLift q a b c d n =
      ((∑ i : Fin n, q^(i:ℕ)*(d.coeff (n-i)*(overlapLift q a b c d i).1 -
          b.coeff (n-i)*(overlapLift q a b c d i).2))/(1-q^n),
        ∑ i : Fin n, q^(i:ℕ)*(a.coeff (n-i)*(overlapLift q a b c d i).2 -
          c.coeff (n-i)*(overlapLift q a b c d i).1)) := by
  conv_lhs => rw [overlapLift,Nat.strongRecOn_eq]
  simp only [ite_eq_right hn,overlapLift]

noncomputable def overlapDen (q : K) (a b c d : K[X]) : K⟦X⟧ :=
  PowerSeries.mk fun n => (overlapLift q a b c d n).1

noncomputable def overlapNum (q : K) (a b c d : K[X]) : K⟦X⟧ :=
  PowerSeries.mk fun n => (overlapLift q a b c d n).2

theorem overlapDen_const (q : K) (a b c d : K[X]) :
    PowerSeries.coeff 0 (overlapDen q a b c d) = 1 := by
  simp [overlapDen]

theorem overlapNum_const (q : K) (a b c d : K[X]) :
    PowerSeries.coeff 0 (overlapNum q a b c d) = 0 := by
  simp [overlapNum]

theorem coeff_rescale_split (q : K) (p : K[X]) (f : K⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n ((p:K⟦X⟧)*PowerSeries.rescale q f) =
      p.coeff 0*q^n*PowerSeries.coeff n f+
      ∑ i : Fin n, q^(i:ℕ)*p.coeff (n-i)*PowerSeries.coeff i f := by
  rw [mul_comm,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ,Nat.sub_self,add_comm]
  simp only [PowerSeries.coeff_rescale,Polynomial.coeff_coe]
  congr 1
  · ring
  · rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => q^i * p.coeff (n-i) * PowerSeries.coeff i f)]
    apply sum_congr rfl
    intro i _
    ring

theorem overlap_lift_eqs (q : K) (a b c d : K[X])
    (hq : ∀ n : ℕ, 0 < n → q^n ≠ 1)
    (ha : a.coeff 0 = 0) (hb : b.coeff 0 = 0) (hc : c.coeff 0 = 0) (hd : d.coeff 0 = 1) :
    let v := overlapDen q a b c d
    let u := overlapNum q a b c d
    v = (d:K⟦X⟧)*PowerSeries.rescale q v-(b:K⟦X⟧)*PowerSeries.rescale q u ∧
    u = (a:K⟦X⟧)*PowerSeries.rescale q u-(c:K⟦X⟧)*PowerSeries.rescale q v := by
  dsimp only
  constructor
  · apply PowerSeries.ext
    intro n
    rw [map_sub,coeff_rescale_split,coeff_rescale_split,hd,hb,zero_mul,zero_mul,zero_add,
      one_mul]
    simp only [overlapDen,overlapNum,PowerSeries.coeff_mk]
    by_cases hn : n = 0
    · subst n
      simp
    · have hq0 : 1-q^n ≠ 0 := sub_ne_zero.mpr (Ne.symm (hq n (Nat.pos_of_ne_zero hn)))
      rw [overlapLift_step q a b c d hn]
      simp only [mul_sub,mul_assoc,sum_sub_distrib]
      field_simp
      ring
  · apply PowerSeries.ext
    intro n
    rw [map_sub,coeff_rescale_split,coeff_rescale_split,ha,hc]; simp only [zero_mul,zero_add]
    simp only [overlapDen,overlapNum,PowerSeries.coeff_mk]
    by_cases hn : n = 0
    · subst n
      simp
    · conv_lhs => rw [overlapLift_step q a b c d hn]
      simp only [mul_sub,mul_assoc,sum_sub_distrib]

theorem overlap_lift_projective (q : K) (a b c d : K[X]) (w : K⟦X⟧)
    (hq : ∀ n : ℕ, 0 < n → q^n ≠ 1)
    (ha : a.coeff 0 = 0) (hb : b.coeff 0 = 0) (hc : c.coeff 0 = 0) (hd : d.coeff 0 = 1)
    (hw : (c:K⟦X⟧)+(d:K⟦X⟧)*w =
      ((a:K⟦X⟧)+(b:K⟦X⟧)*w)*PowerSeries.rescale q w) :
    overlapNum q a b c d = w*overlapDen q a b c d := by
  let V := overlapDen q a b c d
  let U := overlapNum q a b c d
  let E := U-w*V
  let B := (a:K⟦X⟧)+(b:K⟦X⟧)*w
  obtain ⟨hV,hU⟩ := overlap_lift_eqs q a b c d hq ha hb hc hd
  have hE : E = B*PowerSeries.rescale q E := by
    unfold E B
    rw [map_sub,map_mul]
    conv_lhs => rw [show U = _ from hU,show V = _ from hV]
    linear_combination -PowerSeries.rescale q V*hw
  have hB : (PowerSeries.X:K⟦X⟧) ∣ B := by
    rw [← pow_one (PowerSeries.X:K⟦X⟧),PowerSeries.X_pow_dvd_iff]
    intro i hi
    have h : i = 0 := by omega
    subst i
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [B,map_add,map_mul,← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe,ha,hb,zero_mul,add_zero]
  have hP (k : ℕ) : (PowerSeries.X:K⟦X⟧)^k ∣ E := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs : (PowerSeries.X:K⟦X⟧)^k ∣ PowerSeries.rescale q E := by
        rw [PowerSeries.X_pow_dvd_iff] at ih ⊢
        intro i hi
        rw [PowerSeries.coeff_rescale,ih i hi,mul_zero]
      rw [hE,pow_succ',← pow_one (PowerSeries.X:K⟦X⟧)]
      simpa only [pow_one] using mul_dvd_mul hB hs
  have h0 : E = 0 := by
    ext i
    rw [map_zero]
    exact PowerSeries.X_pow_dvd_iff.mp (hP (i+1)) i (Nat.lt_succ_self i)
  exact sub_eq_zero.mp h0

end algebra
end Thin
