module

public import DiskTail
public import DiskDivide

@[expose] public section

namespace Multiplicity
open PowerSeries Filter
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {r δ : ℝ}
  {f : PowerSeries K} {k : ℕ}

theorem improve (hr : 0 < r) (hf : ConvergesOn f r) (hl : Last f r k)
    (hd : 0 < δ) (ht : Tail f r k (δ * weight f r k))
    (n : ℕ) (U : Polynomial K)
    (hu : Tail (f*(U : PowerSeries K)) r k (δ^(n+1)*weight f r k)) :
    ∃ V : Polynomial K, Tail (f*(V : PowerSeries K)) r k (δ^(n+1+1)*weight f r k) ∧
      Bound ((V : PowerSeries K)-(U : PowerSeries K)) r (δ^(n+1)) := by
  let P := trunc (k+1) f
  let g := f*(U : PowerSeries K)
  have hg := hf.mul (converges_poly hr U) hr
  have ha : 0 < δ^(n+1+1)*weight f r k := mul_pos (pow_pos hd _) hl.pos
  obtain ⟨d,hd',hkd⟩ := ((hg.trunc_error ha).and (eventually_gt_atTop k)).exists
  let G := trunc d g - trunc (k+1) g
  have hp : Last (P : PowerSeries K) r k := hl.trunc (by omega)
  obtain ⟨Q,hQ,hz⟩ := disk_divide hr hp (Nat.le_of_lt_succ (natDegree_trunc_lt f k)) G
    (hu.cut_poly (mul_pos (pow_pos hd _) hl.pos).le hkd)
  have he : weight (P : PowerSeries K) r k = weight f r k := by
    simp [weight,P,coeff_trunc]
  rw [he,mul_div_cancel_right₀ _ hl.pos.ne'] at hQ
  refine ⟨U-Q,?_,?_⟩
  · have herror := (ht.cut (mul_pos hd hl.pos).le).mul hQ hr
    rw [show δ*weight f r k*δ^(n+1) = δ^(n+1+1)*weight f r k by rw [pow_succ];ring] at herror
    have hsum := hd'.add herror hr
    intro i hi
    specialize hz i hi.le
    rw [map_sub,sub_eq_zero] at hz
    unfold G at hz
    rw [Polynomial.coe_sub,map_sub,Polynomial.coeff_coe (trunc (k+1) g),coeff_trunc,
        ite_eq_right (by omega),sub_zero] at hz
    have eq : coeff i (f*((U-Q:Polynomial K):PowerSeries K)) =
        -coeff i (((trunc d g:PowerSeries K)-g)+(f-(P:PowerSeries K))*(Q:PowerSeries K)) := by
      rw [Polynomial.coe_sub,mul_sub,sub_mul,map_add,map_sub,map_sub,map_sub,hz]
      unfold g; ring
    rw [weight,eq,norm_neg]
    exact hsum i
  intro i
  rw [Polynomial.coe_sub,sub_right_comm,sub_self,zero_sub]
  simpa [weight] using hQ i

end Multiplicity
