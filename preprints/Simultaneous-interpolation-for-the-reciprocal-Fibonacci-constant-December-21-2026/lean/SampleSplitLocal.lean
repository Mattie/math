module

public import SampleOrderProducts
public import SampleTransfer
public import SampleCounts
public import SampleFrame

@[expose] public section

noncomputable section
namespace FibonacciSample
open Finset Matrix FibFrame FibonacciPrimary MeasureScout.Clearing

theorem square_forward {p e : ℕ} (hp : p.Prime) {A B : O}
    (hA : HasRankExponent p e 2 A) (hB : HasRankExponent p e 1 B)
    (W : Matrix (Fin 2) (Fin 2) O) (x y F : Fin 2 → O)
    (hpath : B • W.mulVec x = A • y)
    (hrow : ∀ i, ((p^e:ℕ):O)^2 ∣ (F ᵥ* W) i) :
    ((p^e:ℕ):O) ∣ F ⬝ᵥ y := by
  obtain ⟨a,rfl,ha⟩ := hA
  obtain ⟨b,rfl,_⟩ := hB
  let H : O := (p^e:ℕ)
  have hdot : H^2 ∣ (F ᵥ* W) ⬝ᵥ x := by
    unfold dotProduct
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (hrow i) _
  obtain ⟨c,hc⟩ := hdot
  have hh := congrArg (fun z => F ⬝ᵥ z) hpath
  rw [dotProduct_smul, dotProduct_smul, Matrix.dotProduct_mulVec, hc] at hh
  simp only [pow_one,smul_eq_mul] at hh
  have he : H*(b*c) = a*(F ⬝ᵥ y) := by
    apply sub_eq_zero.mp
    apply rank_regular (e:=e) hp 2
    change H^2*(H*(b*c)-a*(F ⬝ᵥ y)) = 0
    change (H*b)*(H^2*c)=(H^2*a)*(F ⬝ᵥ y) at hh
    linear_combination hh
  rw [Nat.cast_pow]
  apply (reduce_zero_iff _).mp
  apply (ha.mul_right_eq_zero).mp
  have hr := congrArg (reduce p e) he
  rw [map_mul] at hr
  change (reduce p e) ((p^e:ℕ):O) * (reduce p e) (b*c) =
    (reduce p e) (a*(F ⬝ᵥ y)) at hr
  rw [rank_power_zero p e,zero_mul,map_mul] at hr
  exact hr.symm

theorem split_sample_dvd_of_counts {a h d p B : ℕ}
    (hd : 0 < d) (hp : p ∈ newPrimes d) (h5 : ¬p ∣ 5) (hB : B < p)
    (ha : Even a) (hmb : 14*(a+2*h)+1 ≤ B*d)
    (hP : (∑ j ∈ range h, Pcount d (a+2*j)) = 2)
    (hC : (∑ j ∈ range h, Ccount d (a+2*j)) = 0)
    (hG : (∑ j ∈ range h, gHit d (a+2*j)) = 0)
    (haPaid : ¬paid a d) (hmPaid : paid (a+2*h) d)
    (haExtra : ¬d ∣ 8*a+1) (hmExtra : ¬d ∣ 8*(a+2*h)+1)
    (F : Fin 2 → O)
    (hA : ∀ i, ((p^rankExponent p d:ℕ):O)^2 ∣ (F ᵥ* (pathBlock a h).mat) i)
    (u v : ℤ) :
    ((p^rankExponent p d:ℕ):O) ∣ F ⬝ᵥ
      ![(Z (a+2*h) (ha.add (even_two.mul_right h)).two_dvd u v).1,
        (Z (a+2*h) (ha.add (even_two.mul_right h)).two_dvd u v).2] := by
  have hp' := (new_exponent hd hp).1
  have hma : 14*a+1 ≤ B*d := by omega
  have hstep {j : ℕ} (hj : j ∈ range h) : 8*(a+2*j)+17 ≤ B*d := by
    have hj' := mem_range.mp hj
    omega
  have hleft : StrongExponent p (rankExponent p d) 2 (pathLeft a h) := by
    rw [← hP]
    exact StrongExponent.prod _ _ _ fun j hj => left_strong hd hp h5 hB (hstep hj)
  have hright : StrongExponent p (rankExponent p d) 0 (pathRight a h) := by
    have he : (∑ j ∈ range h, (Ccount d (a+2*j) + gHit d (a+2*j))) = 0 := by
      rw [sum_add_distrib,hC,hG]
    rw [← he]
    exact StrongExponent.prod _ _ _ fun j hj => right_strong hd hp h5 hB
      (ha.add (even_two.mul_right j)) (hstep hj)
  have hKa : HasRankExponent p (rankExponent p d) 0 (multiplier a:O) := by
    apply hasRank_nat hp' (multiplier_pos _)
    simpa [haPaid,haExtra] using multiplier_exponent hd hp hB hma
  have hKm : HasRankExponent p (rankExponent p d) 1 (multiplier (a+2*h):O) := by
    apply hasRank_nat hp' (multiplier_pos _)
    simpa [hmPaid,hmExtra] using multiplier_exponent hd hp hB hmb
  have hL := hasRank_mul hleft.weak hKa
  have hR := hasRank_mul hright.weak hKm
  exact square_forward hp' hL hR _ _ _ F
    (Z_stride_mat a h ha.two_dvd (ha.add (even_two.mul_right h)).two_dvd u v) hA

end FibonacciSample
