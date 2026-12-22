module

public import classify.finite.Bulk
public import classify.Effective

@[expose] public section

namespace PiIntegral

theorem bulk_witness (hcov : Bulk.Cover Bulk.table 6300 3999999)
    (A b : ℕ) (hlo : 6300 ≤ A+2*b) (hhi : A+2*b < 4000000) :
    ∃ s : Finset ℕ, (∀ p ∈ s, PiFractions.Good A b p) ∧
      (4*((A+2*b:ℕ):ℝ))^2*(((A+2*b:ℕ):ℝ)+1)*(1891/1000:ℝ)^(3*(A+2*b)) <
      2*((∏ p ∈ s, p : ℕ):ℝ)^2 := by
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  exact finite_bulk_of_cover hcov A b hlo hhi
end PiIntegral

namespace PiFractions
open Polynomial Real

theorem bulk_excludes (hcov : PiIntegral.Bulk.Cover PiIntegral.Bulk.table 6300 3999999)
    {A b : ℕ} {S : ℤ[X]} {c : ℤ}
    (hlo : 6300 ≤ A+2*b) (hhi : A+2*b < 4000000)
    (eq : X^A*(1-X)^(2*b) = (1+X^2)*S + C c) :
    let r := fraction (A+2*b) S.coeff c
    1 < (r.den : ℝ)^2 * |π - (r : ℝ)| := by
  obtain ⟨s,hs,hw⟩ := PiIntegral.bulk_witness hcov A b hlo hhi
  have hb := bulk_bound (by omega : 0 < A+2*b) eq s hs
  dsimp only at hb ⊢
  by_contra! ht
  have := hw.trans_le hb
  apply (not_le_of_gt this)
  nth_rw 2 [← one_mul ((4*((A+2*b:ℕ):ℝ))^2)]
  gcongr

end PiFractions
