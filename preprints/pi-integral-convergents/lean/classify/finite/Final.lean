module

public import classify.finite.End
public import classify.finite.Generated

@[expose] public section

namespace PiIntegral
open Bulk

theorem finite_cover : Cover table 6300 3999999 :=
  generated concrete (tableData concrete (singleton (R:=table)))

theorem finite_bulk (A b : ℕ) (hlo : 6300 ≤ A+2*b) (hhi : A+2*b < 4000000) :
    ∃ s : Finset ℕ, (∀ p ∈ s, PiFractions.Good A b p) ∧
      (4*((A+2*b:ℕ):ℝ))^2*(((A+2*b:ℕ):ℝ)+1)*(1891/1000:ℝ)^(3*(A+2*b)) <
      2*((∏ p ∈ s, p : ℕ):ℝ)^2 :=
  bulk_witness finite_cover A b hlo hhi

end PiIntegral

namespace PiFractions
open Polynomial Real

theorem finite_bulk_excludes {A b : ℕ} {S : ℤ[X]} {c : ℤ}
    (hlo : 6300 ≤ A+2*b) (hhi : A+2*b < 4000000)
    (eq : X^A*(1-X)^(2*b) = (1+X^2)*S + C c) :
    let r := fraction (A+2*b) S.coeff c
    1 < (r.den : ℝ)^2 * |π - (r : ℝ)| :=
  bulk_excludes PiIntegral.finite_cover hlo hhi eq

end PiFractions
