module

public import classify.finite.Specialize
public import classify.FastProof
public import odd.Cartier

@[expose] public section

namespace PiIntegral
namespace Bulk

def liftRow (s : Bulk.Row) : PiIntegral.Row := ⟨s.u,s.v,s.r,s.t⟩

theorem mapX (a : ℕ) (s : Bulk.Row) :
    liftRow (Bulk.stepX a s) = PiIntegral.stepX a (liftRow s) := by
  cases s
  simp only [liftRow, Bulk.stepX, PiIntegral.stepX, fact_eq]

theorem mapB (a b : ℕ) (s : Bulk.Row) :
    liftRow (Bulk.stepB a b s) = PiIntegral.stepB a b (liftRow s) := by
  cases s
  simp only [liftRow, Bulk.stepB, PiIntegral.stepB, fact_eq]

theorem mapAxis (a : ℕ) : liftRow (Bulk.axis a) = PiIntegral.axis a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Bulk.axis, PiIntegral.axis, mapX, ih]

theorem mapRow (a b : ℕ) : liftRow (Bulk.row a b) = PiIntegral.row a b := by
  induction b with
  | zero => exact mapAxis a
  | succ b ih => rw [Bulk.row, PiIntegral.row, mapB, ih]

theorem fastNum_eq (a b : ℕ) : PiIntegral.fastNum a b = Bulk.fastNum a b := by
  unfold PiIntegral.fastNum
  rw [← mapRow]
  rfl
end Bulk

theorem finite_bulk_of_cover (hcov : Bulk.Cover Bulk.table 6300 3999999)
    (A b : ℕ) (hlo : 6300 ≤ A+2*b) (hhi : A+2*b < 4000000) :
    ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ 2 < p ∧ p ≤ A+2*b ∧ A+2*b < p*p ∧
      (A%p + (2*b)%p < p → ¬(p:ℤ) ∣ (compressedIntegral (A/p) (2*b/p)).num)) ∧
      (4*(A+2*b):ℝ)^2*(A+2*b+1)*(1891/1000:ℝ)^(3*(A+2*b)) < 2*((∏ p ∈ s, p : ℕ):ℝ)^2 := by
  obtain ⟨s,hs,hw⟩ := hcov (A+2*b) hlo (by omega)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hw
  refine ⟨s, ?_, hw⟩
  intro p hp
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hs p hp
  refine ⟨h₁,h₂,h₃,h₄,?_⟩
  intro hnc hd
  apply h₅
  rw [Nat.add_div_eq_of_add_mod_lt hnc]
  apply dvd_trans _ (Bulk.dvd_table _ _)
  rw [← Bulk.fastNum_eq]
  exact dvd_trans (by simpa using Int.natAbs_dvd_natAbs.mpr hd) (num_dvd_fastNum _ _)

end PiIntegral
