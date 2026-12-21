module

public import OrderProjection
public import SampleIndex

@[expose] public section

/- One nonzero determinant suffices for a simultaneous comparison.
The sample factors enter on the kernel of the whole remainder projection. -/
set_option autoImplicit false
noncomputable section
open Thin Polynomial Function Filter FibonacciPrimary FibonacciSpacing
namespace FibFrame.Gates
open Packed
open FibonacciSample (verified_order_sample_dvd)
variable {k n J : ℕ} {u v : ℤ}

abbrev Charges (n : ℕ) := Fin (Fintype.card (cells n : Type)) → ℕ
def legal {n : ℕ} (e : Charges n) :=
  ∀ i, e i ∣ (indexDivided (indexCells n) i).index

def gateCredit (n : ℕ) (e : Charges n) :=
  ∏ i, e i * indexNormResultant (indexCells n) i

theorem gateProjection_dvd {A : Matrix (Target n J) (Source k) O} {c : ℕ}
    (h : A.map goldenOrderIncl = (c:GoldenField) • fieldMatrix n J u v k)
    {e : Charges n} (he : legal e) :
    gateCredit n e ∣ ((gateProj n J).comp A.mulVecLin.toAddMonoidHom).range.index := by
  apply indexCells_dvd n _ _ e he
  rintro y ⟨x,rfl⟩
  exact ⟨input ((c:O) • x),funext (gateProj_val h x)⟩

theorem matrix_divisors :
    ∀ᶠ n : ℕ in atTop, ∀ (J k : ℕ) (u v : ℤ) (A : Matrix (Target n J) (Source k) O) (c : ℕ),
      A.map goldenOrderIncl = (c:GoldenField) • fieldMatrix n J u v k →
      ∀ e : Charges n, legal e →
      gateCredit n e * testCredit n ∣ A.mulVecLin.toAddMonoidHom.range.index := by
  filter_upwards [FibonacciSample.verified_combined_order_sample_dvd
    FibonacciMass.verified_rows.1 verified_order_sample_dvd] with n hn J k u v A c h e he
  refine index_finite_dvd A.mulVecLin.toAddMonoidHom (gateProjection_dvd h he) ?_
  apply index_across_samples (testDiv n) (testDiv_pos n)
  rintro _ ⟨x,rfl⟩ j
  change (testDiv n j:O) ∣ sampleProj n J (A.mulVec x.val) j
  rw [sampleProj_val h]
  exact hn j.val j.isLt u v _ (gateProj_zero h (x:=x.val) x.property)

abbrev Selection (n J : ℕ) := Target n J ↪ Source (inputDegree n J + 1)
def minorValue (n J : ℕ) (u v : ℤ) (p : Selection n J) :=
  (selected (fieldMatrix n J u v (inputDegree n J + 1)) p).det

def pairSize (z : GoldenField) := |goldenEmbPlus z| * |goldenEmbMinus z|

theorem paired_estimate {w : ℝ} (hw : 2 < w) (hex : Exceptional sumFib w) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ (J : ℕ) (u v : ℤ), v ≠ 0 →
      ∀ e : Charges n, legal e →
      ∃ p : Selection n J, minorValue n J u v p ≠ 0 ∧ 0 < gateCredit n e ∧
        (gateCredit n e:ℝ) * (testCredit n:ℝ) ≤
          (D:ℝ)^(J*(2*equations n J)) * pairSize (minorValue n J u v p) := by
  obtain ⟨D,hD,h₁,h₂⟩ := common_clear
  refine ⟨D,hD,?_⟩
  filter_upwards [matrix_divisors] with n hn J u v hv e he
  obtain ⟨A,hA⟩ := integral_matrix h₁ h₂ n J u v (inputDegree n J+1)
  obtain ⟨p,hp,hg,hh⟩ := minor_pair (pow_pos hD J) hA (fieldMatrix_onto hw hex n J u v hv)
    (hn J _ u v A _ hA e he)
  rw [Nat.cast_mul,Nat.cast_pow,target_card,← pow_mul] at hh
  exact ⟨p,hp,Nat.pos_of_mul_pos_right hg,hh⟩

end FibFrame.Gates
