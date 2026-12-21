module

public import JetSalaryBase
public import JetGateForwardColumn

@[expose] public section

open Filter MeasureScout FibonacciSpacing FibonacciPrimary
open scoped PowerSeries goldenRatio

namespace FibFrame.Gates

open Packed Thin
set_option autoImplicit false

theorem positiveJet_at_sample :
    ∀ᶠ i : ℕ in atTop, positiveJetValue (samplePoint i)⁻¹ = (Packed.slope i:ℂ) := by
  filter_upwards [plusJet_evaluates] with i hi
  unfold positiveJetValue jetEval at *
  rw [← hi,Complex.ofReal_tsum]
  apply tsum_congr
  intro l
  have hy : (samplePoint i)⁻¹ = (plusArg i:ℂ) := by
    rw [samplePoint, plusArg, ← map_inv₀]
    rfl
  rw [hy,PowerSeries.coeff_map,PowerSeries.coeff_map,Complex.ofReal_mul,Complex.ofReal_pow]
  rfl

noncomputable def sampleFrameQ (i : ℕ) (r : Bool) : ℝ :=
  Q (6*(2*i)) i (2*i+(if r then 1 else 0))

theorem testZ_real_decomposition (i : ℕ) (u v : ℤ) (r : Bool) :
    plusComplex (component r (testZ i u v)) =
      ((multiplier (2*i):ℝ)*((u:ℝ)-(v:ℝ)*xi)*sampleFrameQ i r +
        (multiplier (2*i):ℝ)*(v:ℝ)*component r (Packed.E i):ℝ) := by
  have hi : 2*i/2 = i := by omega
  have h (j : ℕ) :
      (((row (6*(2*i)) i (2*i+j) (test (u:ℚ) (v:ℚ))):ℝ) : ℂ) =
        (((u:ℝ)-(v:ℝ)*xi)*(Q (6*(2*i)) i (2*i+j):ℝ)+(v:ℝ)*err (6*(2*i)) i (2*i+j):ℝ) := by
    apply congrArg Complex.ofReal
    rw [test_linear]
    push_cast
    unfold err
    ring
  have hcast (x : ℚ) : plusComplex ((Rat.castHom GoldenField) x) = (x : ℂ) := by
    change plusComplex (x : GoldenField) = _
    exact map_ratCast plusComplex x
  cases r
  · simp only [component,Bool.false_eq_true,ite_false,testZ,Prod.smul_fst,smul_eq_mul,V,
      FibFrame.column,Prod.map_fst,stage,add_zero,hi,Packed.E,sampleFrameQ,map_mul,
      map_natCast, hcast,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast]
    push_cast at h
    rw [show ((row (6*(2*i)) i (2*i) (test (u:ℚ) (v:ℚ)):ℚ):ℂ) = _ by simpa only [add_zero] using h 0]
    push_cast
    ring
  · simp only [component,ite_true,testZ,Prod.smul_snd,smul_eq_mul,V,
      FibFrame.column,Prod.map_snd,stage,add_zero,hi,Packed.E,sampleFrameQ,map_mul,
      map_natCast, hcast,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast]
    push_cast at h
    rw [h 1]
    push_cast
    ring

theorem sampled_error_direction {i : ℕ} (hi : 2 ≤ i)
    (he : positiveJetValue (samplePoint i)⁻¹ = (Packed.slope i:ℂ)) (r : Bool) :
    ((component r (Packed.E i) : ℝ) : ℂ) =
      ((Packed.E i).1:ℂ)*(if r then positiveJetValue (samplePoint i)⁻¹ else 1) := by
  cases r
  · simp [component]
  · have h : (Packed.E i).1*slope i = (Packed.E i).2 := by
      unfold Packed.slope
      field_simp [E_ne i hi]
    simp only [component,ite_true,he,← Complex.ofReal_mul,h]

end FibFrame.Gates
