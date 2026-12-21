module

public import StarPriceBaseLine
public import StarPriceTransportBound
public import StarAlignOrbit

@[expose] public section

open Polynomial Filter

namespace FibFrame.Gates
open Packed

theorem starGateY_eq_orbit (j : ℕ) : starGateY j = starOrbit j := by
  induction j with
  | zero => rw [starGateY_zero]; simp [starOrbit]
  | succ j ih => rw [starGateY_step,starOrbit_succ,ih]

theorem starTransfer_of_analytic (hne : ∀ j, starA (starOrbit j) ≠ 0) :
    StarTransfer (fun j => starSlope (starOrbit j)) := by
  intro j
  have h := starOrbit_transfer j
  simp only [starEntry,Polynomial.eval_map] at h
  change (reverseT.c.eval₂ plusComplex (starGateY j)+
      reverseT.d.eval₂ plusComplex (starGateY j)*starSlope (starOrbit j)) =
    (reverseT.a.eval₂ plusComplex (starGateY j)+
      reverseT.b.eval₂ plusComplex (starGateY j)*starSlope (starOrbit j))*starSlope (starOrbit (j+1))
  rw [starGateY_eq_orbit]
  have h0 := hne j
  have h1 := hne (j+1)
  unfold starSlope
  field_simp [h0,h1]
  linear_combination h

theorem star_bounds_of_analytic
    (hbase : starSlope starX = starX^8*(1+starQ^8)/(1-starQ^9))
    (hne : ∀ j, starA (starOrbit j) ≠ 0)
    (hgerm : ∀ᶠ j : ℕ in atTop, starSlope (starOrbit j) = positiveJetValue (starOrbit j)) :
    StarColumnBound ∧ StarAlignment := by
  let w j := starSlope (starOrbit j)
  have h₀ : StarInitial w := starInitial_of_base_value w (by simpa [w,starOrbit] using hbase)
  have ht : StarTransfer w := starTransfer_of_analytic hne
  have hw : StarGerm w := by simpa only [StarGerm,w,starGateY_eq_orbit] using hgerm
  exact ⟨starColumnBound_of_transport w h₀ ht hw,starAlignment_of_transport w h₀ ht hw⟩

end FibFrame.Gates
