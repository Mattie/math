module

public import Stride
public import IndexWalkSchedule

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureScout

namespace FibFrame
namespace IndexPath

theorem orbit_prefix_weight (m j : ℕ) :
    facF (6*m) * facF (8*m+1) * (orbit m).numProd j =
      facF (6*m+j) * facF (8*m+1+j) := by
  induction j with
  | zero => simp [Values.numProd]
  | succ j ih =>
    have ha : (orbit m).fib 6 (j+1) = F (6*m+j+1) := by
      simp [orbit,s6,Nat.add_assoc]
    have hb : (orbit m).fib 8 (j+2) = F (8*m+1+j+1) := by
      simp [orbit,s8,show 8*m+(j+2)=8*m+1+j+1 by omega]
    rw [Values.numProd, ha, hb, show 6*m+(j+1)=6*m+j+1 by omega,
      show 8*m+1+(j+1)=8*m+1+j+1 by omega, fac_step (6*m+j), fac_step (8*m+1+j)]
    linear_combination (F (6*m+j+1) * F (8*m+1+j+1)) * ih

theorem orbit_stride_weight (m : ℕ) (hm : 2 ∣ m) :
    (⟨6*m,m/2,m⟩ : IndexState).k * (orbit m).bigP =
      (⟨6*(m+2),(m+2)/2,m+2⟩ : IndexState).k := by
  simp only [IndexState.k, Values.bigP, Values.tailDen, Values.Y, orbit, s8, one_mul]
  rw [show 6*m+2*(m/2)+m+1=8*m+1 by omega,
    show 6*(m+2)+2*((m+2)/2)+(m+2)+1=8*m+17 by omega,
    show 6*(m+2)=6*m+12 by omega, ← mul_assoc]
  change facF (6*m) * facF (8*m+1) * (orbit m).numProd 12 * _ = _
  rw [orbit_prefix_weight m 12, show 8*m+1+12=8*m+13 by omega,
    show 8*m+17=8*m+16+1 by omega, fac_step (8*m+16),
    show 8*m+16=8*m+15+1 by omega, fac_step (8*m+15),
    show 8*m+15=8*m+14+1 by omega, fac_step (8*m+14),
    show 8*m+14=8*m+13+1 by omega, fac_step (8*m+13)]
  ring

def stridePath (m : ℕ) (hm : 2 ∣ m) :
    IndexPath ⟨6*m,m/2,m⟩ ⟨6*(m+2),(m+2)/2,m+2⟩ where
  edge := (orbit m).transfer
  den := (orbit m).denProd 12
  identity := by
    intro u v
    change ((⟨6*m,m/2,m⟩ : IndexState).k * (orbit m).denProd 12) •
      (orbit m).transfer.act (stage m 0 0 u v) =
      (⟨6*(m+2),(m+2)/2,m+2⟩ : IndexState).k • stage (m+2) 0 0 u v
    rw [mul_smul, FibFrame.stride m hm, ← mul_smul, orbit_stride_weight m hm]

def strideMany (m : ℕ) (hm : 2 ∣ m) (r : ℕ) :
    IndexPath ⟨6*m,m/2,m⟩ ⟨6*(m+2*r),(m+2*r)/2,m+2*r⟩ :=
  match r with
  | 0 => start ⟨6*m,m/2,m⟩
  | r+1 =>
    (strideMany m hm r).trans (show
      IndexPath ⟨6*(m+2*r),(m+2*r)/2,m+2*r⟩
        ⟨6*(m+2*(r+1)),(m+2*(r+1))/2,m+2*(r+1)⟩ by
      rw [show m+2*(r+1)=m+2*r+2 by omega]
      exact stridePath (m+2*r) (by omega))

/-- On the rational orbit, the ordinary transfer product equals the
alternative path product after the scalar normalizations are included. -/
theorem strideMany_crossingRoute (m r i j : ℕ) (hm : 2 ∣ m)
    (hi : 1 ≤ i ∧ i ≤ 12*r) (hj : 2 ≤ j ∧ j ≤ 16*r+1) (hmr : 14*r+2 ≤ m) :
    (strideMany m hm r).edge.scale (strideMany m hm r).den =
      (crossingRoute m r i j hm hi hj hmr).edge.scale (crossingRoute m r i j hm hi hj hmr).den :=
  indexPath_equal _ _

end IndexPath
end FibFrame
