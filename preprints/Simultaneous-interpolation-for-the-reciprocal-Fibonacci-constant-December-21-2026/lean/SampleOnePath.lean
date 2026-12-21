module

public import SamplePathIdeal
public import SamplePathScalars
public import SampleGatePath

@[expose] public section

set_option maxHeartbeats 1000000
noncomputable section
namespace FibonacciSample
open Finset Matrix Polynomial FibFrame FibonacciPrimary FibonacciMass
open FibFrame.Packed (common)

theorem step_no_rank_det_unit {r : Row} {m d p B j : ℕ} (hr : r.Valid)
    (hg : PathGeometry r m d) (hacc : accepted r d)
    (hOne : isSlopeOne r) (hp : p ∈ newPrimes d) (h5 : ¬p ∣ 5) (hB : B < p)
    (hmb : 14*pathFinish r m d+1 ≤ B*d) (hj : j < depth r m d)
    (hP : Pcount d (pathStart r m d+2*j) = 0) :
    IsUnit (((stepBlock (pathStart r m d+2*j)).map (reduce p (rankExponent p d))).mat.det) := by
  let t := pathStart r m d+2*j
  have hNot : r.mode ≠ .twoPos := by
    unfold isSlopeOne at hOne
    rcases hOne with h|h <;> simp [h]
  have hG : gHit d t = 0 := by simp [t,gHit_local hr hg hacc hj,hNot]
  have hL : lucHit d (t+1) = 0 := by
    simp [t,shifted_luc_hit hr hg hacc hj 1 (Or.inl rfl),hNot]
  have hb := per_step_bound hmb hj
  have hm : Even t := hg.start_even.add (even_two.mul_right _)
  have hD := determinant_scaled_strong hg.d_pos hp h5 hB hm hb
  rw [hP,hL,zero_add] at hD
  obtain ⟨s,hs,hU⟩ := hD
  rw [pow_zero,one_mul] at hs
  rw [Block.det_mat,←Block.map_det]
  have hu : IsUnit (reduce p (rankExponent p d) ((evalAt t common.poly)^2*(stepBlock t).det)) := by
    rw [hs]
    exact hU _
  rw [map_mul] at hu
  exact isUnit_of_mul_isUnit_right hu

theorem one_path_ideal {r : Row} {m d p B : ℕ} (hr : r.Valid)
    (hg : PathGeometry r m d) (hacc : accepted r d)
    (hOne : isSlopeOne r) (hp : p ∈ newPrimes d) (h5 : ¬p ∣ 5) (hB : B < p)
    (hmb : 14*pathFinish r m d+1 ≤ B*d)
    {z : ℤ} (hz : z.natAbs ≤ B) {U V : O[X]}
    (hPivot : U*FibFrame.Packed.primitiveMatrix.a+V*FibFrame.Packed.primitiveMatrix.d = C (z:O))
    (hz0 : z ≠ 0) :
    entryIdeal ((pathBlock (pathStart r m d) (depth r m d)).mat.map
      (reduce p (rankExponent p d))) = ⊤ := by
  let f := reduce p (rankExponent p d)
  let a := pathStart r m d
  let W := fun j => (stepBlock (a+2*j)).map f
  have hW (h : ℕ) : idealPath W h = (pathBlock a h).map f := by
    induction h with
    | zero => rw [idealPath,pathBlock,Block.map_eye]
    | succ h ih => rw [idealPath,pathBlock,Block.map_mul,ih]
  obtain ⟨v,hv,_,hP⟩ := Pcount_one_special hr hg hOne
  rw [← mat_map_block,←hW]
  apply idealPath_entryIdeal W (mem_range.mp hv)
  · have hnp : ¬p ∣ z.natAbs := by
      intro hd
      have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hz0) hd
      omega
    have hu : IsUnit (f (z:O)) := unit_int_mod (new_exponent hg.d_pos hp).1 hnp
    have he : f.comp (evalAt (a+2*v)) = eval₂RingHom f (f (pointO (a+2*v))) := by
      apply Polynomial.ringHom_ext
      · intro x
        simp [evalAt]
      · simp [evalAt]
    change entryIdeal (((FibFrame.Packed.primitiveMatrix.map (evalAt (a+2*v))).map f).mat) = ⊤
    rw [Block.map_map,he]
    exact primitive_entryIdeal hu hPivot
  · intro j hj hjv
    exact step_no_rank_det_unit hr hg hacc hOne hp h5 hB hmb hj (hP j (mem_range.mpr hj) hjv)

end FibonacciSample
