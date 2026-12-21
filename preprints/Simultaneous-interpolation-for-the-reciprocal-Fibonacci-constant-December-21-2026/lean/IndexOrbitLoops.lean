module

public import IndexOrbitHeight

@[expose] public section

noncomputable section
open MeasureScout LaurentPolynomial
namespace FibFrame

variable {R K : Type*} [CommRing R] [Field K] [CharZero K]

theorem IndexOffsetState.a_next {m A H T : ℕ} {a h t : ℤ}
    (hs : IndexOffsetState m a h t A H T) :
    IndexOffsetState m (a+1) h t (A+1) H T :=
  ⟨by have := hs.aMatch; push_cast; omega, hs.hMatch, hs.tMatch⟩

theorem IndexOffsetState.h_next {m A H T : ℕ} {a h t : ℤ}
    (hs : IndexOffsetState m a h t A H T) :
    IndexOffsetState m a (h+1) t A (H+1) T :=
  ⟨hs.aMatch, by have := hs.hMatch; push_cast; omega, hs.tMatch⟩

theorem IndexOffsetState.time_add {m A H T : ℕ} {a h t : ℤ}
    (hs : IndexOffsetState m a h t A H T) (j : ℕ) :
    IndexOffsetState m a h (t+j) A H (T+j) :=
  ⟨hs.aMatch, hs.hMatch, by have := hs.tMatch; push_cast; omega⟩

theorem indexManyTLaurent_orbit
    (f : R →+* K) (α β δ : Rˣ) (m A H T : ℕ) (a h t : ℤ)
    (heval : IndexOrbitEval f α β δ m) (hm : 4 ∣ m)
    (hs : IndexOffsetState m a h t A H T) (j : ℕ) :
    (indexManyTLaurent α β δ a h t j).map (eval₂ f ((α.map f)^m)) =
      (IndexPath.manyT A H T j).edge.map (Rat.castHom K) := by
  induction j with
  | zero => simp [indexManyTLaurent, IndexPath.manyT, IndexPath.start]
  | succ j ih =>
    rw [indexManyTLaurent, Block.map_mul, IndexPath.manyT, IndexPath.trans, Block.map_mul]
    exact congrArg₂ Block.mul
      (indexStepTLaurent_orbit f α β δ m A H (T+j) a h (t+j) heval hm (hs.time_add j)) ih

theorem indexManyFixedLALaurent_orbit
    (f : R →+* K) (α β δ : Rˣ) (m A H T : ℕ) (a h t : ℤ)
    (heval : IndexOrbitEval f α β δ m) (hm : 4 ∣ m)
    (hs : IndexOffsetState m a h t A H T) (j : ℕ) :
    (indexManyFixedLALaurent α β δ a h (t+j) j).map (eval₂ f ((α.map f)^m)) =
      (IndexPath.manyFixedLA A H T j).edge.map (Rat.castHom K) := by
  induction j generalizing A a with
  | zero => simp [indexManyFixedLALaurent, IndexPath.manyFixedLA, IndexPath.start]
  | succ j ih =>
    rw [indexManyFixedLALaurent, Block.map_mul,
      show t+(j+1 : ℕ)-1=t+j by push_cast; ring, IndexPath.manyFixedLA,
      IndexPath.trans, Block.map_mul, IndexPath.reindex_edge]
    exact congrArg₂ Block.mul (ih (A+1) (a+1) hs.a_next)
      (indexStepFixedLALaurent_orbit f α β δ m A H (T+(j+1)) a h
        (t+(j+1 : ℕ)) heval hm (hs.time_add (j+1)))

theorem indexManyFixedLHLaurent_orbit
    (f : R →+* K) (α β δ : Rˣ) (m A H T : ℕ) (a h t : ℤ)
    (heval : IndexOrbitEval f α β δ m) (hm : 4 ∣ m)
    (hs : IndexOffsetState m a h t A H T) (hj : 2 ∣ A) (j : ℕ) :
    (indexManyFixedLHLaurent α β δ a h (t+2*j) j).map (eval₂ f ((α.map f)^m)) =
      (IndexPath.manyFixedLH A H T hj j).edge.map (Rat.castHom K) := by
  induction j generalizing H h with
  | zero => simp [indexManyFixedLHLaurent, IndexPath.manyFixedLH, IndexPath.start]
  | succ j ih =>
    rw [indexManyFixedLHLaurent, Block.map_mul,
      show t+2*(j+1 : ℕ)-2=t+2*j by push_cast; ring, ih (H+1) (h+1) hs.h_next,
      indexStepFixedLHLaurent_orbit f α β δ m A H (T+2*j) a h (t+2*j) heval hm (by
        convert hs.time_add (2*j) using 1; push_cast; ring)]
    simp only [IndexPath.manyFixedLH, IndexPath.trans, Block.map_mul, IndexPath.reindex_edge, IndexPath.stepFixedLH]


set_option maxHeartbeats 1000000 in
theorem indexHeightDenLaurent_orbit
    (f : R →+* K) (α β δ : Rˣ) (m A H T : ℕ) (a h t : ℤ)
    (heval : IndexOrbitEval f α β δ m) (hm : 4 ∣ m)
    (hs : IndexOffsetState m a h t A H T) (hj : 2 ∣ A) (j : ℕ) :
    eval₂ f ((α.map f)^m) (indexHeightDenLaurent α β δ a h (t+2*j) j) =
      (↑(IndexPath.manyFixedLH A H T hj j).den : K)⁻¹ := by
  induction j generalizing H h with
  | zero => simp [indexHeightDenLaurent, IndexPath.manyFixedLH, IndexPath.start]
  | succ j ih =>
    have hS : IndexOffsetState m a h (t+2*j) A H (T+2*j) := by
      convert hs.time_add (2*j) using 1; push_cast; ring
    rw [indexHeightDenLaurent, map_mul, map_mul,
      show t+2*(j+1 : ℕ)-2=t+2*j by push_cast; ring,
      show t+2*(j+1 : ℕ)-1=(t+2*j)+1 by push_cast; ring,
      ih (H+1) (h+1) hs.h_next]
    simp only [IndexPath.manyFixedLH, IndexPath.trans, IndexPath.reindex_den]
    have h₀ := indexBackCoeffLaurent_orbit f α β δ m A H (T+2*j) a h (t+2*j) heval hm hS
    have h₁ := indexBackCoeffLaurent_orbit f α β δ m A H (T+2*j+1) a h (t+2*j+1)
      heval hm hS.time_next
    refine (congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) h₀ h₁)).trans ?_
    simp only [IndexPath.stepFixedLH, Rat.cast_mul, Rat.cast_inv, mul_inv_rev, inv_inv]

@[simp] theorem indexManyT_den (A H T j : ℕ) :
    (IndexPath.manyT A H T j).den = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [IndexPath.manyT, IndexPath.trans, IndexPath.stepT, ih]

@[simp] theorem indexManyFixedLA_den (A H T j : ℕ) :
    (IndexPath.manyFixedLA A H T j).den = 1 := by
  induction j generalizing A with
  | zero => rfl
  | succ j ih => simp [IndexPath.manyFixedLA, IndexPath.trans, IndexPath.stepFixedLA, ih]

theorem indexBlock_mul_assoc {S : Type*} [CommRing S] (A B C : Block S) :
    (A.mul B).mul C = A.mul (B.mul C) := by
  apply Block.ext_parts <;> simp only [Block.mul] <;> ring
end FibFrame
