module

public import CodeMeaning
public import IndexOrbitLaurent
public import IndexWalkSchedule

@[expose] public section

noncomputable section
open MeasureScout LaurentPolynomial
namespace FibFrame

variable {R K : Type*} [CommRing R] [Field K] [CharZero K]

/-- The affine offsets are signed, while the actual frame index is natural. -/
structure IndexOffsetState (m : ℕ) (a h t : ℤ) (A H T : ℕ) : Prop where
  aMatch : (A : ℤ) = 6*m+a
  hMatch : (H : ℤ) = (m/2 : ℕ)+h
  tMatch : (T : ℤ) = m+t

theorem indexStepALaurent_orbit
    (f : R →+* K) (α β δ : Rˣ) (m A H T : ℕ) (a h t : ℤ)
    (hα : (f α : K)^2 = f α + 1) (hβ : f β = 1-f α)
    (hδ : f δ = delta (f α)) (hm : 4 ∣ m) (hs : IndexOffsetState m a h t A H T) :
    (indexStepALaurent α β δ a h t).map (eval₂ f ((α.map f.toMonoidHom)^m)) =
      (indexStepA A H T).map (Rat.castHom K) := by
  obtain ⟨ha, hh, ht⟩ := hs
  let L := A+2*H+T
  let l := a+2*h+t
  have hL : (L : ℤ) = 8*m+l := by dsimp [L,l]; omega
  let V := eval₂ f ((α.map f.toMonoidHom)^m)
  let F' := indexFibLaurent α β δ
  have hF (i j : ℤ) (n : ℕ) (hn : (n : ℤ) = i*m+j) :
      V (F' i j) = (F n : K) :=
    indexFibLaurent_orbit f α β δ m n i j hα hβ hδ (by omega) hn
  have hE (u : ℤ) (v k : ℕ) (hv : (v : ℤ) = k+u) (hk : 2 ∣ k) :
      V (C (↑((-1 : Rˣ)^u) : R)) = (e v : K) := by
    dsimp [V]
    rw [eval₂_C]
    have hn : (-1 : Rˣ).map f.toMonoidHom = (-1 : Kˣ) := by
      apply Units.ext
      change f (-1) = -1
      simp
    have hEq : f (↑((-1 : Rˣ)^u) : R) = (↑((-1 : Kˣ)^u) : K) := by
      rw [← hn, ← map_zpow]
      rfl
    rw [hEq]
    exact indexSign_orbit k v u hk hv
  have h₁ := hF 7 (a+t+1) (A+T+1) (by omega)
  have h₂ := hF 8 (l+2) (L+2) (by omega)
  have h₃ := hF 14 (a+l+2) (A+L+2) (by omega)
  have h₄ := hF 14 (a+l+3) (A+L+3) (by omega)
  have h₅ := hF 7 (a+2*h+1) (A+2*H+1) (by omega)
  have h₆ := hF 6 (a+1) (A+1) (by omega)
  have he := hE (a+h) (A+H) (6*m+m/2) (by omega) (by omega)
  have he' := hE (l+h) (L+H) (8*m+m/2) (by omega) (by omega)
  change (Block.mk (-C (↑((-1 : Rˣ)^(a+h)) : R) * F' 7 (a+t+1) * F' 8 (l+2))
    (F' 14 (a+l+2) * F' 8 (l+2))
    (-C (↑((-1 : Rˣ)^(a+h)) : R) * F' 7 (a+t+1) * F' 14 (a+l+3))
    (F' 14 (a+l+3) * F' 14 (a+l+2) +
      C (↑((-1 : Rˣ)^(l+h)) : R) * F' 7 (a+2*h+1) * F' 6 (a+1))).map V = _
  simp only [indexStepA, Block.map, map_add, map_mul, map_neg,
    h₁, h₂, h₃, h₄, h₅, h₆, he, he']
  rfl


/-- Package the Binet and parity facts used repeatedly by Laurent edge
specialization, independently of the choice of the indexing offsets. -/
structure IndexOrbitEval (f : R →+* K) (α β δ : Rˣ) (m : ℕ) where
  fib : ∀ (i j : ℤ) (n : ℕ), (n : ℤ) = i*m+j →
    eval₂ f ((α.map f.toMonoidHom)^m) (indexFibLaurent α β δ i j) = (F n : K)
  luc : ∀ (i j : ℤ) (n : ℕ), (n : ℤ) = i*m+j →
    eval₂ f ((α.map f.toMonoidHom)^m) (indexLucLaurent α β i j) = (luc n : K)
  sign : ∀ (u : ℤ) (v k : ℕ), (v : ℤ) = k+u → 2 ∣ k →
    eval₂ f ((α.map f.toMonoidHom)^m) (C (↑((-1 : Rˣ)^u) : R)) = (e v : K)

theorem IndexOrbitEval.ofUnits (f : R →+* K) (α β δ : Rˣ) (m : ℕ)
    (hα : (f α : K)^2 = f α + 1) (hβ : f β = 1-f α)
    (hδ : f δ = delta (f α)) (hm : 2 ∣ m) : IndexOrbitEval f α β δ m where
  fib i j n := indexFibLaurent_orbit f α β δ m n i j hα hβ hδ hm
  luc i j n := indexLucLaurent_orbit f α β m n i j hα hβ hm
  sign u v k hv hk := by
    rw [eval₂_C]
    have hn : (-1 : Rˣ).map f.toMonoidHom = (-1 : Kˣ) := by
      apply Units.ext
      change f (-1) = -1
      simp
    have hEq : f (↑((-1 : Rˣ)^u) : R) = (↑((-1 : Kˣ)^u) : K) := by
      rw [← hn, ← map_zpow]
      rfl
    rw [hEq]
    exact indexSign_orbit k v u hk hv

theorem indexStepTLaurent_orbit
    (f : R →+* K) (α β δ : Rˣ) (m A H T : ℕ) (a h t : ℤ)
    (heval : IndexOrbitEval f α β δ m)
    (hm : 4 ∣ m) (hs : IndexOffsetState m a h t A H T) :
    (indexStepTLaurent α β δ a h t).map (eval₂ f ((α.map f.toMonoidHom)^m)) =
      (indexStepT A H T).map (Rat.castHom K) := by
  obtain ⟨ha, hh, ht⟩ := hs
  let L := A+2*H+T
  let l := a+2*h+t
  have hL : (L : ℤ) = 8*m+l := by dsimp [L,l]; omega
  have h₁ := heval.fib 8 (l+2) (L+2) (by omega)
  have h₂ := heval.fib 7 (a+t+1) (A+T+1) (by omega)
  have h₃ := heval.fib 14 (a+l+2) (A+L+2) (by omega)
  have h₄ := heval.fib 1 (t+1) (T+1) (by omega)
  have he := heval.sign (a+h) (A+H) (6*m+m/2) (by omega) (by omega)
  dsimp [l] at h₁ h₃
  dsimp [indexStepTLaurent, indexStepT, Block.map]
  simp only [map_zero, map_add, map_mul, map_neg, h₁,h₃,Rat.cast_zero,
    Rat.cast_add, Rat.cast_mul, Rat.cast_neg]
  apply Block.ext_parts
  · rfl
  · rfl
  · exact congrArg₂ (fun x y : K => -x*y) he h₂
  · exact congrArg₂ (fun x y : K => x+y) rfl (congrArg₂ (· * ·) he h₄)

theorem indexStepFixedLALaurent_orbit
    (f : R →+* K) (α β δ : Rˣ) (m A H T : ℕ) (a h t : ℤ)
    (heval : IndexOrbitEval f α β δ m)
    (hm : 4 ∣ m) (hs : IndexOffsetState m a h t A H T) :
    (indexStepFixedLALaurent α β δ a h t).map (eval₂ f ((α.map f.toMonoidHom)^m)) =
      (indexStepFixedLA A H T).map (Rat.castHom K) := by
  obtain ⟨ha, hh, ht⟩ := hs
  let L := A+2*H+T
  let l := a+2*h+t
  have hL : (L : ℤ) = 8*m+l := by dsimp [L,l]; omega
  have h₁ := heval.fib 1 t T (by omega)
  have h₂ := heval.fib 8 (l+1) (L+1) (by omega)
  have h₃ := heval.fib 7 (a+t+1) (A+T+1) (by omega)
  have h₄ := heval.fib 14 (a+l+2) (A+L+2) (by omega)
  have he := heval.sign (a+h) (A+H) (6*m+m/2) (by omega) (by omega)
  dsimp [l] at h₂ h₄
  dsimp [indexStepFixedLALaurent, indexStepFixedLA, Block.map]
  simp only [map_mul, map_neg, h₂,h₄,Rat.cast_mul, Rat.cast_neg]
  apply Block.ext_parts
  · exact congrArg₂ (fun x y : K => -x*y) he h₁
  · rfl
  · exact congrArg₂ (fun x y : K => -x*y) he h₃
  · rfl
end FibFrame
