module

public import IndexOrbitStep

@[expose] public section

noncomputable section
open MeasureScout LaurentPolynomial
namespace FibFrame

variable {R K : Type*} [CommRing R] [Field K] [CharZero K]

theorem indexBackCoeffLaurent_orbit
    (f : R →+* K) (α β δ : Rˣ) (m A H T : ℕ) (a h t : ℤ)
    (heval : IndexOrbitEval f α β δ m)
    (hm : 4 ∣ m) (hs : IndexOffsetState m a h t A H T) :
    eval₂ f ((α.map f)^m) (indexBackCoeffLaurent α β δ a h t) =
      (indexBackCoeff A H T : K) := by
  obtain ⟨ha, hh, ht⟩ := hs
  rw [indexBackCoeffLaurent, map_mul, indexBackCoeff, Rat.cast_mul]
  exact congrArg₂ (· * ·) (heval.sign (a+h) (A+H) (6*m+m/2) (by omega) (by omega))
    (heval.fib 7 (a+t+1) (A+T+1) (by omega))

theorem indexStepBackTLaurent_orbit
    (f : R →+* K) (α β δ : Rˣ) (m A H T : ℕ) (a h t : ℤ)
    (heval : IndexOrbitEval f α β δ m)
    (hm : 4 ∣ m) (hs : IndexOffsetState m a h t A H T) :
    (indexStepBackTLaurent α β δ a h t).map (eval₂ f ((α.map f)^m)) =
      (indexStepBackT A H T).map (Rat.castHom K) := by
  obtain ⟨ha, hh, ht⟩ := hs
  let L := A+2*H+T
  let l := a+2*h+t
  have hL : (L : ℤ) = 8*m+l := by dsimp [L,l]; omega
  have h₁ := heval.fib 8 (l+2) (L+2) (by omega)
  have h₂ := heval.fib 14 (a+l+2) (A+L+2) (by omega)
  have h₃ := heval.fib 1 (t+1) (T+1) (by omega)
  have he := heval.sign (a+h) (A+H) (6*m+m/2) (by omega) (by omega)
  have hB := indexBackCoeffLaurent_orbit f α β δ m A H T a h t heval hm ⟨ha,hh,ht⟩
  dsimp [l] at h₁ h₂
  dsimp [indexStepBackTLaurent, indexStepBackT, Block.map]
  simp only [map_zero, map_add, map_mul, map_neg, h₁,h₂,hB,
    Rat.cast_add, Rat.cast_mul, Rat.cast_zero, Rat.cast_neg]
  exact Block.ext_parts (congrArg₂ (· + ·) rfl (congrArg₂ (· * ·) he h₃)) rfl rfl rfl

theorem IndexOffsetState.time_next {m A H T : ℕ} {a h t : ℤ}
    (hs : IndexOffsetState m a h t A H T) :
    IndexOffsetState m a h (t+1) A H (T+1) :=
  ⟨hs.aMatch,hs.hMatch,by have := hs.tMatch; push_cast; omega⟩

theorem indexStepFixedLHLaurent_orbit
    (f : R →+* K) (α β δ : Rˣ) (m A H T : ℕ) (a h t : ℤ)
    (heval : IndexOrbitEval f α β δ m)
    (hm : 4 ∣ m) (hs : IndexOffsetState m a h t A H T) :
    (indexStepFixedLHLaurent α β δ a h t).map (eval₂ f ((α.map f)^m)) =
      (indexStepFixedLH A H T).map (Rat.castHom K) := by
  have h₀ := indexBackCoeffLaurent_orbit f α β δ m A H T a h t heval hm hs
  have h₁ := indexBackCoeffLaurent_orbit f α β δ m A H (T+1) a h (t+1) heval hm hs.time_next
  have hU := indexStepBackTLaurent_orbit f α β δ m A H T a h t heval hm hs
  have hV := indexStepBackTLaurent_orbit f α β δ m A H (T+1) a h (t+1) heval hm hs.time_next
  have hl := heval.luc 7 (a+2*h+1) (A+2*H+1) (by have := hs.aMatch; have := hs.hMatch; omega)
  have he := heval.sign h H (m/2) hs.hMatch (by omega)
  let E := eval₂ f ((α.map f)^m)
  have huA := congrArg Block.a hU
  have huB := congrArg Block.b hU
  have huC := congrArg Block.c hU
  have huD := congrArg Block.d hU
  have hvA := congrArg Block.a hV
  have hvB := congrArg Block.b hV
  have hvC := congrArg Block.c hV
  have hvD := congrArg Block.d hV
  simp only [Block.map] at huA huB huC huD hvA hvB hvC hvD
  dsimp [indexStepFixedLHLaurent, indexStepFixedLH, indexBlockAdd, Block.map, Block.scale,
    Block.eye, Block.mul]
  simp only [map_add, map_mul, map_neg, h₀,h₁,
    huA,huB,huC,huD,hvA,hvB,hvC,hvD, mul_one, mul_zero, zero_add, neg_one_mul,
    sub_eq_add_neg, Rat.cast_add, Rat.cast_mul, Rat.cast_neg]
  apply Block.ext_parts
  · exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) he hl) rfl) rfl)) rfl
  · exact congrArg₂ (· + ·)
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) he hl) rfl) rfl) rfl
  · exact congrArg₂ (· + ·)
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) he hl) rfl) rfl) rfl
  · exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) he hl) rfl) rfl)) rfl

end FibFrame
