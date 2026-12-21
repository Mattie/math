module

public import Binet
public import IndexLaurentSteps
public import Mathlib.Tactic.Group

@[expose] public section

noncomputable section
namespace FibFrame
open MeasureScout
variable {K : Type*} [Field K] [CharZero K]

theorem indexFibUnit_orbit (α β δ : Kˣ) (m n : ℕ) (i j : ℤ)
    (hα : (α : K)^2 = α + 1) (hβ : (β : K) = 1-(α : K))
    (hδ : (δ : K) = delta (α : K))
    (hm : 2 ∣ m) (hn : (n : ℤ) = i*m+j) :
    indexFibUnit α β δ (α^m) i j = (F n : K) := by
  have hab : α*β = (-1 : Kˣ) := by
    apply Units.ext
    change (α : K) * (β : K) = -1
    rw [hβ]
    exact pair_mul hα
  have hpow : α^m * β^m = 1 := by
    rw [← mul_pow, hab]
    obtain ⟨k, hk⟩ := hm
    rw [hk, pow_mul]
    simp
  have hb : (α^m)⁻¹ = β^m := inv_eq_of_mul_eq_one_right hpow
  have hA : α^j * (α^m)^i = α^n := by
    rw [← zpow_natCast α m, ← zpow_mul, ← zpow_add, ← zpow_natCast α n]
    congr 1
    rw [hn]
    ring
  have hB : β^j * (α^m)^(-i) = β^n := by
    calc
      _ = β^j * ((α^m)⁻¹)^i := by rw [inv_zpow, zpow_neg]
      _ = _ := by
        rw [hb, ← zpow_natCast β m, ← zpow_mul, ← zpow_add, ← zpow_natCast β n]
        congr 1
        rw [hn]
        ring
  unfold indexFibUnit
  simp only [← Units.val_mul, hA, hB, Units.val_pow_eq_pow_val,
    Units.val_inv_eq_inv_val, hβ, hδ, ← binet hα]
  rw [mul_left_comm, inv_mul_cancel₀ (delta_ne hα), mul_one]

omit [CharZero K] in
theorem indexSign_orbit (m n : ℕ) (j : ℤ) (hm : 2 ∣ m)
    (hn : (n : ℤ) = m+j) :
    (↑((-1 : Kˣ)^j) : K) = (e n : K) := by
  have h : (-1 : Kˣ)^m = 1 := by
    obtain ⟨k, hk⟩ := hm
    rw [hk,pow_mul]
    simp
  have hh : (-1 : Kˣ)^j = (-1 : Kˣ)^n := by
    rw [← zpow_natCast _ n, hn, zpow_add, zpow_natCast, h, one_mul]
  rw [hh, Units.val_pow_eq_pow_val]
  simp [e]


/-- Binet specialization for a Laurent Fibonacci factor, with no
nonnegativity assumption on its offset. -/
theorem indexFibLaurent_orbit {R : Type*} [CommRing R]
    (f : R →+* K) (α β δ : Rˣ) (m n : ℕ) (i j : ℤ)
    (hα : (f α : K)^2 = f α + 1) (hβ : f β = 1-f α)
    (hδ : f δ = delta (f α)) (hm : 2 ∣ m) (hn : (n : ℤ) = i*m+j) :
    LaurentPolynomial.eval₂ f ((α.map f.toMonoidHom)^m) (indexFibLaurent α β δ i j) = (F n : K) := by
  rw [indexFibLaurent_eval]
  exact indexFibUnit_orbit _ _ _ m n i j hα hβ hδ hm hn

/-- Binet specialization of the Lucas counterpart used by height moves. -/
theorem indexLucLaurent_orbit {R : Type*} [CommRing R]
    (f : R →+* K) (α β : Rˣ) (m n : ℕ) (i j : ℤ)
    (hα : (f α : K)^2 = f α + 1) (hβ : f β = 1-f α)
    (hm : 2 ∣ m) (hn : (n : ℤ) = i*m+j) :
    LaurentPolynomial.eval₂ f ((α.map f.toMonoidHom)^m) (indexLucLaurent α β i j) = (luc n : K) := by
  let A := α.map f.toMonoidHom
  let B := β.map f.toMonoidHom
  have hab : A*B = (-1 : Kˣ) := by
    apply Units.ext
    change f α * f β = -1
    rw [hβ]
    exact pair_mul hα
  have hpow : A^m * B^m = 1 := by
    rw [← mul_pow, hab]
    obtain ⟨k, hk⟩ := hm
    rw [hk,pow_mul]
    simp
  have hb : (A^m)⁻¹ = B^m := inv_eq_of_mul_eq_one_right hpow
  have hA : A^j * (A^m)^i = A^n := by
    rw [← zpow_natCast A m, ← zpow_mul, ← zpow_add, ← zpow_natCast A n]
    congr 1
    rw [hn]
    ring
  have hB : B^j * (A^m)^(-i) = B^n := by
    calc
      _ = B^j * ((A^m)⁻¹)^i := by rw [inv_zpow, zpow_neg]
      _ = _ := by
        rw [hb, ← zpow_natCast B m, ← zpow_mul, ← zpow_add, ← zpow_natCast B n]
        congr 1
        rw [hn]
        ring
  simp only [indexLucLaurent, map_add, map_mul, LaurentPolynomial.eval₂_C,
    LaurentPolynomial.eval₂_T]
  have hca : f (↑(α^j) : R) = (↑(A^j) : K) := by
    dsimp [A]
    rw [← map_zpow]
    rfl
  have hcb : f (↑(β^j) : R) = (↑(B^j) : K) := by
    dsimp [B]
    rw [← map_zpow]
    rfl
  rw [hca,hcb]
  change (↑(A^j) : K) * ↑((A^m)^i) + (↑(B^j) : K) * ↑((A^m)^(-i)) = _
  simp only [← Units.val_mul, hA, hB, Units.val_pow_eq_pow_val]
  change f α ^ n + f β ^ n = _
  rw [hβ, luc_binet hα]
end FibFrame
