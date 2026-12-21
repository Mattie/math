module

public import IndexDual
public import IndexBinetPath

@[expose] public section

noncomputable section
open TrivSqZeroExt LaurentPolynomial
open scoped DualNumber
namespace FibFrame
variable {S : Type*} [CommRing S]

def indexDualPoint (x : Sˣ) : (S[ε])ˣ :=
  (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (show IsUnit ((⟨(x:S), (x:S)⟩ : S[ε]).fst)
    from x.isUnit)).unit

theorem indexDualPoint_val (x : Sˣ) :
    (indexDualPoint x : S[ε]) = ⟨(x:S),(x:S)⟩ := IsUnit.unit_spec _

theorem indexDualPoint_pow (x : Sˣ) (n : ℕ) :
    fst ((indexDualPoint x : S[ε])^n) = (x:S)^n ∧
      snd ((indexDualPoint x : S[ε])^n) = (n : S)*(x:S)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    constructor
    · rw [fst_mul, ih.1, indexDualPoint_val, pow_succ]
      rfl
    · rw [DualNumber.snd_mul, ih.1, ih.2, indexDualPoint_val, pow_succ]
      simp only [Nat.cast_succ]
      change (x:S)^n * (x:S) + (n:S)*(x:S)^n * (x:S) = ((n:S)+1)*((x:S)^n*(x:S))
      ring

/-- Cancelling X-denominators before taking the first-order coefficient
of the simple Fibonacci normalization. -/
theorem indexDual_fib_simple (x α β δ : Sˣ) (j i : ℕ)
    (hzero : indexFibUnit α β δ x i j = 0) (hi : IsUnit (2*(i : S)))
    (hcoeff : ∀ u : Sˣ, (↑(u.map (inlHom S S).toMonoidHom) : S[ε]) = inl ↑u) :
    IsUnit (snd (indexFibUnit (α.map (inlHom S S).toMonoidHom)
      (β.map (inlHom S S).toMonoidHom) (δ.map (inlHom S S).toMonoidHom)
      (indexDualPoint x) i j)) := by
  let y := indexDualPoint x
  let F := indexFibUnit (α.map (inlHom S S).toMonoidHom) (β.map (inlHom S S).toMonoidHom)
    (δ.map (inlHom S S).toMonoidHom) y i j
  have hF :
      (↑y : S[ε])^i * inl (δ:S) * F =
        inl ((α:S)^j) * (↑y : S[ε])^(i+i) - inl ((β:S)^j) := by
    unfold F indexFibUnit
    simp only [zpow_natCast,zpow_neg,← inv_pow,← Units.val_pow_eq_pow_val,
      ← map_pow,← map_inv,hcoeff]
    change (↑y : S[ε])^i * inl (δ:S) *
      (inl (↑δ⁻¹ : S) * (inl ((α:S)^j) * (↑y : S[ε])^i -
        inl ((β:S)^j) * (↑(y⁻¹) : S[ε])^i)) = _
    have hh : (↑y : S[ε])^i * (↑(y⁻¹) : S[ε])^i = 1 := by rw [← mul_pow,Units.mul_inv,one_pow]
    have hh' : inl (δ:S) * inl (↑δ⁻¹ : S) = (1 : S[ε]) := by
      rw [← inl_mul,Units.mul_inv,inl_one]
    rw [mul_assoc, ← mul_assoc (inl (δ:S)), hh', one_mul, mul_sub, pow_add]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    linear_combination -(inl ((β:S)^j)) * hh
  have hfst : fst F = 0 := by
    change indexDualReduction F = 0
    have hy : y.map indexDualReduction.toMonoidHom = x := by
      apply Units.ext
      rw [Units.coe_map]
      change fst (indexDualPoint x : S[ε]) = _
      rw [indexDualPoint_val]
      rfl
    have hu (u : Sˣ) : (u.map (inlHom S S).toMonoidHom).map indexDualReduction.toMonoidHom = u := by
      apply Units.ext
      change fst ((inlHom S S) (u:S)) = _
      rfl
    unfold F indexFibUnit
    have H := hzero
    unfold indexFibUnit at H
    simp only [map_mul,map_sub,← map_zpow,← map_inv] at *
    change _ = 0
    rw [← show indexDualReduction (↑((δ.map (inlHom S S).toMonoidHom)⁻¹) : S[ε]) = ↑δ⁻¹ from
      congrArg (fun z : Sˣ => (↑(z⁻¹) : S)) (hu δ)] at H
    have hc (v : (S[ε])ˣ) : indexDualReduction (v : S[ε]) = ↑(v.map indexDualReduction.toMonoidHom) := rfl
    simp only [hc,map_zpow,map_inv,hu,hy] at *
    exact H
  have hs := congrArg snd hF
  have hs' : (x:S)^i * (δ:S) * snd F =
      ((α:S)^j) * (2*(i:S)) * (x:S)^(i+i) := by
    simp only [DualNumber.snd_mul, fst_mul, fst_inl, snd_inl, snd_sub,
      hfst, zero_mul, mul_zero, add_zero, sub_zero] at hs
    change fst ((indexDualPoint x : S[ε])^i) * (δ:S) * snd F =
      (α:S)^j * snd ((indexDualPoint x : S[ε])^(i+i)) at hs
    rw [(indexDualPoint_pow x i).1,(indexDualPoint_pow x (i+i)).2] at hs
    push_cast at hs
    linear_combination hs
  exact isUnit_of_mul_isUnit_right (hs'.symm ▸ (((α.isUnit.pow j).mul hi).mul (x.isUnit.pow _)))


theorem indexFibUnit_map {T : Type*} [CommRing T] (f : S →+* T)
    (α β δ x : Sˣ) (i j : ℤ) :
    f (indexFibUnit α β δ x i j) =
      indexFibUnit (α.map f.toMonoidHom) (β.map f.toMonoidHom)
        (δ.map f.toMonoidHom) (x.map f.toMonoidHom) i j := by
  simp only [indexFibUnit,map_mul,map_sub,← map_zpow,Units.coe_map,Units.coe_map_inv]
  rfl

theorem indexDualPoint_fst (x : Sˣ) :
    (indexDualPoint x).map indexDualReduction.toMonoidHom = x := by
  apply Units.ext
  change fst (indexDualPoint x : S[ε]) = _
  rw [indexDualPoint_val]
  rfl

theorem indexDual_unit_fst (u : Sˣ) :
    (u.map (inlHom S S).toMonoidHom).map indexDualReduction.toMonoidHom = u := by
  apply Units.ext
  rfl

theorem indexDualFib_fst (α β δ x : Sˣ) (i j : ℤ) :
    fst (indexFibUnit (α.map (inlHom S S).toMonoidHom)
      (β.map (inlHom S S).toMonoidHom) (δ.map (inlHom S S).toMonoidHom)
      (indexDualPoint x) i j) = indexFibUnit α β δ x i j := by
  have he := indexFibUnit_map (indexDualReduction (R := S))
    (α.map (inlHom S S).toMonoidHom) (β.map (inlHom S S).toMonoidHom)
    (δ.map (inlHom S S).toMonoidHom) (indexDualPoint x) i j
  rw [indexDual_unit_fst,indexDual_unit_fst,indexDual_unit_fst,indexDualPoint_fst] at he
  exact he
end FibFrame
