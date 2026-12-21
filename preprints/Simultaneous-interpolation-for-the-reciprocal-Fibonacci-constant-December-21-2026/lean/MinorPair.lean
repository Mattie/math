module

public import MinorNorm
public import LeadUnits

@[expose] public section

set_option autoImplicit false
noncomputable section
open Function Matrix Thin
namespace FibonacciSpacing

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

theorem norm_abs_pair (z : GoldenOrder) :
    ((Algebra.norm ℤ z).natAbs:ℝ) =
    |goldenEmbPlus (goldenOrderIncl z)| * |goldenEmbMinus (goldenOrderIncl z)| := by
  have hz : Algebra.norm ℤ z = z.norm := QuadraticAlgebra.det_toLinearMap_eq_norm z
  rw [← abs_mul,golden_norm_of_order,hz]
  rw [Nat.cast_natAbs,Int.cast_abs]

omit [Fintype κ] in
theorem selected_clear {A : Matrix ι κ GoldenOrder} {B : Matrix ι κ GoldenField}
    {c : ℕ} (h : A.map goldenOrderIncl = (c : GoldenField) • B) (p : ι ↪ κ) :
    goldenOrderIncl (selected A p).det =
      (c:GoldenField)^Fintype.card ι * (selected B p).det := by
  rw [RingHom.map_det]
  have hh : (selected A p).map goldenOrderIncl = (c:GoldenField) • selected B p :=
    congrArg (fun C => selected C p) h
  change ((selected A p).map goldenOrderIncl).det = _
  rw [hh,Matrix.det_smul]

theorem minor_pair {A : Matrix ι κ GoldenOrder} {B : Matrix ι κ GoldenField}
    {c k : ℕ} (hc : 0 < c) (h : A.map goldenOrderIncl = (c : GoldenField) • B)
    (hs : Surjective B.mulVec)
    (hk : k ∣ A.mulVecLin.toAddMonoidHom.range.index) :
    ∃ p : ι ↪ κ, (selected B p).det ≠ 0 ∧ 0 < k ∧
      (k:ℝ) ≤ (c:ℝ)^(2*Fintype.card ι) *
        (|goldenEmbPlus (selected B p).det| * |goldenEmbMinus (selected B p).det|) := by
  obtain ⟨p,hp⟩ := exists_selected B hs
  have he := selected_clear h p
  have hcp : (c:GoldenField) ≠ 0 := by exact_mod_cast hc.ne'
  have hm : goldenOrderIncl (selected A p).det ≠ 0 :=
    he.trans_ne (mul_ne_zero (pow_ne_zero _ hcp) hp)
  have hd : (selected A p).det ≠ 0 := fun hz => hm (by rw [hz,map_zero])
  have hn : 0 < ((Algebra.norm ℤ (selected A p).det).natAbs:ℝ) := by
    rw [norm_abs_pair]
    exact mul_pos (abs_pos.mpr ((map_ne_zero_iff _ goldenEmbPlus.injective).mpr hm))
      (abs_pos.mpr ((map_ne_zero_iff _ goldenEmbMinus.injective).mpr hm))
  have hk' : k ≤ (Algebra.norm ℤ (selected A p).det).natAbs :=
    Nat.le_of_dvd (by exact_mod_cast hn) (hk.trans (selected_index_dvd A hd))
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos (hk.trans (selected_index_dvd A hd)) (by exact_mod_cast hn)
  refine ⟨p,hp,hk0,(show (k:ℝ) ≤ ((Algebra.norm ℤ (selected A p).det).natAbs:ℝ)
    by exact_mod_cast hk').trans_eq ?_⟩
  rw [norm_abs_pair,he,map_mul,map_mul,map_pow,map_pow,map_natCast,map_natCast,abs_mul,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ (c:ℝ)^Fintype.card ι),mul_comm 2,
    pow_mul]
  ring

end FibonacciSpacing
