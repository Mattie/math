module

public import IndexGateParent

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciSample
namespace FibFrame

def indexLiftZmod (p e : ℕ) : ZMod (p^(2*e)) →+* ZMod (p^e) :=
  ZMod.castHom (pow_dvd_pow p (by omega)) _

def indexLiftGolden (p e : ℕ) : ModGolden p (2*e) →+* ModGolden p e where
  toFun x := ⟨indexLiftZmod p e x.re,indexLiftZmod p e x.im⟩
  map_one' := by
    apply QuadraticAlgebra.ext
    · exact map_one _
    · exact map_zero _
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_add' _ _ := by apply QuadraticAlgebra.ext <;> simp
  map_mul' _ _ := by apply QuadraticAlgebra.ext <;> simp

@[simp] theorem indexLiftGolden_reduce (p e : ℕ) (a : Packed.O) :
    indexLiftGolden p e (reduce p (2*e) a) = reduce p e a := by
  apply QuadraticAlgebra.ext
  · exact map_intCast (indexLiftZmod p e) a.re
  · exact map_intCast (indexLiftZmod p e) a.im

theorem indexLiftGolden_surjective (p e : ℕ) : Function.Surjective (indexLiftGolden p e) := by
  intro v
  obtain ⟨a,rfl⟩ := indexReduce_surjective p e v
  exact ⟨reduce p (2*e) a,indexLiftGolden_reduce p e a⟩

theorem indexLiftGolden_kernel_mul (p e : ℕ) {x y : ModGolden p (2*e)}
    (hx : indexLiftGolden p e x = 0) (hy : indexLiftGolden p e y = 0) : x*y = 0 := by
  obtain ⟨a,rfl⟩ := indexReduce_surjective p (2*e) x
  obtain ⟨b,rfl⟩ := indexReduce_surjective p (2*e) y
  rw [indexLiftGolden_reduce] at hx hy
  obtain ⟨c,rfl⟩ := reduce_zero_iff _ |>.mp hx
  obtain ⟨d,rfl⟩ := reduce_zero_iff _ |>.mp hy
  rw [← map_mul]
  apply (reduce_zero_iff _).mpr
  refine ⟨c*d,?_⟩
  rw [pow_mul,pow_two]
  ring

theorem indexLiftGolden_coeff (p e d : ℕ) :
    (indexRootCoeff p (2*e) d).map (indexLiftGolden p e).toMonoidHom = indexRootCoeff p e d := by
  have h : (ratioU (ZMod (p^(2*e)))).map (indexLiftGolden p e).toMonoidHom =
      ratioU (ZMod (p^e)) := by
    apply Units.ext
    change indexLiftGolden p e ((ratioU (ZMod (p^(2*e)))) : ModGolden p (2*e)) = _
    rw [← indexReduce_q, indexLiftGolden_reduce, indexReduce_q]
  unfold indexRootCoeff
  by_cases hd : Even d
  · simpa only [hd,ite_true] using h
  · simp only [hd,ite_false]
    apply Units.ext
    simp only [Units.coe_map,RingHom.coe_toMonoidHom,Units.val_neg,Units.val_pow_eq_pow_val,map_neg,map_pow]
    rw [← indexReduce_q,indexLiftGolden_reduce,indexReduce_q]

theorem indexLiftGolden_poly (p e d : ℕ) :
    (indexRadicalPoly (indexRootDegree d) (indexRootCoeff p (2*e) d)).map (indexLiftGolden p e) =
      indexRadicalPoly (indexRootDegree d) (indexRootCoeff p e d) := by
  have h := congrArg Units.val (indexLiftGolden_coeff p e d)
  simp only [Units.coe_map,RingHom.coe_toMonoidHom] at h
  simp [indexRadicalPoly,h]

def indexLiftReduce (p e d : ℕ) : IndexRootRing p (2*e) d →+* IndexRootRing p e d :=
  AdjoinRoot.map (indexLiftGolden p e) _ _ (by rw [indexLiftGolden_poly])

@[simp] theorem indexLiftReduce_coeff (p e d : ℕ) (a : Packed.O) :
    indexLiftReduce p e d (indexRootReduce p (2*e) d a) = indexRootReduce p e d a := by
  change indexLiftReduce p e d (AdjoinRoot.of _ (reduce p (2*e) a)) =
    AdjoinRoot.of _ (reduce p e a)
  rw [indexLiftReduce,AdjoinRoot.map_of,indexLiftGolden_reduce]

@[simp] theorem indexLiftReduce_mk (p e d : ℕ) (P : (ModGolden p (2*e))[X]) :
    indexLiftReduce p e d (AdjoinRoot.mk _ P) = AdjoinRoot.mk _ (P.map (indexLiftGolden p e)) := by
  unfold indexLiftReduce
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [hP,hQ]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,
      map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X,AdjoinRoot.map_root]
    exact congrArg (fun t => t * (AdjoinRoot.root _) ^ n) (AdjoinRoot.map_of _ _ _ _ _)

theorem indexLiftReduce_surjective (p e d : ℕ) : Function.Surjective (indexLiftReduce p e d) := by
  intro z
  obtain ⟨Q,rfl⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨P,rfl⟩ := (Polynomial.map_surjective _ (indexLiftGolden_surjective p e)) Q
  exact ⟨AdjoinRoot.mk _ P,indexLiftReduce_mk p e d P⟩

theorem indexLiftReduce_kernel_mul (p e d : ℕ) {x y : IndexRootRing p (2*e) d}
    (hx : indexLiftReduce p e d x = 0) (hy : indexLiftReduce p e d y = 0) : x*y = 0 := by
  let G := indexRadicalPoly (indexRootDegree d) (indexRootCoeff p (2*e) d)
  have hG : G.Monic := indexRadical_monic _ _ (indexRootDegree_ne d)
  let P := AdjoinRoot.modByMonicHom hG x
  let Q := AdjoinRoot.modByMonicHom hG y
  have hP : AdjoinRoot.mk G P = x := AdjoinRoot.mk_leftInverse hG x
  have hQ : AdjoinRoot.mk G Q = y := AdjoinRoot.mk_leftInverse hG y
  have h (z : AdjoinRoot G) (hz : indexLiftReduce p e d z = 0) :
      (AdjoinRoot.modByMonicHom hG z).map (indexLiftGolden p e) = 0 := by
    obtain ⟨F,rfl⟩ := AdjoinRoot.mk_surjective z
    rw [indexLiftReduce_mk,AdjoinRoot.mk_eq_zero] at hz
    rw [AdjoinRoot.modByMonicHom_mk,map_modByMonic _ hG,indexLiftGolden_poly]
    exact (modByMonic_eq_zero_iff_dvd (indexRadical_monic _ _ (indexRootDegree_ne d))).mpr hz
  have hPc := h x hx
  have hQc := h y hy
  have hZ : P*Q = 0 := by
    ext1
    apply Finsupp.ext
    intro n
    rw [coeff_mul,coeff_zero]
    apply Finset.sum_eq_zero
    intro k _
    apply indexLiftGolden_kernel_mul p e
    · simpa [coeff_map] using congrArg (fun W : _[X] => W.coeff k.1) hPc
    · simpa [coeff_map] using congrArg (fun W : _[X] => W.coeff k.2) hQc
  rw [← hP,← hQ,← map_mul,hZ,map_zero]

end FibFrame
