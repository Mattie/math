module

public import IndexLiftCredit
public import IndexHalfCharge

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciSample
namespace FibFrame

def indexMoreZmod (p m k : ℕ) (h : k ≤ m) : ZMod (p^m) →+* ZMod (p^k) :=
  ZMod.castHom (pow_dvd_pow p h) _

def indexMoreGolden (p m k : ℕ) (h : k ≤ m) : ModGolden p m →+* ModGolden p k where
  toFun x := ⟨indexMoreZmod p m k h x.re,indexMoreZmod p m k h x.im⟩
  map_one' := by
    apply QuadraticAlgebra.ext
    · exact map_one _
    · exact map_zero _
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_add' _ _ := by apply QuadraticAlgebra.ext <;> simp
  map_mul' _ _ := by apply QuadraticAlgebra.ext <;> simp

@[simp] theorem indexMoreGolden_reduce (p m k : ℕ) (h : k ≤ m) (a : Packed.O) :
    indexMoreGolden p m k h (reduce p m a) = reduce p k a := by
  apply QuadraticAlgebra.ext
  · exact map_intCast (indexMoreZmod p m k h) a.re
  · exact map_intCast (indexMoreZmod p m k h) a.im

theorem indexMoreGolden_surjective (p m k : ℕ) (h : k ≤ m) :
    Function.Surjective (indexMoreGolden p m k h) := by
  intro v
  obtain ⟨a,rfl⟩ := indexReduce_surjective p k v
  exact ⟨reduce p m a,indexMoreGolden_reduce p m k h a⟩

theorem indexMoreGolden_comp (p m k j : ℕ) (h : k ≤ m) (h' : j ≤ k) :
    (indexMoreGolden p k j h').comp (indexMoreGolden p m k h) =
      indexMoreGolden p m j (h'.trans h) := by
  ext1 v
  obtain ⟨a,rfl⟩ := indexReduce_surjective p m v
  simp

theorem indexMoreGolden_coeff (p m k d : ℕ) (h : k ≤ m) :
    (indexRootCoeff p m d).map (indexMoreGolden p m k h).toMonoidHom = indexRootCoeff p k d := by
  have hQ : (ratioU (ZMod (p^m))).map (indexMoreGolden p m k h).toMonoidHom =
      ratioU (ZMod (p^k)) := by
    apply Units.ext
    change indexMoreGolden p m k h ((ratioU (ZMod (p^m))) : ModGolden p m) = _
    rw [← indexReduce_q,indexMoreGolden_reduce,indexReduce_q]
  unfold indexRootCoeff
  by_cases hd : Even d
  · simpa only [hd,ite_true] using hQ
  · simp only [hd,ite_false]
    apply Units.ext
    simp only [Units.coe_map,RingHom.coe_toMonoidHom,Units.val_neg,Units.val_pow_eq_pow_val,map_neg,map_pow]
    rw [← indexReduce_q,indexMoreGolden_reduce,indexReduce_q]

theorem indexMoreGolden_poly (p m k d : ℕ) (h : k ≤ m) :
    (indexRadicalPoly (indexRootDegree d) (indexRootCoeff p m d)).map (indexMoreGolden p m k h) =
      indexRadicalPoly (indexRootDegree d) (indexRootCoeff p k d) := by
  have hh := congrArg Units.val (indexMoreGolden_coeff p m k d h)
  simp only [Units.coe_map,RingHom.coe_toMonoidHom] at hh
  simp [indexRadicalPoly,hh]

def indexMoreReduce (p m k d : ℕ) (h : k ≤ m) : IndexRootRing p m d →+* IndexRootRing p k d :=
  AdjoinRoot.map (indexMoreGolden p m k h) _ _ (by rw [indexMoreGolden_poly])

theorem indexMoreReduce_double (p k d : ℕ) (h : k ≤ 2*k) :
    indexMoreReduce p (2*k) k d h = indexLiftReduce p k d := rfl

theorem indexMoreReduce_comp (p m k j d : ℕ) (h : k ≤ m) (h' : j ≤ k) :
    (indexMoreReduce p k j d h').comp (indexMoreReduce p m k d h) =
      indexMoreReduce p m j d (h'.trans h) := by
  unfold indexMoreReduce
  rw [AdjoinRoot.map_comp_map]
  ext1
  · ext1 a
    simp only [RingHom.comp_apply,AdjoinRoot.map_of]
    exact congrArg (fun f : ModGolden p m →+* ModGolden p j => AdjoinRoot.of _ (f a)) (indexMoreGolden_comp p m k j h h')
  · simp

@[simp] theorem indexMoreReduce_coeff (p m k d : ℕ) (h : k ≤ m) (a : Packed.O) :
    indexMoreReduce p m k d h (indexRootReduce p m d a) = indexRootReduce p k d a := by
  change indexMoreReduce p m k d h (AdjoinRoot.of _ (reduce p m a)) = AdjoinRoot.of _ (reduce p k a)
  rw [indexMoreReduce,AdjoinRoot.map_of,indexMoreGolden_reduce]

@[simp] theorem indexMoreReduce_coeff_comp (p m k d : ℕ) (h : k ≤ m) :
    (indexMoreReduce p m k d h).comp (indexRootReduce p m d) = indexRootReduce p k d := by
  ext1 a
  exact indexMoreReduce_coeff p m k d h a

theorem indexMoreReduce_eval (p m k d : ℕ) (h : k ≤ m) (P : Packed.O[X]) (x : IndexRootRing p m d) :
    indexMoreReduce p m k d h (P.eval₂ (indexRootReduce p m d) x) =
      P.eval₂ (indexRootReduce p k d) (indexMoreReduce p m k d h x) := by
  rw [hom_eval₂,indexMoreReduce_coeff_comp]

@[simp] theorem indexMoreReduce_mk (p m k d : ℕ) (h : k ≤ m) (P : (ModGolden p m)[X]) :
    indexMoreReduce p m k d h (AdjoinRoot.mk _ P) = AdjoinRoot.mk _ (P.map (indexMoreGolden p m k h)) := by
  unfold indexMoreReduce
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [hP,hQ]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,
      map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X,AdjoinRoot.map_root]
    exact congrArg (fun t => t * (AdjoinRoot.root _) ^ n) (AdjoinRoot.map_of _ _ _ _ _)

theorem indexMoreReduce_surjective (p m k d : ℕ) (h : k ≤ m) :
    Function.Surjective (indexMoreReduce p m k d h) := by
  intro z
  obtain ⟨Q,rfl⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨P,rfl⟩ := (Polynomial.map_surjective _ (indexMoreGolden_surjective p m k h)) Q
  exact ⟨AdjoinRoot.mk _ P,indexMoreReduce_mk p m k d h P⟩

def indexMoreRepr (p m d : ℕ) :
    IndexRootRing p m d →ₗ[ModGolden p m] (ModGolden p m)[X] :=
  AdjoinRoot.modByMonicHom (indexRadical_monic _ _ (indexRootDegree_ne d))

theorem indexMoreRepr_inverse (p m d : ℕ) (x : IndexRootRing p m d) :
    AdjoinRoot.mk _ (indexMoreRepr p m d x) = x := AdjoinRoot.mk_leftInverse _ x

theorem indexMoreRepr_reduce (p m k d : ℕ) (h : k ≤ m) (x : IndexRootRing p m d) :
    (indexMoreRepr p m d x).map (indexMoreGolden p m k h) =
      indexMoreRepr p k d (indexMoreReduce p m k d h x) := by
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
  unfold indexMoreRepr
  rw [indexMoreReduce_mk,AdjoinRoot.modByMonicHom_mk,AdjoinRoot.modByMonicHom_mk,
    map_modByMonic _ (indexRadical_monic _ _ (indexRootDegree_ne d)),indexMoreGolden_poly]

theorem indexMoreReduce_kernel_dvd (p m k d : ℕ) (h : k ≤ m) {x : IndexRootRing p m d}
    (hx : indexMoreReduce p m k d h x = 0) : (p:IndexRootRing p m d)^k ∣ x := by
  have h₀ := indexMoreRepr_reduce p m k d h x
  rw [hx,map_zero] at h₀
  let Q := indexMoreRepr p m d x
  have hQ (a : ℕ) : indexMoreGolden p m k h (Q.coeff a) = 0 := by
    simpa only [Q,coeff_map,coeff_zero] using congrArg (fun P : (ModGolden p k)[X] => P.coeff a) h₀
  have hp : C ((p:ModGolden p m)^k) ∣ Q := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro a
    obtain ⟨c,hc⟩ := indexReduce_surjective p m (Q.coeff a)
    have hz := hQ a
    rw [← hc,indexMoreGolden_reduce] at hz
    obtain ⟨b,hb⟩ := (reduce_zero_iff c).mp hz
    exact ⟨reduce p m b,by rw [← hc,hb,map_mul,map_pow,map_natCast]⟩
  have hh := map_dvd (AdjoinRoot.mk (indexRadicalPoly (indexRootDegree d) (indexRootCoeff p m d))) hp
  change _ ∣ AdjoinRoot.mk _ (indexMoreRepr p m d x) at hh
  rw [AdjoinRoot.mk_C,indexMoreRepr_inverse] at hh
  change (indexRootBase p m d) ((p:ModGolden p m)^k) ∣ x at hh
  rw [map_pow,map_natCast] at hh
  exact hh

theorem indexMoreRoot_pow_zero (p m d : ℕ) : (p:IndexRootRing p m d)^m = 0 := by
  have h : ((p^m:ℕ):ZMod (p^m)) = 0 := ZMod.natCast_self _
  have hh := congrArg ((indexRootBase p m d).comp (algebraMap (ZMod (p^m)) (ModGolden p m))) h
  rw [map_natCast,map_zero,Nat.cast_pow] at hh
  exact hh

theorem indexMore_cancel_scalar (p m j k d : ℕ) (hm : m = j+k) (hp : p ≠ 0) (x : IndexRootRing p m d)
    (hx : (p:IndexRootRing p m d)^j*x = 0) :
    indexMoreReduce p m k d (by omega) x = 0 := by
  subst m
  let m := j+k
  let B := indexMoreRepr p m d
  let a : ModGolden p m := (p:ModGolden p m)^j
  have ha : a • x = 0 := by
    rw [Algebra.smul_def]
    change (indexRootBase p m d) ((p:ModGolden p m)^j)*x = 0
    rw [map_pow,map_natCast]
    exact hx
  have hh := congrArg B ha
  rw [map_smul,map_zero] at hh
  have hz (i : ℕ) : a*(B x).coeff i = 0 := by
    simpa only [AddMonoidAlgebra.coeff_smul_apply,coeff_zero,smul_eq_mul] using
      congrArg (fun W : (ModGolden p m)[X] => W.coeff i) hh
  have hC (i : ℕ) : indexMoreGolden p m k (by dsimp [m]; omega) ((B x).coeff i) = 0 := by
    obtain ⟨u,hu⟩ := indexReduce_surjective p m ((B x).coeff i)
    have hZu := hz i
    rw [← hu] at hZu
    have hAu : reduce p m ((p:Packed.O)^j*u) = 0 := by
      simpa only [a,map_mul,map_pow,map_natCast] using hZu
    obtain ⟨v,hv⟩ := (reduce_zero_iff _).mp hAu
    have hc : (p:Packed.O)^j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp)
    have he : u = (p:Packed.O)^k*v := by
      apply mul_left_cancel₀ hc
      rw [hv]
      rw [show m=j+k from rfl,pow_add,mul_assoc]
    rw [← hu,indexMoreGolden_reduce]
    exact (reduce_zero_iff _).mpr ⟨v,he⟩
  rw [← indexMoreRepr_inverse p m d x,indexMoreReduce_mk]
  have hP : (B x).map (indexMoreGolden p m k (by dsimp [m]; omega)) = 0 := by
    ext1
    apply Finsupp.ext
    intro i
    rw [coeff_map,coeff_zero]
    exact hC i
  rw [hP,map_zero]

end FibFrame
