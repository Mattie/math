module

public import Annihilator
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! # Choosing independent residue directions and compressing the remaining roots -/

open Finset Polynomial

namespace Expo.Degree

open Weighted
noncomputable section

def product {R : Type*} [CommRing R] (l : List R) : R[X] :=
  (l.map (fun a => X - C a)).prod

section Selection

variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
  {p : ℕ} [Fact p.Prime] [CharP S p] {π : R}

def free (p : ℕ) (φ : R →+* S) {r : ℕ} (v : Fin r → R) : Prop :=
  ∀ c : Fin r → ℕ, (∀ i, c i < p) → φ (∑ i, (c i : R) * v i) = 0 → ∀ i, c i = 0

omit [IsDomain R] [Fact p.Prime] in
private lemma grow {r : ℕ} (φ : R →+* S) (v : Fin r → R)
    (hf : free p φ v) (P : R[X]) (c : R)
    (hlin : ∀ z w : R, φ (P.eval (z + w + c)) = φ (P.eval (z + c)) + φ (P.eval (w + c)))
    (hz : φ (P.eval c) = 0) (hv : ∀ i, φ (P.eval (v i + c)) = 0)
    {a : R} (ha : φ (P.eval a) ≠ 0) :
    free p φ (Fin.cons (a-c) v : Fin (r+1) → R) := by
  let g : R →+ S := {
    toFun := fun x => φ (P.eval (x+c))
    map_zero' := by simpa using hz
    map_add' := hlin }
  have gg (x : R) (hx : φ x = 0) : g x = 0 := by
    change φ (P.eval (x+c)) = 0
    rw [← eval_map_apply, map_add, hx, zero_add, eval_map_apply, hz]
  intro u hu hs
  have h := gg _ hs
  have hu0 : u 0 = 0 := by
    rw [map_sum, Fin.sum_univ_succ] at h
    have he (i : Fin r) : g ((u i.succ : R) * v i) = 0 := by
      rw [← nsmul_eq_mul, map_nsmul, show g (v i) = 0 from hv i, nsmul_zero]
    simp only [Fin.cons_succ,Fin.cons_zero,he,sum_const_zero,add_zero] at h
    rw [← nsmul_eq_mul, map_nsmul,nsmul_eq_mul] at h
    have hg : g (a-c) ≠ 0 := by
      change φ (P.eval (a-c+c)) ≠ 0
      rwa [sub_add_cancel]
    have hd := (CharP.cast_eq_zero_iff S p (u 0)).mp ((mul_eq_zero.mp h).resolve_right hg)
    exact Nat.eq_zero_of_dvd_of_lt hd (hu 0)
  rw [Fin.sum_univ_succ] at hs
  simp only [hu0,Nat.cast_zero,zero_mul,zero_add,Fin.cons_succ] at hs
  intro i
  refine Fin.cases hu0 (fun j => ?_) i
  exact hf (fun i => u i.succ) (fun i => hu i.succ) hs j

structure Frame (p : ℕ) (π : R) (φ : R →+* S) (T : Subring R) (c : R)
    (l : List R) (r : ℕ) (P : R[X]) (v : Fin r → R) (xs : List R) : Prop where
  size : l.length = r + xs.length
  monic : P.Monic
  degree : P.natDegree = p ^ r
  coeffs : good p π 1 P
  factor : (X - C c) * product l ∣ P * product xs
  preserves : ∀ x ∈ T, P.eval x ∈ T
  indep : free p φ v
  vectors : ∀ i, v i ∈ T
  small : ∀ x ∈ xs, φ (P.eval x) = 0
  rest : ∀ x ∈ xs, x ∈ T
  linear : ∀ z w : R, φ (P.eval (z+w+c)) = φ (P.eval (z+c)) + φ (P.eval (w+c))
  zero : φ (P.eval c) = 0
  killed : ∀ i, φ (P.eval (v i+c)) = 0

lemma frame (hdiv : π ^ (p-1) ∣ (p : R)) (φ : R →+* S) (T : Subring R) {c : R}
    (hc : c ∈ T) (l : List R) (hl : ∀ x ∈ l, x ∈ T) :
    ∃ r P v xs, Frame p π φ T c l r P v xs := by
  have hp := (Fact.out : p.Prime)
  induction l with
  | nil =>
    refine ⟨0, X - C c, Fin.elim0, [], rfl, monic_X_sub_C _, by simp,
      good_linear hp π c, by simp [product], ?_, ?_, fun i => Fin.elim0 i,
      by simp, by simp, ?_, by simp, fun i => Fin.elim0 i⟩
    · intro x hx
      simpa only [eval_sub,eval_X,eval_C] using T.sub_mem hx hc
    · exact fun _ _ _ i => Fin.elim0 i
    · intro z w
      simp
  | cons a l ih =>
    obtain ⟨r,P,v,xs,h⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have ha : a ∈ T := hl a (by simp)
    have he (y : R) (ys : List R) : product (y::ys) = (X-C y) * product ys := rfl
    by_cases hz : φ (P.eval a) = 0
    · refine ⟨r,P,v,a::xs,by simp [h.size, Nat.add_assoc],h.monic,h.degree,h.coeffs,?_,
        h.preserves,h.indep,h.vectors,?_,?_,h.linear,h.zero,h.killed⟩
      · rw [he,he,mul_left_comm (X-C c),mul_left_comm P]
        exact mul_dvd_mul (dvd_refl _) h.factor
      · exact List.forall_mem_cons.mpr ⟨hz,h.small⟩
      · exact List.forall_mem_cons.mpr ⟨ha,h.rest⟩
    let b := (P ^ (p-1)).eval a
    let Q := P ^ p - C b * P
    have hlt : (C b * P).natDegree < (P ^ p).natDegree := by
      refine (natDegree_C_mul_le b P).trans_lt ?_
      rw [h.monic.natDegree_pow,h.degree]
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pow_pos hp.pos (n := r))
    have hval (x : R) : φ (Q.eval x) = (φ (P.eval x)) ^ p - φ b * φ (P.eval x) := by
      simp [Q]
    have hkill (x : R) (h0 : φ (P.eval x) = 0) : φ (Q.eval x) = 0 := by
      rw [hval,h0,zero_pow hp.ne_zero,mul_zero,sub_zero]
    refine ⟨r+1,Q,Fin.cons (a-c) v,xs,by simp [h.size,add_right_comm],
      (h.monic.pow p).sub_of_left (degree_lt_degree hlt),?_,good_step hp hdiv h.coeffs b,?_,?_,
      grow φ v h.indep P c h.linear h.zero h.killed hz,?_,
      fun x hx => hkill x (h.small x hx),h.rest,?_,hkill _ h.zero,?_⟩
    · unfold Q
      rw [natDegree_sub_eq_left_of_natDegree_lt hlt,
        h.monic.natDegree_pow,h.degree,pow_succ']
    · have eq : Q = (P ^ (p-1) - C b) * P := by
        rw [sub_mul,← pow_succ,Nat.sub_add_cancel hp.one_lt.le]
      rw [he, mul_left_comm (X-C c),eq, mul_assoc]
      exact mul_dvd_mul X_sub_C_dvd_sub_C_eval h.factor
    · intro x hx
      have hb : b ∈ T := by
        unfold b
        rw [eval_pow]
        exact T.pow_mem (h.preserves a ha) _
      simp only [Q, eval_sub,eval_pow,eval_mul,eval_C]
      exact T.sub_mem (T.pow_mem (h.preserves x hx) _) (T.mul_mem hb (h.preserves x hx))
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using T.sub_mem ha hc
      · simpa using h.vectors j
    · intro z w
      rw [hval,hval,hval,h.linear,add_pow_char _ _ p]
      ring
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero,sub_add_cancel,hval,b,eval_pow,map_pow]
        rw [← pow_succ,Nat.sub_add_cancel hp.one_lt.le,sub_self]
      · rw [Fin.cons_succ]
        exact hkill _ (h.killed j)

end Selection

end
end Expo.Degree
