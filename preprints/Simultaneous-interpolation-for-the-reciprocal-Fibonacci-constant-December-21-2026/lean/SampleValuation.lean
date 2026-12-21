module

public import SampleLocal

@[expose] public section

noncomputable section
namespace FibonacciSample
open Finset FibonacciPrimary

def StrongUnit (p : ℕ) (x : O) : Prop := ∀ t : ℕ, IsUnit (reduce p t x)

def StrongExponent (p e a : ℕ) (x : O) : Prop :=
  ∃ u : O, x = ((p^e:ℕ):O)^a*u ∧ StrongUnit p u

theorem StrongExponent.weak {p e a : ℕ} {x : O} (h : StrongExponent p e a x) :
    HasRankExponent p e a x := by
  obtain ⟨u,hu,hs⟩ := h
  exact ⟨u,hu,hs e⟩

theorem StrongUnit.of_isUnit {p : ℕ} {x : O} (h : IsUnit x) : StrongUnit p x := fun _ =>
  h.map _

theorem StrongUnit.mul {p : ℕ} {x y : O} (hx : StrongUnit p x) (hy : StrongUnit p y) :
    StrongUnit p (x*y) := fun t => by rw [map_mul]; exact (hx t).mul (hy t)

theorem StrongUnit.pow {p : ℕ} {x : O} (hx : StrongUnit p x) (i : ℕ) :
    StrongUnit p (x^i) := fun t => by rw [map_pow]; exact (hx t).pow i

theorem StrongExponent.of_unit {p e : ℕ} {x : O} (h : StrongUnit p x) :
    StrongExponent p e 0 x :=
  ⟨x, by rw [pow_zero,one_mul], h⟩

theorem StrongExponent.mul {p e a b : ℕ} {x y : O}
    (hx : StrongExponent p e a x) (hy : StrongExponent p e b y) :
    StrongExponent p e (a+b) (x*y) := by
  obtain ⟨u,rfl,hu⟩ := hx
  obtain ⟨v,rfl,hv⟩ := hy
  exact ⟨u*v,by rw [pow_add]; ring,hu.mul hv⟩

theorem StrongExponent.prod {ι : Type*} {p e : ℕ} (S : Finset ι) (a : ι → ℕ) (x : ι → O)
    (h : ∀ i ∈ S, StrongExponent p e (a i) (x i)) :
    StrongExponent p e (∑ i ∈ S,a i) (∏ i ∈ S,x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (StrongExponent.of_unit (e:=e) (StrongUnit.of_isUnit isUnit_one))
  | insert i S hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem StrongExponent.of_nat {p e a x : ℕ} (hp : p.Prime) (hx : 0 < x)
    (h : x.factorization p = e*a) : StrongExponent p e a (x:O) := by
  have hdiv : p^(e*a) ∣ x := (hp.pow_dvd_iff_le_factorization hx.ne').mpr h.ge
  obtain ⟨u,hu⟩ := hdiv
  have hu' : u ≠ 0 := by
    intro he
    rw [he,mul_zero] at hu
    exact hx.ne' hu
  have hun : ¬p ∣ u := by
    intro hp'
    have hz := hp.factorization_pos_of_dvd hu' hp'
    rw [hu,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hu', add_apply,
      hp.factorization_pow,Finsupp.single_eq_same] at h
    omega
  refine ⟨(u:O),?_,?_⟩
  · rw [hu, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, pow_mul]
  · intro t
    rw [map_natCast]
    exact unit_nat_mod (e:=t) hp hun

theorem StrongExponent.cancel {p e a b : ℕ} {x y z : O} (hp : p.Prime)
    (hx : StrongExponent p e a x) (hz : StrongExponent p e (a+b) z)
    (h : x*y=z) : StrongExponent p e b y := by
  let H : O := (p^e:ℕ)
  obtain ⟨u,rfl,hu⟩ := hx
  obtain ⟨v,rfl,hv⟩ := hz
  have he : u*y=H^b*v := by
    apply sub_eq_zero.mp
    apply rank_regular (e:=e) hp a
    rw [mul_sub]
    change H^a*(u*y)-H^a*(H^b*v)=0
    have hh : H^a*u*y = H^a*(H^b*v) := by
      simpa only [H,pow_add,mul_assoc] using h
    rw [← mul_assoc (H^a),hh,sub_self]
  have hD : (p^(e*b):O) ∣ y := by
    apply (reduce_zero_iff _).mp
    have hh := congrArg (reduce p (e*b)) he
    have hpow : H^b = (p^(e*b):O) := by
      unfold H
      rw [Nat.cast_pow,pow_mul]
    rw [hpow,map_mul,map_mul,← Nat.cast_pow,rank_power_zero,zero_mul] at hh
    exact (hu (e*b)).mul_right_eq_zero.mp hh
  obtain ⟨w,hw⟩ := hD
  have hpow : H^b = (p^(e*b):O) := by
    unfold H
    rw [Nat.cast_pow,pow_mul]
  rw [← hpow] at hw
  have hc : u*w=v := by
    apply sub_eq_zero.mp
    apply rank_regular (e:=e) hp b
    rw [mul_sub]
    calc
      _ = u*(H^b*w)-H^b*v := by ring
      _ = 0 := by rw [← hw,he,sub_self]
  refine ⟨w,hw,fun t => ?_⟩
  have hh := congrArg (reduce p t) hc
  rw [map_mul] at hh
  have hv' := hv t
  rw [← hh] at hv'
  exact isUnit_of_mul_isUnit_right hv'

end FibonacciSample
