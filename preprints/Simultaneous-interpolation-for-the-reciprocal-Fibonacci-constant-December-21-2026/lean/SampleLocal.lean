module

public import SampleMultiplier
public import SampleTransfer

@[expose] public section

noncomputable section
namespace FibonacciSample
open Finset Matrix MeasureScout
abbrev O := FibFrame.Packed.O

/-- The residual value after removing H^a from a scalar is a unit modulo H. -/
def HasRankExponent (p e a : ℕ) (x : O) : Prop :=
  ∃ u : O, x = ((p^e:ℕ):O)^a*u ∧ IsUnit (reduce p e u)

theorem hasRank_mul {p e a b : ℕ} {x y : O}
    (hx : HasRankExponent p e a x) (hy : HasRankExponent p e b y) :
    HasRankExponent p e (a+b) (x*y) := by
  obtain ⟨u,rfl,hu⟩ := hx
  obtain ⟨v,rfl,hv⟩ := hy
  refine ⟨u*v,?_,?_⟩
  · rw [pow_add]
    ring
  · rw [map_mul]
    exact hu.mul hv

theorem hasRank_nat {p e a x : ℕ} (hp : p.Prime) (hx : 0 < x)
    (h : x.factorization p = e*a) : HasRankExponent p e a (x:O) := by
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
  · rw [map_natCast]
    exact unit_nat_mod (e:=e) hp hun

theorem rank_regular {p e : ℕ} (hp : p.Prime) (a : ℕ) (x : O) :
    (((p^e:ℕ):O)^a)*x=0 → x=0 := by
  intro h
  rw [← Nat.cast_pow] at h
  have hr := congrArg QuadraticAlgebra.re h
  have hi := congrArg QuadraticAlgebra.im h
  have hn : (((p^e)^a:ℕ):ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero a (pow_ne_zero e hp.ne_zero)
  rw [QuadraticAlgebra.re_mul,QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast] at hr
  rw [QuadraticAlgebra.im_mul,QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast] at hi
  simp only [QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero,zero_mul,mul_zero,add_zero] at hr hi
  apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero]
  · exact (mul_eq_zero.mp hr).resolve_left hn
  · exact (mul_eq_zero.mp hi).resolve_left hn

theorem rank_power_zero (p e : ℕ) :
    reduce p e ((p^e:ℕ):O) = 0 := by
  exact (reduce_zero_iff _).mpr (by simp)

theorem local_forward {p e k : ℕ} (hp : p.Prime) {A B : O}
    (hA : HasRankExponent p e k A) (hB : HasRankExponent p e k B)
    (W : Matrix (Fin 2) (Fin 2) O) (x z u : Fin 2 → O)
    (h : B • W.mulVec x = A • z)
    (hu : (reduce p e ∘ u) ᵥ* W.map (reduce p e) = 0) :
    ((p^e:ℕ):O) ∣ u ⬝ᵥ z := by
  obtain ⟨a,rfl,ha⟩ := hA
  obtain ⟨b,rfl,hb⟩ := hB
  have h' := cancel_power_on_path W x z (((p^e:ℕ):O)^k) b a (rank_regular hp k) h
  simpa only [Nat.cast_pow] using sample_divisibility_of_scaled_path W x z u b a h' ha hu

theorem local_reverse {p e k a : ℕ} (hp : p.Prime) {A B : O}
    (hA : HasRankExponent p e (k+a) A) (hB : HasRankExponent p e k B)
    (W : Matrix (Fin 2) (Fin 2) O) (hdet : HasRankExponent p e a W.det)
    (x z u : Fin 2 → O) (h : B • W.mulVec x = A • z)
    (hu : (reduce p e ∘ u) ᵥ* W.adjugate.map (reduce p e) = 0) :
    ((p^e:ℕ):O) ∣ u ⬝ᵥ x := by
  have he := congrArg (fun w => W.adjugate.mulVec w) h
  rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec,Matrix.one_mulVec,smul_smul,Matrix.mulVec_smul] at he
  exact local_forward hp (hasRank_mul hB hdet) hA W.adjugate z x u he.symm hu

theorem local_double_forward {p e k : ℕ} (hp : p.Prime) {A B : O}
    (hA : HasRankExponent p e (k+1) A) (hB : HasRankExponent p e k B)
    (W : Matrix (Fin 2) (Fin 2) O) (hdet : HasRankExponent p e 2 W.det)
    (x z u : Fin 2 → O) (h : B • W.mulVec x = A • z)
    (i j : Fin 2) (hpivot : IsUnit ((W.map (reduce p e)).adjugate i j))
    (hu : (reduce p e ∘ u) ᵥ* W.map (reduce p e) = 0) :
    ((p^e:ℕ):O) ∣ u ⬝ᵥ z := by
  obtain ⟨a,rfl,ha⟩ := hA
  obtain ⟨b,rfl,hb⟩ := hB
  obtain ⟨c,hc,_⟩ := hdet
  let H : O := (p^e:ℕ)
  have h' : (H^k*b) • W.mulVec x = (H^k*(H*a)) • z := by
    simpa only [H,pow_succ,mul_assoc] using h
  have hx := cancel_power_on_path W x z (H^k) b (H*a) (rank_regular hp k) h'
  have hreg : ∀ t : O, H*t=0 → t=0 := by simpa only [H,pow_one] using rank_regular (e:=e) hp 1
  have hf : reduce p e H = 0 := rank_power_zero p e
  have hh := vanishing_of_double_crossing (reduce p e) W x z H b a c hreg hf hx hc ha i j hpivot _ hu
  rw [Nat.cast_pow]
  apply (reduce_zero_iff _).mp
  simpa [dotProduct] using hh

end FibonacciSample
