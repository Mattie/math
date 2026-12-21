module

public import SamplePivotIdeal
public import SampleValuation

@[expose] public section

noncomputable section
namespace FibonacciSample
open Matrix

theorem local_one_forward {p e k : ℕ} (hp : p.Prime) {A B : O}
    (hA : HasRankExponent p e (k+1) A) (hB : HasRankExponent p e k B)
    (W : Matrix (Fin 2) (Fin 2) O) (hdet : HasRankExponent p e 2 W.det)
    (x z u : Fin 2 → O) (h : B • W.mulVec x = A • z)
    (hi : entryIdeal (W.map (reduce p e)) = ⊤)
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
  have hz := kernel_of_double_crossing (reduce p e) W x z H b a c hreg (rank_power_zero p e) hx hc ha
  have hi' : entryIdeal (W.map (reduce p e)).adjugate = ⊤ := (entryIdeal_adjugate _).trans hi
  have hrow : (reduce p e ∘ u) ᵥ* (W.map (reduce p e)).adjugate.adjugate = 0 := by
    simpa [Matrix.adjugate_adjugate'] using hu
  have hh := row_annihilates_image _ hi' hz hrow
  rw [Nat.cast_pow]
  apply (reduce_zero_iff _).mp
  simpa [dotProduct] using hh

theorem local_one_reverse {p e k : ℕ} (hp : p.Prime) {A B : O}
    (hA : HasRankExponent p e (k+1) A) (hB : HasRankExponent p e k B)
    (W : Matrix (Fin 2) (Fin 2) O) (x z u : Fin 2 → O)
    (h : B • W.mulVec x = A • z)
    (hi : entryIdeal (W.map (reduce p e)) = ⊤)
    (hu : (reduce p e ∘ u) ᵥ* (W.map (reduce p e)).adjugate = 0) :
    ((p^e:ℕ):O) ∣ u ⬝ᵥ x := by
  obtain ⟨a,rfl,_⟩ := hA
  obtain ⟨b,rfl,hb⟩ := hB
  let H : O := (p^e:ℕ)
  have h' : (H^k*b) • W.mulVec x = (H^k*(H*a)) • z := by
    simpa only [H,pow_succ,mul_assoc] using h
  have hx := cancel_power_on_path W x z (H^k) b (H*a) (rank_regular hp k) h'
  have hf : reduce p e H = 0 := rank_power_zero p e
  have hz : (W.map (reduce p e)).mulVec (reduce p e ∘ x) = 0 := by
    funext i
    apply hb.mul_right_eq_zero.mp
    have h' := congrArg (reduce p e) (congrFun hx i)
    simpa [Matrix.mulVec,dotProduct,hf] using h'
  have hh := row_annihilates_image _ hi hz hu
  rw [Nat.cast_pow]
  apply (reduce_zero_iff _).mp
  simpa [dotProduct] using hh

end FibonacciSample
