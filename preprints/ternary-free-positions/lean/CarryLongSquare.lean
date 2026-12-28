module

public import CarryEarly

@[expose] public section

/-! Below a gap longer than the chain, the free lower digits of the square
block are retained as a separate clean word. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap.Carry
open Erdos406Runs.Witness

private lemma divisible_of_ones {J : ℕ} {Z : ℤ}
    (hZ : CleanTo J Z) (h : CleanTo J (Z+aa J)) : (3:ℤ)^J ∣ Z := by
  have hhalf := Word.half hZ
  have hz := Int.emod_nonneg Z (pos3i J).ne'
  have ha := two J
  have hp := pos3i J
  have ha0 : 0 ≤ aa J := by omega
  have ha1 : aa J < (3:ℤ)^J := by omega
  have hsum0 : 0 ≤ Z%(3:ℤ)^J+aa J := by omega
  have hsum1 : Z%(3:ℤ)^J+aa J < (3:ℤ)^J := by omega
  have eq : (Z+aa J)%(3:ℤ)^J = Z%(3:ℤ)^J+aa J := by
    rw [Int.add_emod,Int.emod_eq_of_lt ha0 ha1,Int.emod_eq_of_lt hsum0 hsum1]
  have hh := Word.half h
  rw [eq] at hh
  exact Int.dvd_of_emod_eq_zero (by omega)

theorem long_square_prefix {d J n : ℕ} {x Z u : ℤ}
    (hJ : J ≤ d) (hn : d+J ≤ n)
    (hx : x = 1+3^d*u) (hu : u%3 = 1)
    (sq : ∀ j ≤ J, CleanTo n (Z+aa j*x^2)) :
    ∃ C D : ℤ, 0 ≤ C ∧ 2*C+3^J ≤ 3^d ∧ (3:ℤ)^J ∣ C ∧
      Z = C+(x-1)+3^(d+J)*D := by
  have hz : CleanTo n Z := by simpa [show aa 0 = 0 by rfl] using sq 0 (Nat.zero_le J)
  have hJclean := shorten (sq J le_rfl) (by omega : J ≤ n)
  have eqJ : Z+aa J*x^2 = Z+aa J+3^d*(aa J*(2*u+3^d*u^2)) := by rw [hx]; ring
  rw [eqJ] at hJclean
  have hZdv : (3:ℤ)^J ∣ Z := divisible_of_ones (shorten hz (by omega)) <|
    clean_congr hJclean (Int.ModEq.of_dvd (pow_dvd_pow _ hJ) (Int.add_mul_emod_self_left ..))
  let C := Z%(3:ℤ)^d
  let W := Z/(3:ℤ)^d
  have hZW : Z = C+3^d*W := (Int.emod_add_mul_ediv ..).symm
  have hC : Word d C := shorten hz (by omega)
  have hCd : (3:ℤ)^J ∣ C := by
    have hv := (pow_dvd_pow (3:ℤ) hJ).trans (dvd_mul_right (3^d) W)
    convert dvd_sub hZdv hv using 1
    linarith only [hZW]
  have hCgap : 2*C+(3:ℤ)^J ≤ 3^d := by
    have hv : (3:ℤ)^J ∣ 3^d-2*C :=
      dvd_sub (pow_dvd_pow _ hJ) (dvd_mul_of_dvd_right hCd 2)
    obtain ⟨k,hk⟩ := hv
    have hp := pos3i J
    have hs := hC.half
    have hk₀ : 1 ≤ k := by
      by_contra! h
      have hm := mul_nonpos_of_nonneg_of_nonpos hp.le (show k ≤ 0 by omega)
      linarith only [hm,hk,hs]
    have hm := mul_le_mul_of_nonneg_left hk₀ hp.le
    linarith only [hm,hk]
  have qclean (j : ℕ) (hj : j ≤ J) : CleanTo J (W+((3:ℤ)^j-1)*u) := by
    have he : Z+aa j*x^2 = (C+aa j)+3^d*(W+((3:ℤ)^j-1)*u)+3^(2*d)*(aa j*u^2) := by
      rw [hZW,hx,two_mul d,pow_add,← two j]
      ring
    have hc := shorten (sq j hj) hn
    rw [he] at hc
    have hm : (C+aa j)+3^d*(W+((3:ℤ)^j-1)*u)+3^(2*d)*(aa j*u^2) ≡
        (C+aa j)+3^d*(W+((3:ℤ)^j-1)*u) [ZMOD (3:ℤ)^(d+J)] :=
      Int.ModEq.of_dvd (pow_dvd_pow _ (by omega)) (Int.add_mul_emod_self_left ..)
    have hcut := cut (i := d) (l := J) (clean_congr hc hm) le_rfl
    have hjpow := pow_le_pow_right₀ (by decide : (1:ℤ)≤3) hj
    have htwo := two j
    have hp := pos3i j
    have hc₀ := hC.nonneg
    have hlo : 0 ≤ C+aa j := by omega
    have hhi : C+aa j < (3:ℤ)^d := by omega
    rwa [Int.add_mul_ediv_left _ _ (pos3i d).ne',Int.ediv_eq_zero_of_lt hlo hhi,zero_add] at hcut
  have hbase : CleanTo J (W-u) := by
    have h := qclean J le_rfl
    rw [show W+((3:ℤ)^J-1)*u = W-u+3^J*u by ring] at h
    exact clean_congr h (Int.add_mul_emod_self_left ..)
  have eqmod : (0:ℤ) ≡ W-u [ZMOD (3:ℤ)^J] := by
    apply eq_of_bits
    intro i hi
    have hs := qclean i hi.le
    rw [show W+((3:ℤ)^i-1)*u = W-u+3^i*u by ring] at hs
    have hbit := hs.bit_le i hi
    have hb := hbase.bit_le i hi
    have hz₀ : 0 ≤ bit (W-u) i := Int.emod_nonneg _ (by decide)
    have hsum : bit (W-u+3^i*u) i = (bit (W-u) i+1)%3 := by
      simp only [bit,Int.add_mul_ediv_left _ _ (pos3i i).ne']
      rw [Int.add_emod,hu]
    rw [hsum] at hbit
    have he : bit (W-u) i = 0 := by omega
    simpa [bit] using he.symm
  obtain ⟨D,hD⟩ := eqmod.dvd
  refine ⟨C,D,hC.nonneg,hCgap,hCd,?_⟩
  rw [hZW,hx,pow_add]
  linear_combination (3:ℤ)^d * hD

end Erdos406Runs.Intervals.Long.Gap.Carry
