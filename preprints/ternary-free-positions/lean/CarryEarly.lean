module

public import CarrySelect

@[expose] public section

/-! Early zeros survive an interval of possible first outgoing carries. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap.Carry
open Erdos406Runs.Witness Paired Paired.Balanced
open Erdos406Runs.FirstZeroLow (B)

def base (Q : ℤ) (j : ℕ) : ℤ := (B j : ℤ)+aa j*Q

private def cubicTerm (Q : ℤ) (j : ℕ) (x Z : ℤ) : ℤ :=
  6*aa j*x*Z+(B j : ℤ)*x^3+aa j*Q

lemma base_bound {d j : ℕ} {Q : ℤ} (lo : 0 ≤ Q) (hi : Q < 2*3^d) (hj : j ≤ d) :
    0 ≤ base Q j ∧ 2*base Q j < (3:ℤ)^(d+j+1) := by
  have aw : Word j (aa j) := ones_word (two j)
  have bw := GapExample.word_B j
  refine ⟨add_nonneg bw.nonneg (mul_nonneg aw.nonneg lo),?_⟩
  have hB := bw.half.trans_le (pow_le_pow_right₀ (by decide : (1:ℤ)≤3) (by omega : 2*j ≤ d+j))
  have hA := mul_le_mul_of_nonneg_right aw.half.le lo
  have hQ := mul_lt_mul_of_pos_left hi (pos3i j)
  rw [base,pow_succ (3:ℤ) (d+j),pow_add (3:ℤ) d j]
  rw [pow_add] at hB
  linarith only [hA,hB,hQ]

variable {Q : ℤ}

private lemma add_high_mod (s v : ℤ) {n k : ℕ} (hk : n ≤ k) :
    s+3^k*v ≡ s [ZMOD (3 : ℤ)^n] := by
  apply Int.ModEq.of_dvd (n := (3 : ℤ)^k) (pow_dvd_pow _ hk)
  exact Int.add_mul_emod_self_left ..

private lemma early_digit_eq {d t j : ℕ} {x Z u D : ℤ}
    (hd : 1 ≤ d) (ht : t < 2*d+1) (hx : x = 1+3^d*u)
    (hZ : Z = (x-1)+3^(2*d)*D) :
    sdigit (cubicTerm Q j x Z) t = sdigit (base Q j+3^(d+j+1)*aa j*u) t := by
  have h := cubic_expansion_mod (j := j) (n := t+1) (by omega : t+1 ≤ 3*d) hx hZ
  have he := add_high_mod ((B j : ℤ)+3^(d+j+1)*aa j*u) (aa j*(3^j*u^2+2*D))
    (by omega : t+1 ≤ 2*d+1)
  rw [mul_assoc ((3 : ℤ)^(2*d+1)) (aa j) (3^j*u^2+2*D)] at h
  have eq := (h.trans he).add_right (aa j*Q)
  rw [add_right_comm ((B j:ℤ))] at eq
  exact sdigit_equiv eq (by omega)

private lemma aa_unit {j : ℕ} (hj : 0 < j) :
    aa j ≡ 1 [ZMOD (3 : ℤ)] := by
  have h := two j
  rw [show (3 : ℤ)^j = 3*3^(j-1) by rw [← pow_succ', Nat.sub_add_cancel hj]] at h
  change aa j%3 = 1%3
  omega

/-- The balanced tail is division after adding the word of all ones. Compare
the same identity in the long-chain integer test. -/
private lemma balanced_tail_div (z : ℤ) (n : ℕ) : tail z n = (z+aa n)/3^n := by
  induction n with
  | zero => simp [tail, show aa 0 = 0 by rfl]
  | succ n ih =>
    rw [tail_succ, ih, next, nextA, pow_succ]
    have hadd := Int.add_mul_ediv_left (z+aa n) 1 (pos3i n).ne'
    rw [mul_one, add_assoc] at hadd
    rw [← hadd, Int.ediv_ediv_of_nonneg (pos3i n).le]

private lemma digit_above_small {s v : ℤ} {t : ℕ} (h0 : 0 ≤ s) (h2 : 2*s < (3 : ℤ)^t) :
    sdigit (s+3^t*v) t = low v := by
  rw [sdigit, balanced_tail_div, show s+3^t*v+aa t = s+aa t+3^t*v by ring,
    Int.add_mul_ediv_left _ _ (pos3i t).ne']
  have ha := two t
  have hp := pos3i t
  rw [Int.ediv_eq_zero_of_lt (by omega : 0 ≤ s+aa t) (by omega : s+aa t < (3 : ℤ)^t), zero_add]

private lemma low_mod {v s : ℤ} (h : v ≡ s [ZMOD (3 : ℤ)]) : low v = low s := by
  unfold low
  have he : (v+1)%3 = (s+1)%3 := h.add_right 1
  rw [he]

private lemma opposite_early_digits {d r : ℕ} {x Z u D : ℤ}
    (lo : 0 ≤ Q) (hi : Q < 2*3^d)
    (hr : 0 < r) (hdr : 2*r+2 ≤ d) (hx : x = 1+3^d*u)
    (hZ : Z = (x-1)+3^(2*d)*D) (hu : u%3 = 1)
    (hprefix : u ≡ 1+3^r [ZMOD (3 : ℤ)^(r+1)]) :
    sdigit (cubicTerm Q (r+1) x Z) (d+2*r+2) = -1 ∧
      sdigit (cubicTerm Q (2*r+1) x Z) (d+2*r+2) = 1 := by
  let t := d+2*r+2
  let s := d+r+2
  have ht : t < 2*d+1 := by dsimp [t]; omega
  have hd : 1 ≤ d := by omega
  change sdigit (cubicTerm Q (r+1) x Z) t = -1 ∧ sdigit (cubicTerm Q (2*r+1) x Z) t = 1
  constructor
  · rw [early_digit_eq hd ht hx hZ, show d+(r+1)+1 = s by dsimp [s]; omega]
    have hm : base Q (r+1)+3^s*aa (r+1)*u ≡
        base Q (r+1)+3^s*aa (r+1)*(1+3^r) [ZMOD (3 : ℤ)^(t+1)] := by
      rw [show t+1 = s+(r+1) by dsimp [t,s]; omega, pow_add, mul_assoc, mul_assoc]
      exact ((hprefix.mul_left (aa (r+1))).mul_left').add_left _
    rw [sdigit_equiv hm (by omega : t < t+1)]
    have e : base Q (r+1)+3^s*aa (r+1)*(1+3^r) =
        (base Q (r+1)+3^s*aa r)+3^t*(1+aa (r+1)) := by
      rw [show t = s+r by dsimp [t,s]; omega, pow_add, nextA]
      ring
    rw [e, digit_above_small]
    · rw [low_mod ((aa_unit (by omega : 0 < r+1)).add_left 1)]
      decide
    · exact add_nonneg (base_bound lo hi (by omega : r+1 ≤ d)).1 (mul_nonneg (pos3i s).le (by have := two r; have := pos3i r; omega))
    · have hB : 2*base Q (r+1) < 3^s := (base_bound lo hi (by omega : r+1 ≤ d)).2
      have ht' : (3 : ℤ)^t = 3^s * 3^r := by rw [show t = s+r by dsimp [t,s]; omega, pow_add]
      rw [ht', ← two r]
      nlinarith only [hB]
  · rw [early_digit_eq hd ht hx hZ, show d+(2*r+1)+1 = t by dsimp [t]; omega, mul_assoc]
    rw [digit_above_small (base_bound lo hi (by omega : 2*r+1 ≤ d)).1]
    · rw [low_mod ((aa_unit (by omega : 0 < 2*r+1)).mul (show u ≡ 1 [ZMOD (3 : ℤ)] from hu))]
      decide
    · exact (base_bound lo hi (by omega : 2*r+1 ≤ d)).2

private lemma extend_prefix {u : ℤ} {r : ℕ} (hr : 0 < r)
    (h : u ≡ 1 [ZMOD (3 : ℤ)^r]) :
    u ≡ 1+3^r*bit u r [ZMOD (3 : ℤ)^(r+1)] := by
  obtain ⟨v,hv⟩ := h.symm.dvd
  have eq : u = 1+3^r*v := by omega
  have hp : 1 < (3 : ℤ)^r := pow_lt_pow_right₀ (a := (3 : ℤ)) (by decide) (by omega : 0 < r)
  have hb : bit u r = v%3 := by
    rw [eq, bit, Int.add_mul_ediv_left _ _ (pos3i r).ne',
      Int.ediv_eq_zero_of_lt (by decide) hp, zero_add]
  have hm : v ≡ bit u r [ZMOD (3 : ℤ)] := by rw [hb]; exact (Int.emod_emod ..).symm
  calc
    u ≡ 1+3^r*v [ZMOD (3 : ℤ)^(r+1)] := by rw [eq]
    _ ≡ _ [ZMOD (3 : ℤ)^(r+1)] := by rw [pow_succ]; exact hm.mul_left'.add_left _

/-- Every position from one through `r` vanishes when `2*r+2 ≤ d`. -/
theorem early_forces_prefix {d r : ℕ} {x Z u D z : ℤ}
    (lo : 0 ≤ Q) (hi : Q < 2*3^d)
    (hr : 2*r+2 ≤ d) (hx : x = 1+3^d*u) (hu : u%3 = 1)
    (hZ : Z = (x-1)+3^(2*d)*D) (cx : CleanTo (2*d+4) x)
    (rows : ∀ j ≤ d, CleanTo (2*d+4) (row Q j x Z z)) :
    u ≡ 1 [ZMOD (3 : ℤ)^(r+1)] := by
  have cu : CleanTo (d+4) u := by
    have h := cut (i := d) (l := d+4) cx (by omega)
    have hp : 1 < (3 : ℤ)^d := pow_lt_pow_right₀ (a := (3 : ℤ)) (by decide) (by omega : 0 < d)
    rwa [hx, Int.add_mul_ediv_left _ _ (pos3i d).ne',
      Int.ediv_eq_zero_of_lt (by decide) hp, zero_add] at h
  have cz : CleanTo (2*d+4) z := by
    simpa only [row,upperRow, show aa 0 = 0 by rfl, show (B 0 : ℤ) = 0 by rfl,
      mul_zero, zero_mul, add_zero] using rows 0 (Nat.zero_le d)
  induction r with
  | zero => rw [Nat.zero_add, pow_one]; exact hu
  | succ r ih =>
    let k := r+1
    have hzero : u ≡ 1 [ZMOD (3 : ℤ)^k] := ih (by omega)
    have hstep := extend_prefix (by dsimp [k]; omega : 0 < k) hzero
    have hbit := cu.bit_le k (by dsimp [k]; omega)
    have hnonneg : 0 ≤ bit u k := Int.emod_nonneg _ (by decide)
    have hb0 : bit u k = 0 := by
      by_contra hb
      have hb1 : bit u k = 1 := by omega
      rw [hb1, mul_one] at hstep
      obtain ⟨hneg,hpos⟩ := opposite_early_digits lo hi
        (by dsimp [k]; omega : 0 < k) (by dsimp [k]; omega : 2*k+2 ≤ d) hx hZ hu hstep
      let t := d+2*k+2
      have cneg := rows (k+1) (by dsimp [k]; omega)
      have cpos := rows (2*k+1) (by dsimp [k]; omega)
      have digit (j : ℕ) (cj : CleanTo (2*d+4) (row Q j x Z z)) :
          sdigit (cubicTerm Q j x Z) t = bit (row Q j x Z z) t - bit z t := by
        have h := sdigit_sub ((tidy_clean ..).mpr cz) ((tidy_clean ..).mpr cj)
          (by dsimp [t,k]; omega : t < 2*d+4)
        rw [show row Q j x Z z-z = cubicTerm Q j x Z by unfold row upperRow cubicTerm; ring] at h
        exact h
      rw [digit _ cneg] at hneg
      rw [digit _ cpos] at hpos
      have hp := cpos.bit_le t (by dsimp [t,k]; omega)
      have hn : 0 ≤ bit (row Q (k+1) x Z z) t := Int.emod_nonneg _ (by decide)
      omega
    simpa only [hb0, mul_zero, add_zero] using hstep

end Erdos406Runs.Intervals.Long.Gap.Carry
