module

public import CarryEarly

@[expose] public section

/-! The four-column argument with a visible first outgoing carry.
Only a bound on the carry is used. The higher digits of the low block
need not vanish. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap.Carry
open Erdos406Runs.Witness
open Erdos406Runs.FirstZeroLow (B)

variable {d j : ℕ} {x Z z u D Q : ℤ}

lemma shifted_expansion (hd : 4 ≤ d) (hx : x=1+3^d*u) (hZ : Z=x-1+3^(2*d)*D)
    (h : CleanTo (2*d+4) (row Q j x Z z)) :
    CleanTo (2*d+4) (z+(base Q j+3^(d+j+1)*aa j*u)
      +3^(2*d)*(3*aa j*(3^j*u^2+2*D))) := by
  have hz : CleanTo (2*d+4) (upperRow j x Z (z+aa j*Q)) := by
    convert h using 1
    unfold row upperRow
    ring
  convert upper_expansion hd hx hZ hz using 1
  unfold base
  ring

lemma first_bound (hd : 8 ≤ d) (lo : 0 ≤ Q) (hi : Q < 2*3^d) :
    2*base Q 1 < (3:ℤ)^(d+2) := (base_bound lo hi (by omega : 1 ≤ d)).2

lemma second_bound (hd : 8 ≤ d) (lo : 0 ≤ Q) (hi : Q < 2*3^d) :
    2*base Q 2 < (3:ℤ)^(d+3) := (base_bound lo hi (by omega : 2 ≤ d)).2

lemma last_cubic (hd : 8 ≤ d) (lo : 0 ≤ Q) (hi : Q < 2*3^d) (hx : x=1+3^d*u) (hZ : Z=x-1+3^(2*d)*D)
    (hu : u%81=1) (hz : CleanTo (2*d) z)
    (h : CleanTo (2*d+4) (row Q (d-1) x Z z)) :
    CleanTo 4 (z/3^(2*d)+40+240*D) := by
  have a := shifted_expansion (by omega) hx hZ h
  rw [show d+(d-1)+1=2*d by omega,
    ←add_assoc z, mul_assoc ((3:ℤ)^(2*d)) (aa (d-1)) u,add_assoc (z+_),
    ←mul_add] at a
  have w := base_bound lo hi (by omega : d-1 ≤ d)
  rw [show d+(d-1)+1=2*d by omega] at w
  have t := top_no_carry hz w.1 w.2 a
  have hm : u ≡ 1 [ZMOD (3:ℤ)^4] := hu
  have ha := big_aa (by omega : 4 ≤ d-1)
  have he : (3:ℤ)^(d-1) ≡ 0 [ZMOD (3:ℤ)^4] :=
    Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ (by omega))
  have op := ((ha.mul hm).add ((ha.mul_left 3).mul
    ((he.mul_right (u^2)).add_right (2*D)))).add_left (z/3^(2*d))
  apply clean_congr t
  convert op using 1
  ring

lemma first_cubic (hd : 8 ≤ d) (lo : 0 ≤ Q) (hi : Q < 2*3^d) (hx : x=1+3^d*u) (hZ : Z=x-1+3^(2*d)*D)
    (hu : u%81=1) (hz : CleanTo (2*d) z) (hl : CleanTo (d-2) u)
    (h : CleanTo (2*d+4) (row Q 1 x Z z)) :
    CleanTo 4 (z/3^(2*d)+u/3^(d-2)+9+6*D) := by
  let W := u/3^(d-2)
  let L := u%3^(d-2)
  have a := shifted_expansion (by omega) hx hZ h
  have eq : u = L+3^(d-2)*W := (Int.emod_add_mul_ediv ..).symm
  have hp : (3:ℤ)^(d+2)*3^(d-2) = 3^(2*d) := by rw [←pow_add,show d+2+(d-2)=2*d by omega]
  have e : base Q 1+3^(d+1+1)*aa 1*u =
      base Q 1+3^(d+2)*L+3^(2*d)*W := by
    rw [show aa 1=1 by decide,mul_one,
      show d+1+1=d+2 by omega,eq,mul_add,←mul_assoc,hp,add_assoc]
  rw [e,←add_assoc z,add_assoc (z+_),←mul_add] at a
  have hL : 2*L+1 ≤ 3^(d-2) := Word.half hl
  have hm := mul_le_mul_of_nonneg_left hL (pos3i (d+2)).le
  rw [hp] at hm
  have ge := first_bound hd lo hi
  have h0 := (base_bound lo hi (by omega : 1 ≤ d)).1
  have hr : 2*(base Q 1+3^(d+2)*L) < (3:ℤ)^(2*d) := by linarith only [hm,ge]
  have hL0 : 0 ≤ L := Word.nonneg hl
  have t := top_no_carry hz (by positivity) hr a
  have h2 := (show u ≡ 1 [ZMOD (3:ℤ)^4] from hu).pow 2
  have step := (((h2.mul_left (3^1)).add_right (2*D)).mul_left (3*aa 1)).add_left W
  apply clean_congr t
  convert step.add_left (z/3^(2*d)) using 1
  rw [show aa 1=1 by decide]
  unfold W
  ring

lemma second_cubic (hd : 8 ≤ d) (lo : 0 ≤ Q) (hi : Q < 2*3^d) (hx : x=1+3^d*u) (hZ : Z=x-1+3^(2*d)*D)
    (hu : u%81=1) (hz : CleanTo (2*d) z) (hl : CleanTo (d-2) u)
    (h : CleanTo (2*d+4) (row Q 2 x Z z)) :
    ∃ r : ℤ, 0 ≤ r ∧ r ≤ 6 ∧
      CleanTo 4 (z/3^(2*d)+12*(u/3^(d-2))+108+24*D+r) := by
  let W := u/3^(d-2)
  let L := u%3^(d-2)
  have a := shifted_expansion (by omega) hx hZ h
  have eq : u = L+3^(d-2)*W := (Int.emod_add_mul_ediv ..).symm
  have hp : (3:ℤ)^(d+2)*3^(d-2) = 3^(2*d) := by rw [←pow_add,show d+2+(d-2)=2*d by omega]
  have e : base Q 2+3^(d+2+1)*aa 2*u =
      base Q 2+12*3^(d+2)*L+3^(2*d)*(12*W) := by
    rw [show aa 2=4 by decide,pow_succ,eq,←hp]
    ring
  rw [e,←add_assoc z,add_assoc (z+_),←mul_add] at a
  have top := top_of_expansion a
  let r := (z%3^(2*d)+(base Q 2+12*3^(d+2)*L))/3^(2*d)
  have hL : 2*L+1 ≤ 3^(d-2) := Word.half hl
  have hm := mul_le_mul_of_nonneg_left hL (pos3i (d+2)).le
  rw [hp] at hm
  have ge := second_bound hd lo hi
  rw [pow_succ (3:ℤ) (d+2)] at ge
  have h0 := (base_bound lo hi (by omega : 2 ≤ d)).1
  have hL0 : 0 ≤ L := Word.nonneg hl
  have hz0 : 0 ≤ z%3^(2*d) := Word.nonneg hz
  have r0 : 0 ≤ r := Int.ediv_nonneg (by positivity) (pos3i _).le
  have r6 : r ≤ 6 := by
    suffices r < 7 by omega
    apply (Int.ediv_lt_iff_lt_mul (pos3i _)).mpr
    linarith only [Word.half hz,hm,ge,pos3i (2*d),h0]
  refine ⟨r,r0,r6,?_⟩
  have h2 := (show u ≡ 1 [ZMOD (3:ℤ)^4] from hu).pow 2
  have step := (((h2.mul_left (3^2)).add_right (2*D)).mul_left (3*aa 2)).add_left (12*W)
  apply clean_congr top
  convert (step.add_left (z/3^(2*d))).add_right r using 1
  rw [show aa 2=4 by decide]
  unfold W r
  ring

theorem large_forces (hd : 8 ≤ d) (lo : 0 ≤ Q) (hi : Q < 2*3^d) (hx : x=1+3^d*u) (hu : u%3=1)
    (cx : CleanTo (2*d+4) x)
    (sq : ∀ j ≤ d, CleanTo (2*d+4) (Z+aa j*x^2))
    (rows : ∀ j ≤ d, CleanTo (2*d+4) (row Q j x Z z)) : False := by
  obtain ⟨D,hD⟩ := square_forces (by omega : 1 ≤ d) hx hu (shorten cx (by omega))
    (fun j hj => shorten (sq j hj) (by omega))
  have h81 : u%81=1 :=
    early_forces_prefix lo hi (by omega : 2*3+2≤d) hx hu hD cx rows
  have hmod : u ≡ 1 [ZMOD (3:ℤ)^4] := h81
  have lt : 1 < (3:ℤ)^d := one_lt_pow₀ (by decide) (by omega)
  have cu := cut (i:=d) (l:=d+4) cx (by omega)
  rw [hx,Int.add_mul_ediv_left _ _ (pos3i _).ne',Int.ediv_eq_zero_of_lt (by decide) lt,
    zero_add] at cu
  have cz : CleanTo (2*d+4) z := by
    simpa only [row,upperRow,show aa 0 = 0 by rfl,show B 0 = 0 by rfl,
      Int.natCast_zero,mul_zero,zero_mul,add_zero] using rows 0 (by omega)
  have cZ : CleanTo (2*d+4) Z := by
    simpa only [show aa 0 = 0 by rfl,zero_mul,add_zero] using sq 0 (by omega)
  have czt := shorten cz (by omega : 2*d ≤ 2*d+4)
  have cl := shorten cu (by omega : d-2 ≤ d+4)
  obtain ⟨r,hr,hr',h2⟩ := second_cubic hd lo hi hx hD h81 czt cl (rows 2 (by omega))
  refine terminal (W:=u/3^(d-2)) (D:=D) (V:=z/3^(2*d)) (r:=r)
    (cut cu (by omega)) ?_ ?_ ?_ ?_ (cut cz le_rfl)
    (last_cubic hd lo hi hx hD h81 czt (rows _ (by omega)))
    (first_cubic hd lo hi hx hD h81 czt cl (rows 1 (by omega))) h2 hr hr'
  · have e : x/3^(2*d) = u/3^d := by
      rw [hx,two_mul]
      rw [pow_add,←Int.ediv_ediv_of_nonneg (pos3i d).le,
        Int.add_mul_ediv_left _ _ (pos3i d).ne',Int.ediv_eq_zero_of_lt (by decide) lt,zero_add]
    have hz := delta_eq_quotient (by omega : 1 ≤ d) hx hD
    rw [e] at hz
    rw [show (9:ℤ)=3^2 by decide,Int.ediv_ediv_of_nonneg (pos3i _).le,←pow_add,
      Nat.sub_add_cancel (by omega : 2 ≤ d),hz,add_sub_cancel]
    exact cut cZ (by omega)
  · have t := square_top le_rfl hx hD (sq d le_rfl)
    rw [Nat.sub_self,pow_zero,Int.ediv_one] at t
    apply clean_congr t
    convert (hmod.add_right D).add ((big_aa (by omega : 4 ≤ d)).mul (hmod.pow 2)) using 1
    ring
  · have t := square_top (by omega) hx hD (sq 1 (by omega))
    rw [show aa 1=1 by decide,one_mul] at t
    rw [Int.ediv_ediv_of_nonneg (pos3i _).le,←pow_succ,show d-2+1=d-1 by omega]
    apply clean_congr t
    convert (hmod.pow 2).add_left (u/3^(d-1)+D) using 1
    ring
  · have t := square_top (by omega) hx hD (sq 2 (by omega))
    rw [show aa 2=4 by decide] at t
    apply clean_congr t
    convert ((hmod.pow 2).mul_left 4).add_left (u/3^(d-2)+D) using 1
    ring

end Erdos406Runs.Intervals.Long.Gap.Carry
