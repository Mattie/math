module

public import MarkData

@[expose] public section

/-! Words in the square block. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals
open Erdos406Runs.Witness Erdos406Runs.Restart Finset

open Erdos406Runs.FirstZeroLow
variable {J n G j : ℕ} {P z : ℤ} {u : ℕ → ℤ}

def alt (r : ℕ) := (aa r ^ 2 - 1) / 2

lemma alternating {r : ℕ} (hr : r%2=1) :
    2*alt r + 1 = aa r^2 ∧ Word (2*r) (alt r) := by
  obtain ⟨i,rfl⟩ : ∃ i, r=2*i+1 := ⟨r/2,by omega⟩
  let z := (Erdos406Runs.GrowWord.copies 3 i:ℤ)
  have e : 8*z+3 = 3^(2*i+1) := by
    rw [pow_succ']
    unfold z
    exact_mod_cast Erdos406Runs.GrowWord.eight 3 i
  have a := two (2*i+1)
  have h : aa (2*i+1) = 4*z+1 := by omega
  have eq : aa (2*i+1)^2 = 2*(z+3^(2*i+1)*z)+1 := by rw [h,←e]; ring
  have b : alt (2*i+1) = z+3^(2*i+1)*z := by unfold alt; omega
  have wz : Word (2*i) z := by
    refine ⟨by unfold z; positivity,?_,?_⟩
    · unfold z
      exact_mod_cast Erdos406Runs.GrowWord.copiesBound (d:=3) (by decide) i
    · intro k hk
      unfold bit z
      exact_mod_cast Erdos406Runs.GrowWord.copiesClean (d:=3) (by decide) (by decide) i k hk
  rw [b]
  exact ⟨eq.symm,((wz.pad (show 2*i ≤ 2*i+1 by omega)).join wz).pad (by omega)⟩

lemma alternatingSquare {r : ℕ} (hr : r%2=1) (j : ℕ) :
    Word (j+2*r) (alt r+aa j*aa r^2) := by
  obtain ⟨e,h⟩ := alternating hr
  rw [show alt r+aa j*aa r^2=aa j+3^j*alt r by rw [← e,←two]; ring]
  exact (word3 j).join h

lemma shortRun (hj : j ≤ J) : Word J (aa J-aa j) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hj
  have e := two (j+t)
  rw [pow_add,←two,←two] at e
  rw [show aa (j+t)-aa j = 3^j*aa t by rw [←two]; linarith only [e]]
  exact (word3 t).shift j

namespace Layout
variable (d : Layout J n G P)

def b := marks d.S 3
def x := d.b + 3^shift G * aa (run G)
def insertWord (G : ℕ) (u : ℕ → ℤ) := ∑ i ∈ ports G, u i * 3^i
def lowSq (u : ℕ → ℤ) := off d.S 3 + insertWord G u
def sq (u : ℕ → ℤ) :=
  d.lowSq u + 3^shift G*(aa J*d.b + 3^shift G * alt (run G))

lemma times (hz : Word (span J n) z) {l : ℕ} (room : 100*G+span J n ≤ l) :
    Word l (z*d.b) := by
  have h := wordSum (n:=l) (f:=fun _ => z) d.apart
    (fun i hi => show i+span J n ≤ l by have := d.maximum i hi; omega)
    (fun _ _ => hz)
  simpa only [b,marks,mul_sum,id_eq] using h

lemma bFit : Word (shift G) d.b := by
  have h : 0 < span J n := by unfold span; omega
  simpa using d.times (Word.one h) (l:=shift G) (by have := d.room; unfold shift; omega)

lemma first : First (layer G) d.x := by
  have r := d.room
  have p := d.pos
  have ww := d.bFit.join (word3 (run G))
  have unit : d.b % 3 = 1 := by
    have y : (∑ i ∈ d.S.erase 0, (3:ℤ)^i) ≡ 0 [ZMOD (3:ℤ)^1] := by
      simpa only [one_mul,id_eq] using sum_high (s:=d.S.erase 0) (k:=id) (n:=1)
        (fun i hi => Nat.pos_of_ne_zero (mem_erase.mp hi).1) (fun _ => 1)
    rw [pow_one] at y
    rw [b,marks,←sum_erase_add _ _ d.zero,pow_zero,Int.add_emod,y]
    decide
  have div : (3:ℤ) ∣ 3^shift G := pow_dvd_pow _ (show 1 ≤ shift G by unfold shift; omega)
  refine ⟨by unfold layer shift run; omega,ww.pad (by unfold layer shift run; omega),?_,
    shift G + 300*G,by unfold layer run; omega,?_,?_⟩
  · rw [x,Int.add_emod,unit,Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left div _)]
    decide
  · have e := two (run G)
    unfold run at e
    rw [pow_succ] at e
    have l : 3^(300*G) ≤ aa (run G) := by
      have := pos3i (300*G)
      unfold run
      omega
    rw [pow_add]
    exact le_trans (mul_le_mul_of_nonneg_left l (pos3i _).le)
      (le_add_of_nonneg_left d.bFit.nonneg)
  · rw [add_assoc]
    exact ww.lt

def sqCoeff (j : ℕ) (p : Pair) :=
  (if p.1 = p.2 then (0:ℤ) else 1) + aa j * pairMult p

lemma pairWord (hj : j ≤ J) (p : Pair) : Word (span J n) (sqCoeff j p) := by
  by_cases h : p.1 = p.2
  · simpa [sqCoeff,pairMult,h] using (word3 j).pad (show j ≤ span J n by unfold span; omega)
  · have e : sqCoeff j p = (3:ℤ)^j := by
      simp only [sqCoeff,pairMult,ite_eq_right h]
      rw [←two]
      ring
    rw [e]
    exact (power3 j).pad (by unfold span; omega)

lemma lowSquare (hj : j ≤ J) (ok : ∀ i ∈ ports G, Word n (u i)) :
    Word (shift G) (d.lowSq u + aa j*d.b^2) := by
  have h := wordSum₂ (f:=sqCoeff j) (g:=u) (n:=shift G)
    d.pairs d.portsApart d.portPairs (by
      intro p hp
      obtain ⟨a,b,_⟩ := inPair hp
      have := d.maximum _ a
      have := d.maximum _ b
      have := d.room
      unfold shift pairIndex
      omega) (by
      intro i hi
      have := inPort hi
      have := d.room
      simp only [shift,id_eq]
      omega) (fun p _ => pairWord hj p)
      (fun i hi => (ok i hi).pad (by unfold span; omega))
  simp only [sqCoeff,add_mul,sum_add_distrib,mul_assoc,←mul_sum,id_eq] at h
  unfold lowSq b off insertWord
  rw [marksSq,add_right_comm]
  exact h

lemma square (hj : j ≤ J) (ok : ∀ i ∈ ports G, Word n (u i)) :
    Word (layer G-1) (d.sq u + aa j*d.x^2) := by
  have r := d.size
  have p := d.pos
  have m : Word (shift G) ((aa J-aa j)*d.b + 3^run G*(aa j*d.b)) := by
    have l := d.times ((shortRun hj).pad (by unfold span; omega)) (l:=run G)
      (by unfold span run; omega)
    have h := d.times ((word3 j).pad (by unfold span; omega)) (l:=run G)
      (by unfold span run; omega)
    exact (l.join h).pad (by unfold shift run; omega)
  have high := alternatingSquare (r:=run G) (by unfold run; omega) j
  have result := (d.lowSquare hj ok).join (m.join high)
  have eq : d.sq u + aa j*d.x^2 = d.lowSq u + aa j*d.b^2 +
      3^shift G*((aa J-aa j)*d.b + 3^run G*(aa j*d.b) +
      3^shift G*(alt (run G)+aa j*aa (run G)^2)) := by
    unfold sq x
    rw [←two (run G)]
    ring
  rw [eq]
  exact result.pad (by unfold layer shift run; omega)
end Layout

end Erdos406Runs.Intervals
