module

public import SampleSplitLocal
public import SampleSplitWindow

@[expose] public section

noncomputable section
namespace FibonacciSample
open Finset FibonacciMass MeasureScout.Clearing

def splitDepth (l m d : ℕ) :=
  if l % 2 = 0 then (6*m-splitK6 l*d)/12+2 else (8*m-splitK8 l*d)/16+2

structure SplitPath (l m d : ℕ) where
  start : ℕ
  even_start : Even start
  finish : start+2*splitDepth l m d = m
  P : (∑ k ∈ range (splitDepth l m d), Pcount d (start+2*k)) = 2
  C : (∑ k ∈ range (splitDepth l m d), Ccount d (start+2*k)) = 0
  G : (∑ k ∈ range (splitDepth l m d), gHit d (start+2*k)) = 0
  unpaid : ¬paid start d
  paid_finish : paid m d
  start_extra : ¬d ∣ 8*start+1
  finish_extra : ¬d ∣ 8*m+1

private theorem div_layer {l d x v u : ℕ} (hd : 0 < d)
    (hlo : v*(l*d)+u*d ≤ x) (hhi : x < v*(l*d)+(u+1)*d) :
    x/d = v*l+u := by
  apply le_antisymm
  · have hh : x/d < v*l+u+1 := (Nat.div_lt_iff_lt_mul hd).mpr (by
      calc x < v*(l*d)+(u+1)*d := hhi
           _ = (v*l+u+1)*d := by ring)
    omega
  · apply (Nat.le_div_iff_mul_le hd).mpr
    calc (v*l+u)*d = v*(l*d)+u*d := by ring
         _ ≤ x := hlo

private theorem not_dvd_layer {l d x v u : ℕ} (hd : 0 < d)
    (hlo : v*(l*d)+u*d < x) (hhi : x < v*(l*d)+(u+1)*d) : ¬d ∣ x := by
  have hh := div_layer hd hlo.le hhi
  intro hz
  have h := Nat.mul_div_cancel' hz
  rw [hh] at h
  have he : d*(v*l+u) = v*(l*d)+u*d := by ring
  rw [he] at h
  omega

private theorem split_path_of_bounds {l m d x t : ℕ} (hm : Even m) (hd : 0 < d)
    (hx : x+2*splitDepth l m d = m)
    (hx6l : 6*(l*d)+(2*t+1)*d ≤ 6*x) (hx6u : 6*x < 6*(l*d)+(2*t+2)*d)
    (hm6l : 6*(l*d)+(2*t+2)*d ≤ 6*m) (hm6u : 6*m < 6*(l*d)+(2*t+3)*d)
    (hx7l : 7*(l*d)+(2*t+2)*d ≤ 7*x) (hm7u : 7*m < 7*(l*d)+(2*t+3)*d)
    (hx8l : 8*(l*d)+(2*t+2)*d < 8*x) (hx8u : 8*x+1 < 8*(l*d)+(2*t+3)*d)
    (hm8l : 8*(l*d)+(2*t+3)*d < 8*m) (hm8u : 8*m+1 < 8*(l*d)+(2*t+4)*d)
    (hx2l : 2*(l*d)+t*d < 2*x) (hm2u : 2*m < 2*(l*d)+(t+1)*d) :
    Nonempty (SplitPath l m d) := by
  have hx6 := div_layer hd hx6l hx6u
  have hm6 := div_layer hd hm6l hm6u
  have hx7 : 7*x/d = 7*l+(2*t+2) :=
    div_layer hd hx7l ((show 7*x ≤ 7*m by omega).trans_lt hm7u)
  have hm7 : 7*m/d = 7*l+(2*t+2) :=
    div_layer (l:=l) (v:=7) (u:=2*t+2) hd (by omega) hm7u
  have hx8 : 8*x/d = 8*l+(2*t+2) :=
    div_layer hd hx8l.le ((Nat.le_succ (8*x)).trans_lt hx8u)
  have hm8 : 8*m/d = 8*l+(2*t+3) :=
    div_layer hd hm8l.le ((Nat.le_succ (8*m)).trans_lt hm8u)
  have hx8' : (8*x+1)/d = 8*l+(2*t+2) :=
    div_layer (l:=l) (v:=8) (u:=2*t+2) hd (by omega) hx8u
  have hm8' : (8*m+1)/d = 8*l+(2*t+3) :=
    div_layer (l:=l) (v:=8) (u:=2*t+3) hd (by omega) hm8u
  refine ⟨⟨x,?_,hx,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · apply Nat.even_iff.mpr
    have hh := Nat.even_iff.mp hm
    omega
  · rw [Pcount_path,hx,hx6,hm6,hx8',hm8']
    omega
  · rw [Ccount_path,hx,hx7,hm7,Nat.sub_self]
  · apply sum_eq_zero
    intro j hj
    have hj' := mem_range.mp hj
    let y := x+2*j
    change gHit d y = 0
    have hy₁ : x ≤ y := by unfold y; omega
    have hy₂ : y+2 ≤ m := by unfold y; omega
    have h1 : ¬d ∣ 2*y+1 := not_dvd_layer (l:=l) (v:=2) (u:=t) hd (by omega) (by omega)
    have h2 : ¬d ∣ 2*y+3 := not_dvd_layer (l:=l) (v:=2) (u:=t) hd (by omega) (by omega)
    have h3 : ¬d ∣ 2*(y+1) := not_dvd_layer (l:=l) (v:=2) (u:=t) hd (by omega) (by omega)
    have h4 : ¬d ∣ 2*(y+2) := not_dvd_layer (l:=l) (v:=2) (u:=t) hd (by omega) (by omega)
    simp [gHit,fibHit,lucHit,h1,h2,h3,h4]
  · simp [paid,hx6,hx7,hx8]
    omega
  · simp [paid,hm6,hm7,hm8]
    simp only [Nat.add_mul] at hm8l
    omega
  · exact not_dvd_layer (l:=l) (v:=8) (u:=2*t+2) hd (by omega) hx8u
  · exact not_dvd_layer (l:=l) (v:=8) (u:=2*t+3) hd (by omega) hm8u

set_option maxHeartbeats 1300000 in
theorem split_path {l m d : ℕ} (hm : Even m) (hd : 400 < d)
    (hV : splitK6 l*d < 6*m ∧ splitK8 l*d < 8*m) (hW : 7*m < splitK7 l*d) :
    Nonempty (SplitPath l m d) := by
  obtain ⟨h6,h8⟩ := hV
  let h := splitDepth l m d
  let x := m-2*h
  have hdp : 0 < d := by omega
  by_cases hl : l % 2 = 0
  · simp only [splitK6,splitK8,splitK7,ite_eq_left hl,Nat.add_mul,Nat.mul_assoc] at h6 h8 hW
    have he : h = (6*m-(6*(l*d)+2*d))/12+2 := by
      simp only [h,splitDepth,splitK6,ite_eq_left hl,Nat.add_mul,Nat.mul_assoc]
    have hx : x+2*h = m := by unfold x; omega
    apply split_path_of_bounds (t:=0) hm hdp hx <;> omega
  · simp only [splitK6,splitK8,splitK7,ite_eq_right hl,Nat.add_mul,Nat.mul_assoc] at h6 h8 hW
    have he : h = (8*m-(8*(l*d)+5*d))/16+2 := by
      simp only [h,splitDepth,splitK8,ite_eq_right hl,Nat.add_mul,Nat.mul_assoc]
    have hx : x+2*h = m := by unfold x; omega
    apply split_path_of_bounds (t:=1) hm hdp hx <;> omega

end FibonacciSample
