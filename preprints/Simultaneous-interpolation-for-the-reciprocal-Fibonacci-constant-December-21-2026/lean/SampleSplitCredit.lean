module

public import SampleSplitFloors
public import SampleSplitProduct
public import SampleSplitWindow
public import SampleCredit

@[expose] public section

noncomputable section
namespace FibonacciSample
open Filter Topology Finset Matrix Polynomial FibFrame FibonacciMass FibonacciPrimary
open FibFrame.Gates
open FibonacciSpacing.Numeric

def splitSixRow (l : ℕ) : Row := ⟨⟨.sixOther,splitK6 l⟩,0⟩
def splitEightRow (l : ℕ) : Row := ⟨⟨.eightPos,splitK8 l⟩,0⟩

theorem split_rank_bounds {l n m d : ℕ} (hl : l ∈ splitLayers) {q : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hn : 0 < n) (hd : d ∈ splitRanks l n q)
    (ht : sample q = (m:ℝ)/(n:ℝ)) :
    (splitK6 l*d < 6*m ∧ splitK8 l*d < 8*m) ∧ 7*m < splitK7 l*d ∧
    (6*m:ℝ)-(splitK6 l*d:ℕ) ≤ 6*(i:ℝ)*n ∧
    (8*m:ℝ)-(splitK8 l*d:ℕ) ≤ 8*(a:ℝ)*n := by
  obtain ⟨hp,hv,hw⟩ := split_rank_ratio hl hq hq' hd
  have hd' : (0:ℝ) < d := by exact_mod_cast hp
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsample : sample q*(n:ℝ) = m := by rw [ht,div_mul_cancel₀ _ hn']
  rw [hsample] at hv hw
  have hv' := (lt_div_iff₀ hd').mp hv
  have hw' := (div_lt_iff₀ hd').mp hw
  have b₆ := (split_low_bounds l hq hq').2.1
  have b₈ := (split_low_bounds l hq hq').1
  have hc₆_pos : (0:ℝ) < splitCenter6 l := by
    by_cases h : l % 2 = 0 <;> norm_num [splitCenter6,h] <;> positivity
  have hc₈_pos : (0:ℝ) < splitCenter8 l := by
    by_cases h : l % 2 = 0 <;> norm_num [splitCenter8,h] <;> positivity
  have hL := (mem_innerRanks (split_endpoints hl hq hq').1 hd).1
  have hc₆ := mul_le_mul_of_nonneg_left b₆ (Nat.cast_nonneg (α:=ℝ) n)
  have hc₈ := mul_le_mul_of_nonneg_left b₈ (Nat.cast_nonneg (α:=ℝ) n)
  rw [← mul_div_assoc,mul_sub,mul_comm (n:ℝ) (sample q),hsample] at hc₆ hc₈
  have hc₆' := (div_lt_iff₀ hc₆_pos).mp (hc₆.trans_lt hL)
  have hc₈' := (div_lt_iff₀ hc₈_pos).mp (hc₈.trans_lt hL)
  have hb : (splitK6 l*d:ℕ) < (6*m:ℝ) ∧ (splitK8 l*d:ℕ) < (8*m:ℝ) ∧
      (7*m:ℝ) < (splitK7 l*d:ℕ) ∧
      (6*m:ℝ)-(splitK6 l*d:ℕ) ≤ 6*(i:ℝ)*n ∧
      (8*m:ℝ)-(splitK8 l*d:ℕ) ≤ 8*(a:ℝ)*n := by
    by_cases h : l % 2 = 0 <;>
      norm_num [splitK6,splitK8,splitK7,splitV,splitW,splitCenter6,splitCenter8,h]
        at hv' hw' hc₆' hc₈' ⊢ <;>
      refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith
  obtain ⟨h₆,h₈,h₇,hc₆,hc₈⟩ := hb
  exact ⟨⟨by exact_mod_cast h₆,by exact_mod_cast h₈⟩,by exact_mod_cast h₇,hc₆,hc₈⟩

set_option maxHeartbeats 1800000 in
theorem split_rank_sample_dvd {l n m d p B : ℕ}
    (hm : Even m) (hd : 400 < d) (hp : p ∈ newPrimes d) (hB : B < p) (hB5 : 5 ≤ B)
    (hmB : 14*m+1 ≤ B*d)
    (hV : splitK6 l*d < 6*m ∧ splitK8 l*d < 8*m) (hW : 7*m < splitK7 l*d)
    (h6 : (6*m:ℝ)-(splitK6 l*d:ℕ) ≤ 6*(i:ℝ)*n)
    (h8 : (8*m:ℝ)-(splitK8 l*d:ℕ) ≤ 8*(a:ℝ)*n)
    (A : O[X] × O[X]) (hA : ∀ b ∈ cells n, gateCondition A b) (u v : ℤ) :
    ((p^rankExponent p d:ℕ):O) ∣
      A.1.eval (pointO m)*(Z m hm.two_dvd u v).1 + A.2.eval (pointO m)*(Z m hm.two_dvd u v).2 := by
  let r₆ := splitSixRow l
  let r₈ := splitEightRow l
  let v₆ := rem r₆ m d
  let v₈ := rem r₈ m d
  have hpD : 0 < d := by omega
  have hmQ : 0 < remainder r₆ m d := by
    simp only [remainder,orientation,r₆,splitSixRow,Mode.positive,ite_true,Mode.slope,one_mul]
    change 0 < (6:ℤ)*m-((splitK6 l:ℤ)*d)
    exact sub_pos.mpr (by exact_mod_cast hV.1)
  have hmR : 0 < remainder r₈ m d := by
    simp only [remainder,orientation,r₈,splitEightRow,Mode.positive,ite_true,Mode.slope,one_mul]
    change 0 < (8:ℤ)*m-((splitK8 l:ℤ)*d)
    exact sub_pos.mpr (by exact_mod_cast hV.2)
  obtain ⟨hAllow₆,⟨I₆⟩⟩ := split_six_index (r:=r₆) (m:=m) (d:=d) rfl
    (by
      change splitK6 l % 4 = 2
      by_cases h : l % 2 = 0 <;> simp only [splitK6,h,ite_true,ite_false] <;> omega) hm hpD hmQ
  obtain ⟨hAllow₈,⟨I₈⟩⟩ := split_eight_index (r:=r₈) (m:=m) (d:=d) rfl
    (by
      apply Nat.odd_iff.mpr
      change splitK8 l % 2 = 1
      by_cases h : l % 2 = 0 <;> simp only [splitK8,h,ite_true,ite_false] <;> omega) hpD hmR
  have ht₆ : v₆ = 6*m-splitK6 l*d := by
    have hh := remainder_eq_of_pos (r:=r₆) rfl hmQ
    change 6*m = splitK6 l*d+v₆ at hh
    omega
  have ht₈ : v₈ = 8*m-splitK8 l*d := by
    have hh := remainder_eq_of_pos (r:=r₈) rfl hmR
    change 8*m = splitK8 l*d+v₈ at hh
    omega
  have hCell₆ : (.sixOther,v₆) ∈ cells n := by
    apply mem_cells_real.mpr
    refine ⟨hAllow₆,?_⟩
    change (v₆:ℝ) ≤ 6*(i:ℝ)*n
    rw [ht₆,Nat.cast_sub hV.1.le,Nat.cast_mul]
    exact h6
  have hCell₈ : (.eightPos,v₈) ∈ cells n := by
    apply mem_cells_real.mpr
    refine ⟨hAllow₈,?_⟩
    change (v₈:ℝ) ≤ 8*(a:ℝ)*n
    rw [ht₈,Nat.cast_sub hV.2.le,Nat.cast_mul]
    exact h8
  let e := rankExponent p d
  have hp' := new_exponent hpD hp
  have he : 0 < e := hp'.1.factorization_pos_of_dvd (Nat.fib_pos.mpr hpD).ne' hp'.2.1
  have h2 : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have h5 : ¬p ∣ 5 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega
  have hRoot₆ := split_gate_zero hm hpD hmQ hAllow₆ I₆ (fun _ h => by
    change 3 ∣ splitK6 l at h
    by_cases h' : l % 2 = 0 <;>
      simp only [splitK6,h',ite_true,ite_false] at h <;> omega) hp h2 h5 he (le_refl _)
  have hRoot₈ := split_gate_zero hm hpD hmR hAllow₈ I₈ (fun h => by
    change 8 = 6 at h
    omega) hp h2 h5 he (le_refl _)
  obtain ⟨P⟩ := split_path hm hd hV hW
  let h := splitDepth l m d
  obtain ⟨hh₆,hh₈⟩ : height .sixOther v₆ ≤ h ∧ height .eightPos v₈ ≤ h := by
    simp only [h,height,Mode.slope,ht₆,ht₈,splitDepth]
    by_cases hl : l % 2 = 0 <;>
      simp only [splitK6,splitK8,hl,ite_true,ite_false,Nat.add_mul,Nat.mul_assoc] <;>
      constructor <;> omega
  have hSquare := split_row_square hAllow₆ hAllow₈ hh₆ hh₈ A
    (hA _ hCell₆) (hA _ hCell₈)
    (by rw [P.finish]; exact hRoot₆)
    (by rw [P.finish]; exact hRoot₈)
  have hOut := split_sample_dvd_of_counts hpD hp h5 hB P.even_start
    (by rw [P.finish]; exact hmB) P.P P.C P.G P.unpaid
    (by rw [P.finish]; exact P.paid_finish) P.start_extra
    (by rw [P.finish]; exact P.finish_extra) _ hSquare u v
  have hfinish : P.start+2*h = m := P.finish
  simpa [P.finish,hfinish,dotProduct,Fin.sum_univ_two,evalAt] using hOut

end FibonacciSample
