module

public import LevelDefs

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset
open FibonacciSpacing.Numeric

theorem sum_lifetime {ι R : Type*} [AddCommMonoid R] (S : Finset ι)
    (v : ι → ℕ) {n : ℕ} (hv : ∀ i ∈ S, v i ≤ n) (w : ι → ℕ → R) :
    (∑ i ∈ S, ∑ y ∈ range (v i), w i y) =
      ∑ y ∈ range n, ∑ i ∈ S.filter (fun i => y < v i), w i y := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter]
  have he : ((range n).filter fun y => y < v i) = range (v i) := by
    ext y
    simp only [mem_filter,mem_range]
    exact ⟨And.right,fun h => ⟨h.trans_le (hv i hi),h⟩⟩
  rw [he]

theorem sum_live_count {n v : ℕ} (hv : v ≤ n) :
    (∑ y ∈ range n, if y < v then (1:ℝ) else 0) = (v:ℝ) := by
  rw [sum_boole]
  congr 1
  have he : ((range n).filter fun y => y < v) = range v := by
    ext y
    simp only [mem_filter,mem_range]
    exact ⟨And.right,fun h => ⟨h.trans_le hv,h⟩⟩
  rw [he,card_range]

def active (n y : ℕ) : Finset (RootIndex n) :=
  (band n false).filter fun i => y < radialFloor i

def activeCount (n y : ℕ) : ℕ := (active n y).card

theorem active_count_add (n y : ℕ) : activeCount n y+lowerCount n y = negCount n := by
  unfold activeCount active lowerCount negCount radialFloor
  simpa only [not_lt] using card_filter_add_card_filter_not (s:=band n false)
    (fun i => y < ⌊radial i⌋₊)

theorem active_count_le (n y : ℕ) : activeCount n y ≤ negCount n :=
  card_filter_le _ _

theorem active_count_anti (n : ℕ) : Antitone (activeCount n) := by
  intro y z hyz
  apply card_le_card
  intro i hi
  obtain ⟨hb,hz⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hb,hyz.trans_lt hz⟩

theorem negCount_bound (n : ℕ) : (negCount n:ℝ) ≤ 30*(n:ℝ)+100 := by
  have he : lowerCount n n = negCount n := by
    unfold lowerCount negCount
    rw [filter_true_of_mem]
    exact fun i _ => radialFloor_le i
  simpa only [he] using negCount_upper n n

theorem active_count_sum (n : ℕ) :
    (∑ y ∈ range n, (activeCount n y:ℝ)) = ∑ i ∈ band n false, (radialFloor i:ℝ) := by
  have h := sum_lifetime (band n false) radialFloor (fun i _ => radialFloor_le i)
    (fun _ _ => (1:ℝ))
  simpa only [activeCount,active,sum_const,card_range,nsmul_eq_mul,mul_one] using h.symm

theorem active_count_square (n : ℕ) :
    (∑ y ∈ range n, (activeCount n y:ℝ)^2) =
      ∑ i ∈ band n false, ∑ k ∈ band n false, (min (radialFloor i) (radialFloor k):ℝ) := by
  let S := band n false
  have he (y : ℕ) :
      (activeCount n y:ℝ)^2 =
        ∑ i ∈ S, ∑ k ∈ S, if y < min (radialFloor i) (radialFloor k) then (1:ℝ) else 0 := by
    unfold activeCount active
    change ((S.filter fun i => y < radialFloor i).card:ℝ)^2 = _
    rw [pow_two,← sum_boole]
    simp_rw [sum_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k _
    simp only [lt_min_iff]
    by_cases hi : y < radialFloor i <;> by_cases hk : y < radialFloor k <;> simp [hi,hk]
  simp_rw [he]
  rw [sum_comm (s:=range n) (t:=S)]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm (s:=range n) (t:=S)]
  apply sum_congr rfl
  intro k hk
  simpa only [Nat.cast_min] using sum_live_count (v:=min (radialFloor i) (radialFloor k))
    ((min_le_left _ _).trans (radialFloor_le i))

theorem linear_rounding (n : ℕ) :
    (∑ i ∈ band n false, radial i) ≤
      (∑ i ∈ band n false, (radialFloor i:ℝ))+(negCount n:ℝ) := by
  have h := sum_le_sum (s:=band n false) (fun i _ => (radialFloor_mem i).2.le)
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,negCount] using h

theorem pair_rounding (n : ℕ) :
    (∑ i ∈ band n false, ∑ k ∈ band n false, min (radial i) (radial k)) ≤
      (∑ i ∈ band n false, ∑ k ∈ band n false, (min (radialFloor i) (radialFloor k):ℝ))+
      (negCount n:ℝ)^2 := by
  have h (i k : RootIndex n) : min (radial i) (radial k) ≤
      (min (radialFloor i) (radialFloor k):ℝ)+1 := by
    calc
      _ ≤ min ((radialFloor i:ℝ)+1) ((radialFloor k:ℝ)+1) :=
        min_le_min (radialFloor_mem i).2.le (radialFloor_mem k).2.le
      _ = _ := by rw [min_add_add_right]
  have hs := sum_le_sum (s:=band n false) (fun i _ => sum_le_sum (s:=band n false) (fun k _ => h i k))
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,negCount,pow_two] using hs

end FibFrame.Gates
